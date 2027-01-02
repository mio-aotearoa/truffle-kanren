import java.io.BufferedWriter;
import java.io.IOException;
import java.io.OutputStream;
import java.io.OutputStreamWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardOpenOption;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.List;
import java.util.TreeSet;
import java.util.concurrent.ExecutionException;
import java.util.concurrent.Executors;
import java.util.concurrent.Future;
import java.util.function.IntUnaryOperator;
import java.util.zip.Deflater;
import java.util.zip.GZIPOutputStream;

/** Analyze a Bun AOT executable and optionally verify its lifted bodies in miniKanren. */
public final class BunAotDecompiler {
    private static final String SCHEME_DECOMPILER = "examples/rust-minikanren/decompile-bun-aot.scm";
    private static final int BATCH_SIZE = 256;
    private static final String USAGE = """
                    Usage: decompile_bun_native EXECUTABLE [options]
                      --capstone FILE              load this Capstone 5 library
                      --function INDEX             select a function (repeatable, default: all)
                      --jobs N                     use N independent decoders (default: 1)
                      --cfg FILE                   write JSON Lines control flow (.gz optional)
                      --javascript FILE            write directly lifted JavaScript
                      --bun-ir FILE                write lifted Bun IR body datums
                      --verified-javascript FILE   run Bun lowering in miniKanren and write verified JavaScript
                      --scheme FILE                Scheme launcher for verification (default: bazel-bin/scheme)
                    """;

    private static final class Options {
        private final TreeSet<Integer> indexes = new TreeSet<>();
        private Path executable;
        private Path capstone;
        private Path cfg;
        private Path javascript;
        private Path bunIr;
        private Path verifiedJavascript;
        private Path scheme;
        private int jobs = 1;

        private static Options parse(String[] args) {
            var options = new Options();
            Path workingDirectory = directory("BUILD_WORKING_DIRECTORY");
            for (int i = 0; i < args.length; i++) {
                String argument = args[i];
                if (!argument.startsWith("-")) {
                    if (options.executable != null) {
                        throw new IllegalArgumentException("unexpected argument " + argument);
                    }
                    options.executable = workingDirectory.resolve(argument);
                    continue;
                }
                if (i + 1 == args.length) {
                    throw new IllegalArgumentException("missing value for " + argument);
                }
                String value = args[++i];
                switch (argument) {
                    case "--capstone" -> options.capstone = workingDirectory.resolve(value);
                    case "--function" -> options.indexes.add(number(argument, value));
                    case "--jobs" -> options.jobs = number(argument, value);
                    case "--cfg" -> options.cfg = workingDirectory.resolve(value);
                    case "--javascript" -> options.javascript = workingDirectory.resolve(value);
                    case "--bun-ir" -> options.bunIr = workingDirectory.resolve(value);
                    case "--verified-javascript" -> options.verifiedJavascript = workingDirectory.resolve(value);
                    case "--scheme" -> options.scheme = workingDirectory.resolve(value);
                    default -> throw new IllegalArgumentException("unknown option " + argument);
                }
            }
            if (options.executable == null || options.jobs < 1) {
                throw new IllegalArgumentException("an executable and a positive job count are required");
            }
            if (options.scheme != null && options.verifiedJavascript == null) {
                throw new IllegalArgumentException("--scheme requires --verified-javascript");
            }
            return options;
        }

        private static int number(String option, String value) {
            try {
                return Integer.parseInt(value);
            } catch (NumberFormatException ex) {
                throw new IllegalArgumentException(option + " expects an integer", ex);
            }
        }

        private boolean liftBunIr() {
            return bunIr != null || verifiedJavascript != null;
        }
    }

    private static final class Counts {
        private int analyzed;
        private int issues;
        private int indirectJumps;
        private int javascript;
        private int bunIr;
        private long blocks;

        private void add(Counts batch) {
            analyzed += batch.analyzed;
            issues += batch.issues;
            indirectJumps += batch.indirectJumps;
            javascript += batch.javascript;
            bunIr += batch.bunIr;
            blocks += batch.blocks;
        }

        private String summary(int imageCount, boolean includeIr) {
            return "{\n  \"functions_in_image\": " + imageCount + ",\n  \"functions_analyzed\": " + analyzed +
                            ",\n  \"functions_with_decode_issues\": " + issues + ",\n  \"functions_with_indirect_jumps\": " + indirectJumps +
                            ",\n  \"functions_with_javascript\": " + javascript + (includeIr ? ",\n  \"functions_with_bun_ir\": " + bunIr : "") +
                            ",\n  \"blocks\": " + blocks + "\n}";
        }
    }

    private record Batch(Counts counts, String cfg, String javascript, String bunIr) {
        void writeTo(BufferedWriter cfgOutput, BufferedWriter jsOutput, BufferedWriter irOutput) throws IOException {
            if (cfgOutput != null) {
                cfgOutput.write(cfg);
            }
            if (jsOutput != null) {
                jsOutput.write(javascript);
            }
            if (irOutput != null) {
                irOutput.write(bunIr);
            }
        }
    }

    /** Control-flow output can reach gigabytes, so favor speed over size. */
    private static final class FastGzip extends GZIPOutputStream {
        FastGzip(OutputStream out) throws IOException {
            super(out, 1 << 16);
            def.setLevel(Deflater.BEST_SPEED);
        }
    }

    private static Path directory(String bazelVariable) {
        String path = System.getenv(bazelVariable);
        return Path.of(path == null ? "" : path).toAbsolutePath();
    }

    private static Batch analyze(BunAotImage image, BunAotCapstone capstone, IntUnaryOperator indexAt, int start, int end, Options options) {
        var counts = new Counts();
        var cfg = new StringBuilder();
        var javascript = new StringBuilder();
        var ir = new StringBuilder();
        try (var decoder = capstone.newDecoder()) {
            for (int position = start; position < end; position++) {
                var extent = image.function(indexAt.applyAsInt(position));
                var function = BunAotNative.decode(extent, decoder);
                var lifted = BunAotLift.lift(function);
                counts.analyzed++;
                if (!function.issues().isEmpty()) {
                    counts.issues++;
                }
                if (function.blocks().stream().flatMap(block -> block.edges().stream()).anyMatch(edge -> edge.kind().equals("indirect-jump"))) {
                    counts.indirectJumps++;
                }
                counts.blocks += function.blocks().size();
                if (lifted != null) {
                    counts.javascript++;
                    if (options.javascript != null) {
                        javascript.append(lifted.javascript()).append('\n');
                    }
                }
                if (lifted != null && options.liftBunIr()) {
                    var body = lifted.body();
                    if (body != null) {
                        counts.bunIr++;
                        ir.append('(').append(function.index()).append(' ').append(body.arity());
                        for (long word : body.words()) {
                            ir.append(' ').append(word);
                        }
                        ir.append(")\n");
                    }
                }
                if (options.cfg != null) {
                    appendCfg(cfg, extent, function, lifted != null);
                }
            }
        }
        return new Batch(counts, cfg.toString(), javascript.toString(), ir.toString());
    }

    private static Counts analyzeBatches(BunAotImage image, BunAotCapstone capstone, Options options, BufferedWriter cfg,
                    BufferedWriter javascript, BufferedWriter ir) throws IOException, InterruptedException {
        List<Integer> selected = List.copyOf(options.indexes);
        int size = selected.isEmpty() ? image.functionCount() : selected.size();
        IntUnaryOperator indexAt = selected.isEmpty() ? index -> index : selected::get;
        var counts = new Counts();
        if (options.jobs == 1) {
            int start = 0;
            while (start < size) {
                int end = start + Math.min(BATCH_SIZE, size - start);
                var batch = analyze(image, capstone, indexAt, start, end, options);
                batch.writeTo(cfg, javascript, ir);
                counts.add(batch.counts());
                start = end;
            }
            return counts;
        }

        // Bound outstanding results and drain in function index order.
        int jobs = Math.min(options.jobs, Math.max(1, Math.ceilDiv(size, BATCH_SIZE)));
        try (var workers = Executors.newFixedThreadPool(jobs)) {
            var pending = new ArrayDeque<Future<Batch>>();
            int position = 0;
            while (position < size || !pending.isEmpty()) {
                while (position < size && pending.size() < jobs * 2) {
                    int start = position;
                    int end = start + Math.min(BATCH_SIZE, size - start);
                    pending.addLast(workers.submit(() -> analyze(image, capstone, indexAt, start, end, options)));
                    position = end;
                }
                try {
                    var batch = pending.removeFirst().get();
                    batch.writeTo(cfg, javascript, ir);
                    counts.add(batch.counts());
                } catch (ExecutionException ex) {
                    throw new IOException("native analysis failed: " + ex.getCause().getMessage(), ex.getCause());
                }
            }
        }
        return counts;
    }

    private static void appendCfg(StringBuilder out, BunAotImage.Extent extent, BunAotNative.Function function, boolean recovered) {
        out.append("{\"index\":").append(function.index()).append(",\"address\":").append(function.address()).append(",\"size\":").append(function.size()).append(",\"code_offset\":").append(
                        extent.offset()).append(",\"javascript_recovered\":").append(recovered).append(",\"issues\":[");
        for (int i = 0; i < function.issues().size(); i++) {
            comma(out, i);
            quote(out, function.issues().get(i));
        }
        out.append("],\"blocks\":[");
        for (int i = 0; i < function.blocks().size(); i++) {
            var block = function.blocks().get(i);
            comma(out, i);
            out.append("{\"address\":").append(block.address()).append(",\"instructions\":[");
            for (int j = 0; j < block.instructions().size(); j++) {
                var instruction = block.instructions().get(j);
                comma(out, j);
                out.append("{\"address\":").append(instruction.address()).append(",\"size\":").append(instruction.size()).append(",\"mnemonic\":");
                quote(out, instruction.mnemonic());
                out.append(",\"operands\":");
                quote(out, instruction.operands());
                out.append('}');
            }
            out.append("],\"edges\":[");
            for (int j = 0; j < block.edges().size(); j++) {
                var edge = block.edges().get(j);
                comma(out, j);
                out.append("{\"kind\":");
                quote(out, edge.kind());
                out.append(",\"target\":").append(edge.target()).append(",\"source\":").append(edge.source()).append('}');
            }
            out.append("]}");
        }
        out.append("]}\n");
    }

    private static void comma(StringBuilder out, int i) {
        if (i != 0) {
            out.append(',');
        }
    }

    private static void quote(StringBuilder out, String text) {
        out.append('"');
        for (int i = 0; i < text.length(); i++) {
            char ch = text.charAt(i);
            if (ch == '"' || ch == '\\') {
                out.append('\\').append(ch);
            } else if (ch < 32) {
                out.append("\\u00").append(Character.forDigit(ch >>> 4, 16)).append(Character.forDigit(ch & 15, 16));
            } else {
                out.append(ch);
            }
        }
        out.append('"');
    }

    private static BufferedWriter newWriter(Path path, boolean gzip, List<Path> created) throws IOException {
        return path == null ? null : new BufferedWriter(new OutputStreamWriter(newOutput(path, gzip, created), StandardCharsets.UTF_8));
    }

    private static OutputStream newOutput(Path path, boolean gzip, List<Path> created) throws IOException {
        var file = Files.newOutputStream(path, StandardOpenOption.CREATE_NEW, StandardOpenOption.WRITE);
        created.add(path);
        if (gzip && path.getFileName().toString().endsWith(".gz")) {
            try {
                return new FastGzip(file);
            } catch (IOException ex) {
                try {
                    file.close();
                } catch (IOException closeError) {
                    ex.addSuppressed(closeError);
                }
                throw ex;
            }
        }
        return file;
    }

    private static void runScheme(Path ir, Options options, List<Path> created) throws IOException, InterruptedException {
        Path workspace = directory("BUILD_WORKSPACE_DIRECTORY");
        Path scheme = options.scheme == null ? workspace.resolve("bazel-bin/scheme") : options.scheme;
        try (var output = newOutput(options.verifiedJavascript, true, created)) {
            var process = new ProcessBuilder(scheme.toString(), SCHEME_DECOMPILER, "--body-stream", ir.toString()).directory(workspace.toFile()).redirectError(ProcessBuilder.Redirect.INHERIT).start();
            try (var result = process.getInputStream()) {
                process.getOutputStream().close();
                result.transferTo(output);
                int status = process.waitFor();
                if (status != 0) {
                    throw new IOException("miniKanren decompiler exited with status " + status);
                }
            } finally {
                if (process.isAlive()) {
                    process.destroyForcibly();
                }
            }
        }
    }

    private static void run(Options options) throws IOException, InterruptedException {
        var image = BunAotImage.read(options.executable);
        for (int index : options.indexes) {
            if (index < 0 || index >= image.functionCount()) {
                throw new IllegalArgumentException("function index " + index + " is outside 0.." + (image.functionCount() - 1));
            }
        }
        var capstone = new BunAotCapstone(options.capstone);
        var created = new ArrayList<Path>();
        Path tempIr = options.verifiedJavascript != null && options.bunIr == null ? Files.createTempFile("bun-aot-bodies-", ".scm") : null;
        Path irPath = tempIr == null ? options.bunIr : tempIr;
        try {
            Counts counts;
            try (var cfg = newWriter(options.cfg, true, created);
                            var javascript = newWriter(options.javascript, true, created);
                            var ir = tempIr == null ? newWriter(irPath, false, created) : Files.newBufferedWriter(tempIr)) {
                counts = analyzeBatches(image, capstone, options, cfg, javascript, ir);
            }
            if (options.verifiedJavascript != null) {
                runScheme(irPath, options, created);
            }
            System.out.println(counts.summary(image.functionCount(), options.liftBunIr()));
        } catch (IOException | InterruptedException | RuntimeException ex) {
            for (Path path : created.reversed()) {
                try {
                    Files.deleteIfExists(path);
                } catch (IOException cleanup) {
                    ex.addSuppressed(cleanup);
                }
            }
            throw ex;
        } finally {
            if (tempIr != null) {
                Files.deleteIfExists(tempIr);
            }
        }
    }

    public static void main(String[] args) {
        if (List.of(args).contains("--help") || List.of(args).contains("-h")) {
            System.out.print(USAGE);
            return;
        }
        try {
            run(Options.parse(args));
        } catch (InterruptedException ex) {
            Thread.currentThread().interrupt();
            System.err.println("decompile_bun_native: interrupted");
            System.exit(1);
        } catch (IOException | IllegalArgumentException | IllegalStateException ex) {
            System.err.println("decompile_bun_native: " + ex.getMessage());
            System.exit(1);
        }
    }
}
