import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HexFormat;
import java.util.List;
import java.util.Map;
import java.util.zip.GZIPInputStream;

/** Control-flow tests, plus an integration check when given a Capstone library. */
final class BunAotNativeTest {
    public static void main(String[] args) throws IOException {
        branchJoin();
        missingTarget();
        unreachablePadding();
        loopAndTruncatedBranch();
        overlappingStreams();
        fallthroughPastEnd();
        if (args.length == 1) {
            integration(Path.of(args[0]));
        } else if (args.length != 0) {
            throw new IllegalArgumentException("expected at most one Capstone library path");
        }
    }

    private static void branchJoin() {
        long start = 0x1000;
        var instructions = Map.of(
                        0, new BunAotNative.Instruction(start, 2, "jne", "0x1009"),
                        2, new BunAotNative.Instruction(start + 2, 5, "call", "0x101b"),
                        7, new BunAotNative.Instruction(start + 7, 2, "jmp", "0x100a"),
                        9, new BunAotNative.Instruction(start + 9, 1, "nop", ""),
                        10, new BunAotNative.Instruction(start + 10, 2, "jmp", "qword ptr [rax]"));
        var function = BunAotNative.decode(0, start, 12, instructions::get);
        check(function.issues().isEmpty(), "unexpected issues " + function.issues());
        var blocks = function.blocks();
        check(blocks.stream().map(BunAotNative.Block::address).toList().equals(List.of(start, start + 2, start + 9, start + 10)), "bad block addresses");
        check(blocks.get(0).edges().stream().map(BunAotNative.Edge::kind).toList().equals(List.of("branch", "fallthrough")), "bad conditional edges");
        check(blocks.get(1).edges().stream().map(BunAotNative.Edge::kind).toList().equals(List.of("call", "jump")), "bad call or jump edge");
        check(blocks.get(2).edges().equals(List.of(new BunAotNative.Edge("fallthrough", start + 10, start + 9))), "bad join edge");
        check(blocks.get(3).edges().equals(List.of(new BunAotNative.Edge("indirect-jump", null, start + 10))), "bad indirect edge");
    }

    private static void missingTarget() {
        long start = 0x1000;
        var instructions = Map.of(0, new BunAotNative.Instruction(start, 2, "jmp", "0x1004"));
        var function = BunAotNative.decode(0, start, 5, instructions::get);
        check(function.issues().equals(List.of("cannot decode instruction at 0x1004")), "expected a decoding issue");
    }

    private static void unreachablePadding() {
        long start = 0x1000;
        // There is no instruction at offset 2, so decoding the skipped bytes would report an issue.
        var instructions = Map.of(
                        0, new BunAotNative.Instruction(start, 2, "jmp", "0x1004"),
                        4, new BunAotNative.Instruction(start + 4, 1, "ret", ""));
        var function = BunAotNative.decode(0, start, 6, instructions::get);
        check(function.issues().isEmpty(), "unexpected issues " + function.issues());
        check(function.blocks().stream().map(BunAotNative.Block::address).toList().equals(List.of(start, start + 4)), "decoded unreachable bytes");
    }

    private static void loopAndTruncatedBranch() {
        long start = 0x1000;
        var instructions = Map.of(
                        0, new BunAotNative.Instruction(start, 2, "jne", "0x1000"),
                        2, new BunAotNative.Instruction(start + 2, 2, "jmp", "0x1007"));
        var function = BunAotNative.decode(0, start, 8, instructions::get);
        check(function.blocks().stream().map(BunAotNative.Block::address).toList().equals(List.of(start, start + 2)), "bad loop blocks");
        check(function.blocks().getFirst().edges().getFirst().target() == start, "bad loop edge");
        check(function.issues().equals(List.of("cannot decode instruction at 0x1007")), "expected a truncated instruction");
    }

    private static void overlappingStreams() {
        long start = 0x1000;
        // The branch enters a one-byte instruction inside the other path's immediate.
        var instructions = Map.of(
                        0, new BunAotNative.Instruction(start, 2, "jne", "0x1003"),
                        2, new BunAotNative.Instruction(start + 2, 5, "mov", "eax, 0xc3"),
                        3, new BunAotNative.Instruction(start + 3, 1, "ret", ""),
                        7, new BunAotNative.Instruction(start + 7, 1, "ret", ""));
        var function = BunAotNative.decode(0, start, 8, instructions::get);
        check(function.issues().equals(List.of("overlapping instructions at 0x1002 and 0x1003")), "expected an overlap, got " + function.issues());
    }

    private static void fallthroughPastEnd() {
        long start = 0x1000;
        var instructions = Map.of(0, new BunAotNative.Instruction(start, 1, "nop", ""));
        var function = BunAotNative.decode(0, start, 1, instructions::get);
        check(function.issues().equals(List.of("fallthrough leaves function at 0x1001")), "expected a fallthrough issue");
    }

    private static void integration(Path capstone) throws IOException {
        Path directory = Files.createTempDirectory("bun-native-test-");
        try {
            var fixture = directory.resolve("fixture");
            var cfg = directory.resolve("functions.jsonl.gz");
            var ir = directory.resolve("bodies.scm");
            var javascript = directory.resolve("verified.mjs");
            var direct = directory.resolve("direct.mjs");
            var hex = HexFormat.of();
            BunAotImageTest.writeFixture(fixture,
                            hex.parseHex("4889f8c3"),                    // return the first argument
                            hex.parseHex("89f821f049034560c3"),          // return a boxed bitwise AND
                            hex.parseHex("b8ffffffff49034560c3"),        // return boxed Int32 -1
                            hex.parseHex("89f889f1d3e849034560c3"),      // logical right shift, then box its Int32 bits
                            hex.parseHex("4883ff0274044889f0c3418d4606c3")); // a tagged primitive branch outside the body subset
            BunAotDecompiler.main(new String[]{fixture.toString(), "--capstone", capstone.toString(), "--jobs", "2", "--cfg", cfg.toString(),
                            "--bun-ir", ir.toString(), "--verified-javascript", javascript.toString()});
            String graph;
            try (var input = new GZIPInputStream(Files.newInputStream(cfg))) {
                graph = new String(input.readAllBytes(), java.nio.charset.StandardCharsets.UTF_8);
            }
            check(graph.lines().count() == 5 && graph.contains("\"kind\":\"branch\""), "incorrect control-flow output");
            check(Files.readAllLines(ir).size() == 4, "incorrect Bun IR function count");
            String source = Files.readString(javascript);
            check(source.contains("return arg1;") && source.contains("return arg1 & arg2;") && source.contains("return -1;") &&
                            source.contains("return arg1 >>> arg2 | 0;") && !source.contains("fn_4"), "incorrect verified JavaScript:\n" + source);

            BunAotDecompiler.main(new String[]{fixture.toString(), "--capstone", capstone.toString(), "--function", "4", "--function", "0",
                            "--javascript", direct.toString()});
            source = Files.readString(direct);
            check(source.startsWith("export function fn_0(arg1) {\n  return arg1;") && source.contains("if (arg1 === null) {\n    return false;") &&
                            source.contains("} else {\n    return arg2;") && !source.contains("fn_1"), "incorrect selected JavaScript:\n" + source);
        } finally {
            try (var files = Files.list(directory)) {
                for (Path file : files.toList()) {
                    Files.delete(file);
                }
            }
            Files.delete(directory);
        }
    }

    private static void check(boolean condition, String message) {
        if (!condition) {
            throw new AssertionError(message);
        }
    }
}
