package scheme.test;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Locale;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.stream.IntStream;

import org.junit.AfterClass;
import org.junit.BeforeClass;
import org.junit.Test;

import scheme.launcher.ParallelKanren;

/**
 * Differential oracle &amp; decompilation suite comparing the native {@code rustc}-compiled
 * unmodified Bun AOT compiler ({@code //tests:bun_aot_oracle}) against our miniKanren Rust
 * interpreter ({@code rust.scm}) running the exact same unmodified upstream Bun AOT files, and
 * verifying round-trip decompilation from {@code rustc}-compiled outputs back to source inputs.
 */
public class RustMiniKanrenBunOracleDecompileTest extends RustMiniKanrenFixture {

    private static final String[] ALL_LOADERS = {
                    "Js", "Jsx", "Ts", "Tsx", "Css", "File", "Json", "Jsonc",
                    "Json5", "Toml", "Yaml", "Xml", "Text", "Wasm", "Napi", "Html",
    };

    private static final String[] ALL_PROPERTY_KEY_KINDS = {
                    "Text", "EnginePrivateName", "ModulePrivateName",
                    "PrivateName", "WellKnownSymbol", "CreatedSymbol",
    };

    // Exact 31-variant Bun AOT schema (Header::WORDS = 66 = 264 bytes) matching tests/bun-aot-oracle/main.rs.
    private static final String FULL_31_SCHEMA = """
                    const MAGIC: u32 = 1112886853;
                    const SCHEMA_HASH: u64 = 987654321;
                    enum LimitId { MaxProgramIds }
                    enum ProgramList {
                        Bytes, Strings, Symbols, Identifiers, Programs, Imports, Exports,
                        ExportSpecifiers, Bindings, Layouts, Fields, StaticFields, Variables,
                        Modules, ModuleRequests, ModuleExports, SyntheticExports, RequiredNames,
                        ColumnAdjustments, ModuleFailures, EvalScopes, EvalBindings, Functions,
                        Code, DataNodes, DataMembers, Data, Entries, HostReads,
                        RuntimeFunctions, WebAssemblyModules,
                    }
                    impl ProgramList {
                        const COUNT: usize = 31;
                        const ALL: [ProgramList; 31] = [
                            ProgramList::Bytes, ProgramList::Strings, ProgramList::Symbols,
                            ProgramList::Identifiers, ProgramList::Programs, ProgramList::Imports,
                            ProgramList::Exports, ProgramList::ExportSpecifiers, ProgramList::Bindings,
                            ProgramList::Layouts, ProgramList::Fields, ProgramList::StaticFields,
                            ProgramList::Variables, ProgramList::Modules, ProgramList::ModuleRequests,
                            ProgramList::ModuleExports, ProgramList::SyntheticExports, ProgramList::RequiredNames,
                            ProgramList::ColumnAdjustments, ProgramList::ModuleFailures, ProgramList::EvalScopes,
                            ProgramList::EvalBindings, ProgramList::Functions, ProgramList::Code,
                            ProgramList::DataNodes, ProgramList::DataMembers, ProgramList::Data,
                            ProgramList::Entries, ProgramList::HostReads, ProgramList::RuntimeFunctions,
                            ProgramList::WebAssemblyModules,
                        ];
                        const ELEMENT_SIZES: [usize; 31] = [
                            1, 4, 16, 24, 72, 12, 16, 12, 12, 64, 36, 12, 36, 104, 24, 28,
                            12, 20, 12, 16, 16, 36, 112, 4, 16, 20, 20, 12, 12, 12, 12,
                        ];
                        pub const fn element_size(self) -> usize { Self::ELEMENT_SIZES[self as usize] }
                    }
                    struct Section { offset_in_bytes: u32, count: u32 }
                    struct Header {
                        magic: u32,
                        schema_hash: u64,
                        size_in_bytes: u32,
                        sections: [Section; 31],
                    }
                    impl Header {
                        const WORDS: usize = 66;
                        fn to_wire_words(self) -> Vec<u32> {
                            let mut words = Vec::new();
                            words.push(self.magic);
                            words.push(self.schema_hash as u32);
                            words.push((self.schema_hash >> 32) as u32);
                            words.push(self.size_in_bytes);
                            for section in self.sections {
                                words.push(section.offset_in_bytes);
                                words.push(section.count);
                            }
                            words
                        }
                    }
                    """;

    // End-to-end Bun AOT JS-expression compiler (matching src/aot/lower/operator.rs lowering rules
    // and src/aot/ir/body_decode.rs SSA wire format) + CoCompiler-style self-verifying decompiler,
    // composed directly with unmodified upstream emit/mod.rs + emit/layout.rs.
    private static final String JS_AOT_COMPILER_AND_DECOMPILER = """
                    const ABSENT_WORD: u32 = 4294967295;
                    enum UnOp { Plus, Minus, BitNot, Not }
                    enum BinOp {
                        Add, Sub, Mul, Div, Rem, BitAnd, BitOr, BitXor,
                        Shl, Shr, Lt, Le, Gt, Ge, EqEqEq, NotEqEq,
                    }
                    enum JsExpr {
                        Param(u32),
                        Int(u32),
                        Unary(UnOp, JsExpr),
                        Binary(BinOp, JsExpr, JsExpr),
                    }
                    fn binop_opcode(op: BinOp) -> u32 {
                        match op {
                            BinOp::Add => 10,
                            BinOp::Sub => 11,
                            BinOp::Mul => 12,
                            BinOp::Div => 13,
                            BinOp::Rem => 14,
                            BinOp::BitAnd => 15,
                            BinOp::BitOr => 16,
                            BinOp::BitXor => 17,
                            BinOp::Shl => 18,
                            BinOp::Shr => 19,
                            BinOp::Lt => 20,
                            BinOp::Le => 21,
                            BinOp::Gt => 22,
                            BinOp::Ge => 23,
                            BinOp::EqEqEq => 24,
                            BinOp::NotEqEq => 24,
                        }
                    }
                    fn opcode_to_binop(code: u32) -> BinOp {
                        match code {
                            10 => BinOp::Add,
                            11 => BinOp::Sub,
                            12 => BinOp::Mul,
                            13 => BinOp::Div,
                            14 => BinOp::Rem,
                            15 => BinOp::BitAnd,
                            16 => BinOp::BitOr,
                            17 => BinOp::BitXor,
                            18 => BinOp::Shl,
                            19 => BinOp::Shr,
                            20 => BinOp::Lt,
                            21 => BinOp::Le,
                            22 => BinOp::Gt,
                            23 => BinOp::Ge,
                            _ => BinOp::EqEqEq,
                        }
                    }
                    fn emit_1(op_word: u32, a: u32, next_id: u32, instrs: Vec<u32>) -> (u32, u32, Vec<u32>) {
                        let mut out = instrs;
                        out.push(op_word);
                        out.push(ABSENT_WORD);
                        out.push(a);
                        (next_id, next_id + 1, out)
                    }
                    fn emit_2(op_word: u32, a: u32, b: u32, next_id: u32, instrs: Vec<u32>) -> (u32, u32, Vec<u32>) {
                        let mut out = instrs;
                        out.push(op_word);
                        out.push(ABSENT_WORD);
                        out.push(a);
                        out.push(b);
                        (next_id, next_id + 1, out)
                    }
                    fn lower_expr(expr: JsExpr, next_id: u32, instrs: Vec<u32>) -> (u32, u32, Vec<u32>) {
                        match expr {
                            JsExpr::Param(idx) => (idx, next_id, instrs),
                            JsExpr::Int(n) => emit_1(1, n, next_id, instrs),
                            JsExpr::Unary(op, inner) => {
                                let (v, id1, w1) = lower_expr(inner, next_id, instrs);
                                match op {
                                    UnOp::Plus => emit_1(6, v, id1, w1),
                                    UnOp::Minus => emit_1(2, v, id1, w1),
                                    UnOp::BitNot => emit_1(3, v, id1, w1),
                                    UnOp::Not => {
                                        let (b, id2, w2) = emit_1(4, v, id1, w1);
                                        emit_1(5, b, id2, w2)
                                    }
                                }
                            }
                            JsExpr::Binary(op, left, right) => {
                                let (l, id1, w1) = lower_expr(left, next_id, instrs);
                                let (r, id2, w2) = lower_expr(right, id1, w1);
                                match op {
                                    BinOp::NotEqEq => {
                                        let (t, id3, w3) = emit_2(24, l, r, id2, w2);
                                        emit_1(5, t, id3, w3)
                                    }
                                    other => emit_2(binop_opcode(other), l, r, id2, w2),
                                }
                            }
                        }
                    }
                    fn compile_bun_aot_expr(expr: JsExpr, param_count: u32) -> (u32, Vec<u32>, Vec<u32>, Vec<u32>) {
                        let (ret_val, next_val, instrs) = lower_expr(expr, param_count, Vec::new());
                        let local_count = next_val - param_count;
                        let mut code = Vec::new();
                        code.push(0);
                        code.push(ABSENT_WORD);
                        code.push(param_count);
                        code.push(local_count);
                        let mut pi = 0;
                        while pi < param_count {
                            code.push(ABSENT_WORD);
                            pi += 1;
                        }
                        code.extend_from_slice(&instrs);
                        code.push(1);
                        code.push(ABSENT_WORD);
                        code.push(0);
                        code.push(ret_val);

                        let code_len = code.len() as u64;
                        let totals = [
                            0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                            0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                            0, 0, 1, code_len, 0, 0, 0, 0, 0, 0,
                            0,
                        ];
                        let Ok(plan) = plan_sections(&totals) else {
                            return (0, Vec::new(), Vec::new(), Vec::new());
                        };
                        let header = Header::new(&plan);
                        let mut fn_words = Vec::new();
                        fn_words.push(0);
                        fn_words.push(code.len() as u32);
                        fn_words.push(1);
                        fn_words.push(next_val);
                        let mut fi = 4;
                        while fi < 28 {
                            fn_words.push(0);
                            fi += 1;
                        }
                        (header.size_in_bytes, header.to_wire_words(), fn_words, code)
                    }
                    fn opcode_arity(op: u32) -> u32 {
                        if op <= 6 { 1 } else { 2 }
                    }
                    fn lift_value(id: u32, param_count: u32, ops: &Vec<u32>, arg1s: &Vec<u32>, arg2s: &Vec<u32>) -> JsExpr {
                        if id < param_count {
                            return JsExpr::Param(id);
                        }
                        let idx = (id - param_count) as usize;
                        let op = ops[idx];
                        let a = arg1s[idx];
                        let b = arg2s[idx];
                        if op == 1 {
                            JsExpr::Int(a)
                        } else if op == 2 {
                            JsExpr::Unary(UnOp::Minus, lift_value(a, param_count, ops, arg1s, arg2s))
                        } else if op == 3 {
                            JsExpr::Unary(UnOp::BitNot, lift_value(a, param_count, ops, arg1s, arg2s))
                        } else if op == 6 {
                            JsExpr::Unary(UnOp::Plus, lift_value(a, param_count, ops, arg1s, arg2s))
                        } else if op == 5 {
                            // LogicalNot: distinguish Bun's !(expr) [ToBoolean -> LogicalNot]
                            // from a !== b [StrictEqual -> LogicalNot] (src/aot/lower/operator.rs)!
                            let src_idx = (a - param_count) as usize;
                            let src_op = ops[src_idx];
                            if src_op == 4 {
                                let inner = arg1s[src_idx];
                                JsExpr::Unary(UnOp::Not, lift_value(inner, param_count, ops, arg1s, arg2s))
                            } else {
                                let lhs = lift_value(arg1s[src_idx], param_count, ops, arg1s, arg2s);
                                let rhs = lift_value(arg2s[src_idx], param_count, ops, arg1s, arg2s);
                                JsExpr::Binary(BinOp::NotEqEq, lhs, rhs)
                            }
                        } else {
                            let lhs = lift_value(a, param_count, ops, arg1s, arg2s);
                            let rhs = lift_value(b, param_count, ops, arg1s, arg2s);
                            JsExpr::Binary(opcode_to_binop(op), lhs, rhs)
                        }
                    }
                    fn decompile_and_verify_bun_aot(
                        expected_size: u32,
                        expected_header: Vec<u32>,
                        expected_fn: Vec<u32>,
                        code: Vec<u32>,
                    ) -> JsExpr {
                        let param_count = code[2];
                        let local_count = code[3];
                        let mut pos = (4 + param_count) as usize;
                        let mut ops = Vec::new();
                        let mut arg1s = Vec::new();
                        let mut arg2s = Vec::new();
                        let mut vi = 0;
                        while vi < local_count {
                            let op = code[pos];
                            let arity = opcode_arity(op);
                            ops.push(op);
                            arg1s.push(code[pos + 2]);
                            if arity == 2 {
                                arg2s.push(code[pos + 3]);
                                pos += 4;
                            } else {
                                arg2s.push(0);
                                pos += 3;
                            }
                            vi += 1;
                        }
                        let ret_val = code[pos + 3];
                        let ast = lift_value(ret_val, param_count, &ops, &arg1s, &arg2s);
                        // CoCompiler verification: re-run the forward Bun AOT compiler on the
                        // lifted AST and unify bit-for-bit against the rustc-compiled image!
                        let (sz, hdr, fnw, recode) = compile_bun_aot_expr(ast, param_count);
                        assert_eq!(sz, expected_size);
                        assert_eq!(hdr, expected_header);
                        assert_eq!(fnw, expected_fn);
                        assert_eq!(recode, code);
                        ast
                    }
                    """;

    private static Path oracleBinary;
    private static String rustProgram;
    private static String bunModRs;
    private static String bunLayoutRs;
    private static String bunSectionsRs;
    private static String bunNameClassRs;
    private static String bunPropertyKeysRs;
    private static String bunModuleKeysRs;
    private static String emitBase;

    private static String readUpstream(String name) throws IOException {
        String path = "/rust-minikanren/upstream-bun/" + name;
        try (InputStream resource = RustMiniKanrenBunOracleDecompileTest.class.getResourceAsStream(path)) {
            assertNotNull(path, resource);
            return new String(resource.readAllBytes(), StandardCharsets.UTF_8);
        }
    }

    @BeforeClass
    public static void setupOracleAndSources() throws IOException {
        try (InputStream bin = RustMiniKanrenBunOracleDecompileTest.class.getResourceAsStream("/bun-aot-oracle/bun_aot_oracle")) {
            assertNotNull("/bun-aot-oracle/bun_aot_oracle", bin);
            oracleBinary = Files.createTempFile("bun_aot_oracle_", "");
            Files.write(oracleBinary, bin.readAllBytes());
            assertTrue("oracle binary must be executable", oracleBinary.toFile().setExecutable(true));
        }
        try (InputStream rustStream = RustMiniKanrenBunOracleDecompileTest.class.getResourceAsStream("/rust-minikanren/rust.scm")) {
            assertNotNull("/rust-minikanren/rust.scm", rustStream);
            rustProgram = new String(rustStream.readAllBytes(), StandardCharsets.UTF_8);
        }
        bunModRs = readUpstream("emit/mod.rs");
        bunLayoutRs = readUpstream("emit/layout.rs");
        bunSectionsRs = readUpstream("ir/sections.rs");
        bunNameClassRs = readUpstream("ir/name_class.rs");
        bunPropertyKeysRs = readUpstream("ir/property_keys.rs");
        bunModuleKeysRs = readUpstream("module_keys.rs");
        emitBase = FULL_31_SCHEMA + "\n" + bunModRs + "\n" + bunLayoutRs + "\n";
    }

    @AfterClass
    public static void cleanupOracle() throws IOException {
        if (oracleBinary != null) {
            Files.deleteIfExists(oracleBinary);
        }
    }

    private static String runOracle(String... args) throws IOException, InterruptedException {
        List<String> cmd = new ArrayList<>();
        cmd.add(oracleBinary.toAbsolutePath().toString());
        for (String arg : args) {
            cmd.add(arg);
        }
        Process process = new ProcessBuilder(cmd).redirectErrorStream(true).start();
        String output = new String(process.getInputStream().readAllBytes(), StandardCharsets.UTF_8).trim();
        int exit = process.waitFor();
        assertEquals("oracle command failed (" + String.join(" ", args) + "): " + output, 0, exit);
        return output;
    }

    private static String formatWordsAsSchemeArray(String csvWords) {
        return "(array " + csvWords.replace(',', ' ') + ")";
    }

    private static String hexToSchemeByteArray(String hex) {
        StringBuilder sb = new StringBuilder("(array");
        for (int i = 0; i < hex.length(); i += 2) {
            sb.append(' ').append(Integer.parseInt(hex.substring(i, i + 2), 16));
        }
        sb.append(')');
        return sb.toString();
    }

    private static String escapeSchemeString(String s) {
        return "\"" + s.replace("\\", "\\\\").replace("\"", "\\\"") + "\"";
    }

    private static String runOracleUnchecked(String... args) {
        try {
            return runOracle(args);
        } catch (Exception e) {
            throw new RuntimeException(e);
        }
    }

    // -----------------------------------------------------------------------
    // Part A: Differential Compilation Equivalence (rustc oracle vs miniKanren)
    // -----------------------------------------------------------------------

    @Test
    public void compiled31SectionBinaryHeaderMatchesRustcOracleBitForBit() throws Exception {
        int[][] shapes = {
                        {3, 2, 1},
                        {3, 2, 3},
                        {17, 5, 2},
        };
        for (int[] shape : shapes) {
            int bytes = shape[0];
            int strings = shape[1];
            int functions = shape[2];

            // 1. Compile with native rustc-compiled Bun AOT binary (unmodified emit/mod.rs + layout.rs + output.rs).
            String oracleOut = runOracle("emit-program",
                            Integer.toString(bytes), Integer.toString(strings), Integer.toString(functions));
            String[] parts = oracleOut.split(" ");
            assertEquals("OK", parts[0]);
            String oracleSize = parts[1];
            String oracleHeaderWords = formatWordsAsSchemeArray(parts[2]);

            // 2. Compile the exact same inputs through our miniKanren Rust interpreter (unmodified emit/mod.rs + layout.rs).
            String program = emitBase + String.format(Locale.ROOT, """
                            fn main() -> (u32, Vec<u32>) {
                                let totals = [
                                    %d, %d, 0, 0, 0, 0, 0, 0, 0, 0,
                                    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                    0, 0, %d, 0, 0, 0, 0, 0, 0, 0,
                                    0,
                                ];
                                let Ok(plan) = plan_sections(&totals) else { return (0, Vec::new()); };
                                let header = Header::new(&plan);
                                (header.size_in_bytes, header.to_wire_words())
                            }
                            """, bytes, strings, functions);
            evaluate("(tuple " + oracleSize + " " + oracleHeaderWords + ")", program);
        }
    }

    @Test
    public void overflowErrorAndLimitMatchRustcOracle() throws Exception {
        String oracleOut = runOracle("emit-overflow", "1073741824");
        String[] parts = oracleOut.split(" ");
        assertEquals("ERR", parts[0]);
        String expectedBytes = parts[1];
        String expectedLimit = parts[2];

        evaluate("(tuple " + expectedBytes + " (variant LimitId " + expectedLimit + " () 0))", emitBase + """
                        fn main() -> (u64, LimitId) {
                            let totals = [
                                0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                0,
                            ];
                            match plan_sections(&totals) {
                                Err(e) => match e {
                                    EmitError::ProgramTooLarge { bytes } => (bytes, e.limit()),
                                },
                                _ => (0, LimitId::MaxProgramIds),
                            }
                        }
                        """);
    }

    @Test
    public void sectionWriterMatchesRustcOracle() throws Exception {
        String oracleOut = runOracle("section-writer", "10", "2", "0", "100", "bun!");
        String[] p = oracleOut.split(" ");

        String base = FULL_31_SCHEMA + "\n" + bunSectionsRs + "\n";
        evaluate(String.format(Locale.ROOT, "(tuple %s %s %s %s %s %s)", p[0], p[1], p[2], p[3], p[4], p[5]), base + """
                        fn main() -> (u32, u32, u32, u32, u64, u32) {
                            let mut w = SectionWriter::new([
                                10, 2, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                0,
                            ]);
                            let s1 = w.push_records(ProgramList::Strings, &[100], 1);
                            let s2 = w.push_bytes(b"bun!");
                            (s1.first, s1.count, s2.first, s2.count,
                             w.count_of(ProgramList::Bytes), w.next_index(ProgramList::Strings))
                        }
                        """);
    }

    @Test
    public void nameClassMatchesRustcOracle() throws Exception {
        String base = """
                        enum NameClass { Ordinary, Index, CanonicalNumericString, Length, Proto }
                        impl NameClass {
                            const COUNT: usize = 5;
                            const ALL: [NameClass; 5] = [
                                NameClass::Ordinary, NameClass::Index, NameClass::CanonicalNumericString,
                                NameClass::Length, NameClass::Proto,
                            ];
                            const fn words(self) -> &'static str {
                                match self {
                                    NameClass::Length => "length",
                                    NameClass::Proto => "__proto__ prototype",
                                    _ => "",
                                }
                            }
                        }
                        fn number_to_string(n: f64) -> &'static [u8] { b"" }
                        """ + "\n" + bunNameClassRs + "\n";

        String[] cases = {"", "0", "42", "NaN", "Infinity", "length", "__proto__", "prototype", "hello"};
        for (String name : cases) {
            String expectedVariant = runOracle("classify-name", name);
            String actual = query.execute(base + "fn main() -> NameClass { classify_name(b\"" + name + "\") }").toString();
            assertTrue("mismatch for " + name + ": oracle=" + expectedVariant + " mk=" + actual,
                            actual.contains("(variant NameClass " + expectedVariant + " ()"));
        }
    }

    @Test
    public void moduleKeysMatchesRustcOracle() throws Exception {
        String base = """
                        enum Loader {
                            Js, Jsx, Ts, Tsx, Css, File, Json, Jsonc, Json5, Toml, Yaml, Xml, Text, Wasm, Napi, Html
                        }
                        impl Loader {
                            fn into(self) -> &'static str {
                                match self {
                                    Loader::Json => "json",
                                    Loader::Ts => "ts",
                                    _ => "other",
                                }
                            }
                        }
                        """ + "\n" + bunModuleKeysRs + "\n";

        String oraclePathHex = runOracle("module-keys", "path_of_form", "app.json", "Json");
        evaluate(hexToSchemeByteArray(oraclePathHex),
                        base + "fn main() -> Vec<u8> { path_of_form(b\"app.json\", Loader::Json) }");

        for (String loader : ALL_LOADERS) {
            boolean oracleData = Boolean.parseBoolean(runOracle("module-keys", "parses_text_as_data", loader));
            evaluate(oracleData ? "#t" : "#f",
                            base + "fn main() -> bool { parses_text_as_data(Loader::" + loader + ") }");
            boolean oracleLoad = Boolean.parseBoolean(runOracle("module-keys", "makes_values_at_load", loader));
            evaluate(oracleLoad ? "#t" : "#f",
                            base + "fn main() -> bool { makes_values_at_load(Loader::" + loader + ") }");
        }
    }

    @Test
    public void propertyKeysMatchesRustcOracle() throws Exception {
        String base = """
                        enum PropertyKeyKind {
                            Text, EnginePrivateName, ModulePrivateName, PrivateName, WellKnownSymbol, CreatedSymbol
                        }
                        enum WellKnownSymbol { Iterator, ToStringTag }
                        struct PropertyKey {
                            kind: PropertyKeyKind,
                            text: Option<u32>,
                            owner: Option<u32>,
                            symbol: Option<WellKnownSymbol>,
                            module: Option<u32>,
                            call_number: Option<u32>,
                        }
                        impl PropertyKey {
                            fn default() -> PropertyKey {
                                PropertyKey {
                                    kind: PropertyKeyKind::Text,
                                    text: None,
                                    owner: None,
                                    symbol: None,
                                    module: None,
                                    call_number: None,
                                }
                            }
                        }
                        """ + "\n" + bunPropertyKeysRs + "\n";

        for (String kind : ALL_PROPERTY_KEY_KINDS) {
            String oracleOut = runOracle("property-key", kind, "7");
            String expected = oracleOut.equals("None") ? "(variant Option None ())" : "(variant Option Some (7))";
            evaluate(expected, base + """
                            fn main() -> Option<u32> {
                                let k = PropertyKey {
                                    kind: PropertyKeyKind::""" + kind + """
                                    ,
                                    text: Some(7),
                                    ..PropertyKey::default()
                                };
                                k.string_name()
                            }
                            """);
        }
    }

    // -----------------------------------------------------------------------
    // Part B: Decompilation & Round-Trip Re-Compilation Against rustc Oracle
    // -----------------------------------------------------------------------

    @Test
    public void decompileRustcCompiled31SectionHeaderAndRoundTripVerify() throws Exception {
        // Step 1: Compile a real 31-section Bun AOT image with native rustc binary.
        String compiled = runOracle("emit-program", "3", "2", "3");
        String[] parts = compiled.split(" ");
        assertEquals("OK", parts[0]);
        int compiledSize = Integer.parseInt(parts[1]);
        String compiledHeaderWords = formatWordsAsSchemeArray(parts[2]);

        // Step 2: Decompile the unknown Functions count from ONLY the rustc-compiled 66-word binary header!
        String decompiled = inferDatum.execute(emitBase + """
                        fn main() -> Vec<u32> {
                            let totals = [
                                3, 2, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, _, 0, 0, 0, 0, 0, 0, 0,
                                0,
                            ];
                            let Ok(plan) = plan_sections(&totals) else { return Vec::new(); };
                            Header::new(&plan).to_wire_words()
                        }
                        """, compiledHeaderWords).toString();
        assertEquals("((3))", decompiled);

        // Also decompile from compiled size_in_bytes alone:
        int decompiledFnCount = query.execute(emitBase + """
                        fn main() -> u32 {
                            let totals = [
                                3, 2, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, _, 0, 0, 0, 0, 0, 0, 0,
                                0,
                            ];
                            let Ok(plan) = plan_sections(&totals) else { return 0; };
                            Header::new(&plan).size_in_bytes
                        }
                        """, compiledSize).asInt();
        assertEquals(3, decompiledFnCount);

        // Step 3: Round-trip re-compile the decompiled count with native rustc binary -> bit-for-bit identical!
        String recompiled = runOracle("emit-program", "3", "2", Integer.toString(decompiledFnCount));
        assertEquals(compiled, recompiled);
    }

    @Test
    public void decompileRustcCompiledOverflowAndRoundTripVerify() throws Exception {
        // Step 1: Produce real EmitError::ProgramTooLarge { bytes } with native rustc binary.
        String compiled = runOracle("emit-overflow", "1073741824");
        String[] parts = compiled.split(" ");
        assertEquals("ERR", parts[0]);
        String overflowBytes = parts[1];

        // Step 2: Decompile ALL overflowing Strings counts whose 8-byte-aligned image hits `overflowBytes`.
        // Because Strings element_size = 4 and final image is 8-byte aligned, both 1073741823 and 1073741824
        // round up to 4294967560 bytes.
        String decompiled = inferDatumAll.execute(emitBase + """
                        fn main() -> Result<SectionPlan, EmitError> {
                            let totals = [
                                0, _, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                0,
                            ];
                            plan_sections(&totals)
                        }
                        """, "(variant Result Err ((variant EmitError ProgramTooLarge (" + overflowBytes + "))))").toString();
        assertEquals("((1073741823) (1073741824))", decompiled);

        // Step 3: Round-trip re-compile BOTH decompiled pre-images with native rustc binary -> identical error output!
        assertEquals(compiled, runOracle("emit-overflow", "1073741823"));
        assertEquals(compiled, runOracle("emit-overflow", "1073741824"));
    }

    @Test
    public void decompileDataLoadersSoundAndCompleteAgainstRustcOracle() throws Exception {
        String base = """
                        enum Loader {
                            Js, Jsx, Ts, Tsx, Css, File, Json, Jsonc, Json5, Toml, Yaml, Xml, Text, Wasm, Napi, Html
                        }
                        impl Loader {
                            fn into(self) -> &'static str { "other" }
                        }
                        """ + "\n" + bunModuleKeysRs + "\n";

        String decompiledData = inferAll.execute(base + "fn main() -> bool { parses_text_as_data(_) }", true).toString();
        String decompiledLoad = inferAll.execute(base + "fn main() -> bool { makes_values_at_load(_) }", true).toString();

        for (String loader : ALL_LOADERS) {
            boolean oracleData = Boolean.parseBoolean(runOracle("module-keys", "parses_text_as_data", loader));
            assertEquals("parses_text_as_data soundness/completeness for " + loader,
                            oracleData, decompiledData.contains("(variant Loader " + loader + " ()"));

            boolean oracleLoad = Boolean.parseBoolean(runOracle("module-keys", "makes_values_at_load", loader));
            assertEquals("makes_values_at_load soundness/completeness for " + loader,
                            oracleLoad, decompiledLoad.contains("(variant Loader " + loader + " ()"));
        }
    }

    @Test
    public void decompilePropertyKeyKindsSoundAndCompleteAgainstRustcOracle() throws Exception {
        String base = """
                        enum PropertyKeyKind {
                            Text, EnginePrivateName, ModulePrivateName, PrivateName, WellKnownSymbol, CreatedSymbol
                        }
                        enum WellKnownSymbol { Iterator, ToStringTag }
                        struct PropertyKey {
                            kind: PropertyKeyKind,
                            text: Option<u32>,
                            owner: Option<u32>,
                            symbol: Option<WellKnownSymbol>,
                            module: Option<u32>,
                            call_number: Option<u32>,
                        }
                        impl PropertyKey {
                            fn default() -> PropertyKey {
                                PropertyKey {
                                    kind: PropertyKeyKind::Text,
                                    text: None,
                                    owner: None,
                                    symbol: None,
                                    module: None,
                                    call_number: None,
                                }
                            }
                        }
                        """ + "\n" + bunPropertyKeysRs + "\n";

        String decompiledNone = inferDatumAll.execute(base + """
                        fn main() -> Option<u32> {
                            let k = PropertyKey { kind: _, text: Some(7), ..PropertyKey::default() };
                            k.string_name()
                        }
                        """, "(variant Option None ())").toString();

        for (String kind : ALL_PROPERTY_KEY_KINDS) {
            boolean oracleIsNone = runOracle("property-key", kind, "7").equals("None");
            assertEquals("PropertyKey::string_name decompilation soundness/completeness for " + kind,
                            oracleIsNone, decompiledNone.contains("(variant PropertyKeyKind " + kind + " ()"));
        }
    }

    // -----------------------------------------------------------------------
    // Part C: Adaptive Multi-Core Decompilation & Differential Verification
    // -----------------------------------------------------------------------

    @Test
    public void decompileBatchOfRustcCompiled31SectionImagesAcrossCores() throws Exception {
        int batchSize = 12;
        // Compile all 12 distinct 31-section Bun AOT binary images in parallel using native rustc oracle.
        List<String> compiledOutputs = IntStream.range(0, batchSize).parallel().mapToObj(fnCount -> runOracleUnchecked("emit-program", "3", "2", Integer.toString(fnCount))).toList();
        List<String> compiledHeaderDatums = new ArrayList<>(batchSize);
        for (String out : compiledOutputs) {
            String[] parts = out.split(" ");
            assertEquals("OK", parts[0]);
            compiledHeaderDatums.add(formatWordsAsSchemeArray(parts[2]));
        }

        // Pre-parse the 31-section Bun emitter AST once per worker; each task passes a compiled 66-word header.
        String decompileSource = emitBase + """
                        fn main() -> Vec<u32> {
                            let totals = [
                                3, 2, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, _, 0, 0, 0, 0, 0, 0, 0,
                                0,
                            ];
                            let Ok(plan) = plan_sections(&totals) else { return Vec::new(); };
                            Header::new(&plan).to_wire_words()
                        }
                        """;
        String setup = rustProgram + "\n" + "(define bun-header-ast (rust-parse " + escapeSchemeString(decompileSource) + "))\n" +
                        "(define (decompile-header header-datum-str)\n" +
                        "  (let ((expected (call-with-port (open-input-string header-datum-str) read)))\n" +
                        "    (run 1 (input) (rust-eval bun-header-ast (list (cons #t input)) expected))))\n";

        int maxWorkers = Math.min(4, Runtime.getRuntime().availableProcessors());
        try (ParallelKanren pool = ParallelKanren.createLazy(setup, "decompile-header", maxWorkers)) {
            // Single image (below threshold): stays on 1 core without spinning up extra Truffle contexts.
            assertEquals(1, pool.initializedWorkers());
            ParallelKanren.OrderedResult single = pool.mapOrdered(List.of(compiledHeaderDatums.get(0)), 2);
            assertEquals(1, single.workersUsed());
            assertEquals(1, pool.initializedWorkers());
            assertEquals(List.of("((0))"), single.results());

            // Full 12-image batch (above threshold): fans out across multiple CPU cores in deterministic order.
            ParallelKanren.OrderedResult batch = pool.mapOrdered(compiledHeaderDatums, 2);
            assertEquals(maxWorkers, batch.workersUsed());
            assertEquals(maxWorkers, pool.initializedWorkers());
            assertEquals(batchSize, batch.results().size());
            for (int fnCount = 0; fnCount < batchSize; fnCount++) {
                assertEquals("((" + fnCount + "))", batch.results().get(fnCount));
            }

            // Round-trip re-compile every decompiled count through native rustc oracle in parallel.
            List<String> recompiled = IntStream.range(0, batchSize).parallel().mapToObj(i -> {
                String answer = batch.results().get(i);
                String recovered = answer.substring(2, answer.length() - 2);
                return runOracleUnchecked("emit-program", "3", "2", recovered);
            }).toList();
            assertEquals(compiledOutputs, recompiled);
        }
    }

    @Test
    public void decompileMultiSectionPreImagesAcrossCoresFromSizeAlone() throws Exception {
        // Compile (bytes=3, strings=2, functions=3) with native rustc binary -> keep ONLY size_in_bytes.
        String compiled = runOracle("emit-program", "3", "2", "3");
        String[] parts = compiled.split(" ");
        assertEquals("OK", parts[0]);
        int targetSize = Integer.parseInt(parts[1]);

        // Shard the multi-parameter (strings, functions) inverse search across candidate functions=0..5
        // in parallel across CPU cores: each shard synthesizes ALL strings counts yielding targetSize.
        String setup = rustProgram + "\n" + "(define emit-base " + escapeSchemeString(emitBase) + ")\n" + "(define target-size " + targetSize + ")\n" +
                        "(define (decompile-strings-for-fn-count fn-count)\n" +
                        "  (let ((src (string-append emit-base\n" +
                        "               \"fn main() -> u32 { let totals = [3, _, 0, 0, 0, 0, 0, 0, 0, 0, \"\n" +
                        "               \"0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, \"\n" +
                        "               (number->string fn-count)\n" +
                        "               \", 0, 0, 0, 0, 0, 0, 0, 0]; \"\n" +
                        "               \"let Ok(plan) = plan_sections(&totals) else { return 0; }; \"\n" +
                        "               \"Header::new(&plan).size_in_bytes }\")))\n" +
                        "    (run* (strings) (rust-eval (rust-parse src) (list (cons #t strings)) target-size))))\n";

        List<Integer> fnShards = List.of(0, 1, 2, 3, 4, 5);
        int maxWorkers = Math.min(4, Runtime.getRuntime().availableProcessors());
        try (ParallelKanren pool = ParallelKanren.createLazy(setup, "decompile-strings-for-fn-count", maxWorkers)) {
            ParallelKanren.OrderedResult res = pool.mapOrdered(fnShards, 2);
            assertEquals(maxWorkers, res.workersUsed());
            assertEquals(fnShards.size(), res.results().size());

            // Extract every recovered (strings, functions) pre-image across all shards and round-trip verify
            // each one through the native rustc-compiled Bun AOT oracle!
            Pattern numPattern = Pattern.compile("\\((\\d+)\\)");
            int totalRecovered = 0;
            boolean foundOriginal = false;
            for (int i = 0; i < fnShards.size(); i++) {
                int fnCount = fnShards.get(i);
                Matcher m = numPattern.matcher(res.results().get(i));
                while (m.find()) {
                    int stringsCount = Integer.parseInt(m.group(1));
                    totalRecovered++;
                    if (stringsCount == 2 && fnCount == 3) {
                        foundOriginal = true;
                    }
                    String recompiled = runOracle("emit-program", "3", Integer.toString(stringsCount), Integer.toString(fnCount));
                    String[] rp = recompiled.split(" ");
                    assertEquals("OK", rp[0]);
                    assertEquals("round-trip size mismatch for strings=" + stringsCount + ", functions=" + fnCount,
                                    targetSize, Integer.parseInt(rp[1]));
                }
            }
            assertTrue("must recover the original (strings=2, functions=3) pre-image", foundOriginal);
            // Functions=0..3 each admit 2 alignment-equivalent strings counts (8 total); functions=4,5 exceed targetSize.
            assertEquals(8, totalRecovered);
            assertEquals("()", res.results().get(4));
            assertEquals("()", res.results().get(5));
        }
    }

    // -----------------------------------------------------------------------
    // Part D: End-to-End JS -> Bun AOT Binary Compilation & Real Decompilation
    // -----------------------------------------------------------------------

    // Pretty-prints a decompiled Rust JsExpr S-expression datum back to valid JS source
    // using Bun's src/aot/lower/operator.rs precedence rules (get_precedence / needs_parentheses).
    private static final class SexpParser {
        private final String s;
        private int i;

        SexpParser(String s) {
            this.s = s;
        }

        private void skipWs() {
            while (i < s.length() && Character.isWhitespace(s.charAt(i))) {
                i++;
            }
        }

        Object parse() {
            skipWs();
            if (s.charAt(i) == '(') {
                i++;
                List<Object> list = new ArrayList<>();
                while (true) {
                    skipWs();
                    if (s.charAt(i) == ')') {
                        i++;
                        return list;
                    }
                    list.add(parse());
                }
            }
            int start = i;
            while (i < s.length() && !Character.isWhitespace(s.charAt(i)) && s.charAt(i) != '(' && s.charAt(i) != ')') {
                i++;
            }
            return s.substring(start, i);
        }
    }

    private static int jsBinOpPrecedence(String op) {
        return switch (op) {
            case "BitOr" -> 4;
            case "BitXor" -> 5;
            case "BitAnd" -> 6;
            case "EqEqEq", "NotEqEq" -> 7;
            case "Lt", "Le", "Gt", "Ge" -> 8;
            case "Shl", "Shr" -> 9;
            case "Add", "Sub" -> 10;
            case "Mul", "Div", "Rem" -> 11;
            default -> throw new IllegalArgumentException("Unknown BinOp: " + op);
        };
    }

    private static String jsBinOpSymbol(String op) {
        return switch (op) {
            case "Add" -> "+";
            case "Sub" -> "-";
            case "Mul" -> "*";
            case "Div" -> "/";
            case "Rem" -> "%";
            case "BitAnd" -> "&";
            case "BitOr" -> "|";
            case "BitXor" -> "^";
            case "Shl" -> "<<";
            case "Shr" -> ">>";
            case "Lt" -> "<";
            case "Le" -> "<=";
            case "Gt" -> ">";
            case "Ge" -> ">=";
            case "EqEqEq" -> "===";
            case "NotEqEq" -> "!==";
            default -> throw new IllegalArgumentException("Unknown BinOp: " + op);
        };
    }

    @SuppressWarnings("unchecked")
    private static String formatDecompiledJsExpr(Object node, int parentPrec, boolean isRightChild) {
        List<Object> v = (List<Object>) node;
        if (v.size() < 4 || !"variant".equals(v.get(0))) {
            throw new AssertionError("Unexpected decompiled JsExpr node: " + v);
        }
        String variant = (String) v.get(2);
        List<Object> fields = (List<Object>) v.get(3);
        return switch (variant) {
            case "Param" -> fields.get(0).equals("0") ? "x" : "y";
            case "Int" -> (String) fields.get(0);
            case "Unary" -> {
                String op = (String) ((List<Object>) fields.get(0)).get(2);
                String sym = switch (op) {
                    case "Plus" -> "+";
                    case "Minus" -> "-";
                    case "BitNot" -> "~";
                    case "Not" -> "!";
                    default -> throw new IllegalArgumentException("Unknown UnOp: " + op);
                };
                String inner = formatDecompiledJsExpr(fields.get(1), 13, false);
                yield sym + inner;
            }
            case "Binary" -> {
                String op = (String) ((List<Object>) fields.get(0)).get(2);
                int prec = jsBinOpPrecedence(op);
                String lhs = formatDecompiledJsExpr(fields.get(1), prec, false);
                String rhs = formatDecompiledJsExpr(fields.get(2), prec, true);
                String combined = lhs + " " + jsBinOpSymbol(op) + " " + rhs;
                boolean needParens = isRightChild ? prec <= parentPrec : prec < parentPrec;
                yield needParens ? "(" + combined + ")" : combined;
            }
            default -> throw new IllegalArgumentException("Unknown JsExpr variant: " + variant);
        };
    }

    @SuppressWarnings("unchecked")
    private static String datumToJsSource(String run1Result) {
        // run1Result has shape `((<JsExpr>))`
        List<Object> outer = (List<Object>) new SexpParser(run1Result).parse();
        List<Object> firstAnswer = (List<Object>) outer.get(0);
        return formatDecompiledJsExpr(firstAnswer.get(0), 0, false);
    }

    private static String csvToRustVecInit(String csv) {
        StringBuilder sb = new StringBuilder("let mut v = Vec::new(); ");
        for (String w : csv.split(",")) {
            sb.append("v.push(").append(w).append("); ");
        }
        sb.append("v");
        return sb.toString();
    }

    @Test
    public void compiledJsProgramsMatchRustcBunAotOracleBitForBit() throws Exception {
        String[][] cases = {
                        {"x + 1", "JsExpr::Binary(BinOp::Add, JsExpr::Param(0), JsExpr::Int(1))"},
                        {"(x + 2) * 3", "JsExpr::Binary(BinOp::Mul, JsExpr::Binary(BinOp::Add, JsExpr::Param(0), JsExpr::Int(2)), JsExpr::Int(3))"},
                        {"-(x + 7)", "JsExpr::Unary(UnOp::Minus, JsExpr::Binary(BinOp::Add, JsExpr::Param(0), JsExpr::Int(7)))"},
                        {"!(x === 0)", "JsExpr::Unary(UnOp::Not, JsExpr::Binary(BinOp::EqEqEq, JsExpr::Param(0), JsExpr::Int(0)))"},
                        {"x !== 5", "JsExpr::Binary(BinOp::NotEqEq, JsExpr::Param(0), JsExpr::Int(5))"},
                        {"(x & 255) | (y << 8)",
                                        "JsExpr::Binary(BinOp::BitOr, JsExpr::Binary(BinOp::BitAnd, JsExpr::Param(0), JsExpr::Int(255)), JsExpr::Binary(BinOp::Shl, JsExpr::Param(1), JsExpr::Int(8)))"},
        };

        String compilerBase = emitBase + "\n" + JS_AOT_COMPILER_AND_DECOMPILER + "\n";
        for (String[] tc : cases) {
            String jsSrc = tc[0];
            String rustAst = tc[1];

            // 1. Compile real JS expression through native rustc-compiled Bun AOT compiler
            // (unmodified emit/{mod,layout,functions,output}.rs + ir/{sections,body,body_decode,ids}.rs).
            String oracleOut = runOracle("compile-js", jsSrc);
            String[] p = oracleOut.split(" ");
            assertEquals("OK", p[0]);
            String oracleSize = p[1];
            String oracleHeader = formatWordsAsSchemeArray(p[2]);
            String oracleFn = formatWordsAsSchemeArray(p[3]);
            String oracleCode = formatWordsAsSchemeArray(p[4]);

            // 2. Compile exact same JS AST through our miniKanren Rust interpreter and assert
            // bit-for-bit equality of size_in_bytes, 66-word Header, 28-word Function record, and Code bytecode!
            evaluate("(tuple " + oracleSize + " " + oracleHeader + " " + oracleFn + " " + oracleCode + ")",
                            compilerBase + "fn main() -> (u32, Vec<u32>, Vec<u32>, Vec<u32>) { compile_bun_aot_expr(" + rustAst + ", 2) }");

            // 3. Validate the emitted Code bytecode stream with unmodified upstream Body::check_stream().
            String valueCount = p[3].split(",")[3];
            String checkOut = runOracle("check-bytecode", "1", valueCount, p[4]);
            assertTrue("bytecode check must succeed for " + jsSrc + ": " + checkOut, checkOut.startsWith("VALID "));
        }
    }

    @Test
    public void decompileJsOperatorsAndConstantsByRunningForwardCompilerBackward() throws Exception {
        // Compile "(x + 7) * 3" with native rustc-compiled Bun AOT compiler.
        String compiled = runOracle("compile-js", "(x + 7) * 3");
        String[] p = compiled.split(" ");
        assertEquals("OK", p[0]);
        String targetTuple = "(tuple " + p[1] + " " + formatWordsAsSchemeArray(p[2]) + " " + formatWordsAsSchemeArray(p[3]) + " " + formatWordsAsSchemeArray(p[4]) + ")";

        // Run the LITERAL forward Bun AOT compiler BACKWARD in miniKanren with 5 simultaneous logic holes
        // (outer BinOp, inner BinOp, param index, constant 1, constant 2) given ONLY the rustc-compiled binary image!
        String compilerBase = emitBase + "\n" + JS_AOT_COMPILER_AND_DECOMPILER + "\n";
        String recovered = inferDatum.execute(compilerBase + """
                        fn main() -> (u32, Vec<u32>, Vec<u32>, Vec<u32>) {
                            match _ {
                                (op1, op2, param_idx, c1, c2) => {
                                    let ast = JsExpr::Binary(
                                        op1,
                                        JsExpr::Binary(op2, JsExpr::Param(param_idx), JsExpr::Int(c1)),
                                        JsExpr::Int(c2),
                                    );
                                    compile_bun_aot_expr(ast, 2)
                                }
                            }
                        }
                        """, targetTuple).toString();
        assertTrue("must recover Mul, Add, Param(0), 7, 3 from compiled bytecode: " + recovered,
                        recovered.contains("(variant BinOp Mul () 2)") && recovered.contains("(variant BinOp Add () 0)") && recovered.contains(" 0 7 3)"));
    }

    @Test
    public void decompileArbitraryRustcCompiledJsProgramsAcrossCoresAndRoundTripVerify() throws Exception {
        String[][] programs = {
                        {"x + 1", "x + 1"},
                        {"(x + 2) * 3", "(x + 2) * 3"},
                        {"-(x + 7)", "-(x + 7)"},
                        {"!(x === 0)", "!(x === 0)"},
                        {"x !== 5", "x !== 5"},
                        {"(x & 255) | (y << 8)", "x & 255 | y << 8"},
                        {"~x + y", "~x + y"},
                        {"((x - 1) * (y + 4)) >> 2", "(x - 1) * (y + 4) >> 2"},
        };

        // Step 1: Compile all 8 real JS programs in parallel with the native rustc-compiled Bun AOT compiler.
        List<String> compiledList = IntStream.range(0, programs.length).parallel().mapToObj(i -> runOracleUnchecked("compile-js", programs[i][0])).toList();

        // Build per-image decompile tasks containing ONLY the raw rustc-compiled (size, header, fn, code) words
        // — ZERO AST shape hints!
        List<String> rustDecompileTasks = new ArrayList<>(programs.length);
        for (String out : compiledList) {
            String[] p = out.split(" ");
            assertEquals("OK", p[0]);
            String taskBody = String.format(Locale.ROOT,
                            "fn main() -> JsExpr { let hdr = { %s }; let fnw = { %s }; let code = { %s }; decompile_and_verify_bun_aot(%s, hdr, fnw, code) }",
                            csvToRustVecInit(p[2]), csvToRustVecInit(p[3]), csvToRustVecInit(p[4]), p[1]);
            rustDecompileTasks.add(taskBody);
        }

        // Step 2: Run self-verifying Bun AOT decompilation in miniKanren with adaptive multicore ParallelKanren.
        String compilerBase = emitBase + "\n" + JS_AOT_COMPILER_AND_DECOMPILER + "\n";
        String setup = rustProgram + "\n" + "(define bun-compiler-base " + escapeSchemeString(compilerBase) + ")\n" +
                        "(define (decompile-bun-image main-fn)\n" +
                        "  (run 1 (ast) (rust-eval (rust-parse (string-append bun-compiler-base \"\\n\" main-fn)) '() ast)))\n";

        int maxWorkers = Math.min(4, Runtime.getRuntime().availableProcessors());
        try (ParallelKanren pool = ParallelKanren.createLazy(setup, "decompile-bun-image", maxWorkers)) {
            // Single image (below threshold): stays on 1 core without spinning up extra Truffle contexts.
            assertEquals(1, pool.initializedWorkers());
            ParallelKanren.OrderedResult single = pool.mapOrdered(List.of(rustDecompileTasks.get(0)), 2);
            assertEquals(1, single.workersUsed());
            assertEquals(1, pool.initializedWorkers());
            assertEquals("x + 1", datumToJsSource(single.results().get(0)));

            // Full 8-program batch (above threshold): fans out across CPU cores in deterministic order!
            ParallelKanren.OrderedResult batch = pool.mapOrdered(rustDecompileTasks, 2);
            assertEquals(maxWorkers, batch.workersUsed());
            assertEquals(maxWorkers, pool.initializedWorkers());
            assertEquals(programs.length, batch.results().size());

            // Step 3: Pretty-print every decompiled AST back to JS source, verify exact semantic recovery
            // (including distinguishing !(x === 0) from x !== 5!), and round-trip re-compile ALL 8 in parallel
            // through native rustc-compiled bun_aot_oracle asserting BIT-FOR-BIT EQUALITY of full binary images!
            List<String> decompiledSources = new ArrayList<>(programs.length);
            for (int i = 0; i < programs.length; i++) {
                String jsRecovered = datumToJsSource(batch.results().get(i));
                decompiledSources.add(jsRecovered);
                assertEquals("decompiled JS source mismatch for program #" + i, programs[i][1], jsRecovered);
            }

            List<String> recompiledList = IntStream.range(0, programs.length).parallel().mapToObj(i -> runOracleUnchecked("compile-js", decompiledSources.get(i))).toList();
            assertEquals(compiledList, recompiledList);
        }
    }
}
