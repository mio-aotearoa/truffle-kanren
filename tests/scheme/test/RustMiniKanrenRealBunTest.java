package scheme.test;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNotNull;

import java.io.IOException;
import java.io.InputStream;
import java.nio.charset.StandardCharsets;

import org.junit.BeforeClass;
import org.junit.Test;

/**
 * Parses and executes unmodified upstream Bun Rust sources ({@code src/aot/emit/mod.rs} and
 * {@code src/aot/emit/layout.rs} from {@code oven-sh/bun} at commit
 * {@code 8d5672c5529049f1a9a3453d07e6cd6a1564abc7}) through {@code rust.scm} both forward and in
 * reverse.
 */
public class RustMiniKanrenRealBunTest extends RustMiniKanrenFixture {

    private static final String COMPACT_SCHEMA = """
                    const MAGIC: u32 = 1112886853;
                    const SCHEMA_HASH: u64 = 987654321;
                    enum LimitId { MaxProgramIds }
                    enum ProgramList { Strings, Bytes, Functions }
                    impl ProgramList {
                        const COUNT: usize = 3;
                        const ALL: [ProgramList; 3] = [
                            ProgramList::Strings,
                            ProgramList::Bytes,
                            ProgramList::Functions,
                        ];
                        fn element_size(self) -> usize {
                            match self {
                                ProgramList::Strings => 8,
                                ProgramList::Bytes => 1,
                                ProgramList::Functions => 16,
                            }
                        }
                    }
                    struct Section { offset_in_bytes: u32, count: u32 }
                    struct Header {
                        magic: u32,
                        schema_hash: u64,
                        size_in_bytes: u32,
                        sections: [Section; 3],
                    }
                    impl Header { const WORDS: usize = 8; }
                    """;

    // Bun's real 31-variant generated ProgramList schema from src/aot/ir/generated.rs.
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
                    impl Header { const WORDS: usize = 69; }
                    """;

    private static String bunModRs;
    private static String bunLayoutRs;
    private static String bunModuleKeysRs;
    private static String bunNameClassRs;
    private static String bunPropertyKeysRs;
    private static String bunSectionsRs;
    private static String compactProgramBase;
    private static String full31ProgramBase;

    private static String readUpstream(String name) throws IOException {
        String path = "/rust-minikanren/upstream-bun/" + name;
        try (InputStream resource = RustMiniKanrenRealBunTest.class.getResourceAsStream(path)) {
            assertNotNull(path, resource);
            return new String(resource.readAllBytes(), StandardCharsets.UTF_8);
        }
    }

    @BeforeClass
    public static void loadUpstreamBun() throws IOException {
        bunModRs = readUpstream("emit/mod.rs");
        bunLayoutRs = readUpstream("emit/layout.rs");
        bunModuleKeysRs = readUpstream("module_keys.rs");
        bunNameClassRs = readUpstream("ir/name_class.rs");
        bunPropertyKeysRs = readUpstream("ir/property_keys.rs");
        bunSectionsRs = readUpstream("ir/sections.rs");
        compactProgramBase = COMPACT_SCHEMA + "\n" + bunModRs + "\n" + bunLayoutRs + "\n";
        full31ProgramBase = FULL_31_SCHEMA + "\n" + bunModRs + "\n" + bunLayoutRs + "\n";
    }

    @Test
    public void roundUpAndByteCountForwardAndReverse() {
        evaluate("16", compactProgramBase + "fn main() -> u64 { round_up(13, 8) }");
        assertEquals("((9) (10) (11) (12) (13) (14) (15) (16))",
                        inferAll.execute(compactProgramBase + "fn main() -> u64 { round_up(_, 8) }", 16).toString());

        evaluate("560", full31ProgramBase + "fn main() -> usize { byte_count(ProgramList::Functions, 5) }");
        assertEquals("((5))", inferAll.execute(
                        full31ProgramBase + "fn main() -> usize { byte_count(ProgramList::Functions, _) }",
                        560).toString());
    }

    @Test
    public void planSectionsAndHeaderNewForwardAndReverse() {
        evaluate("(record Header ((magic . 1112886853) (schema_hash . 987654321) (size_in_bytes . 80)" + " (sections array" + " (record Section ((offset_in_bytes . 32) (count . 5)))" +
                        " (record Section ((offset_in_bytes . 72) (count . 1)))" + " (record Section ((offset_in_bytes . 76) (count . 0))))))",
                        compactProgramBase + """
                                        fn main() -> Header {
                                            let Ok(plan) = plan_sections(&[5, 1, 0]) else {
                                                return Header {
                                                    magic: 0,
                                                    schema_hash: 0,
                                                    size_in_bytes: 0,
                                                    sections: [Section { offset_in_bytes: 0, count: 0 }; 3],
                                                };
                                            };
                                            Header::new(&plan)
                                        }
                                        """);

        // Backward execution through real layout.rs Header::new -> plan_sections -> round_up:
        // synthesize the unknown Strings record count that yields Header.size_in_bytes == 80.
        assertEquals(5, query.execute(compactProgramBase + """
                        fn main() -> u32 {
                            let Ok(plan) = plan_sections(&[_, 1, 0]) else { return 0; };
                            Header::new(&plan).size_in_bytes
                        }
                        """, 80).asInt());
    }

    @Test
    public void overflowCallsRealModRsEmitErrorLimitAndReverses() {
        // Real layout.rs plan_sections overflows u32 -> Err(EmitError::ProgramTooLarge { bytes }),
        // then calls real mod.rs EmitError::limit(self) -> LimitId::MaxProgramIds.
        evaluate("(variant LimitId MaxProgramIds () 0)", compactProgramBase + """
                        fn main() -> LimitId {
                            match plan_sections(&[536870912, 0, 0]) {
                                Err(e) => e.limit(),
                                _ => LimitId::MaxProgramIds,
                            }
                        }
                        """);

        // Reverse overflow synthesis: find the exact Strings count that causes plan_sections
        // to return Err(EmitError::ProgramTooLarge { bytes: 4294967328 }).
        assertEquals("((536870912))", inferDatum.execute(compactProgramBase + """
                        fn main() -> Result<SectionPlan, EmitError> {
                            plan_sections(&[_, 0, 0])
                        }
                        """, "(variant Result Err ((variant EmitError ProgramTooLarge (4294967328))))").toString());
    }

    @Test
    public void full31VariantSchemaPlanSectionsForwardAndReverse() {
        // HEADER_SIZE_IN_BYTES = 69 * 4 = 276.
        // Putting 3 Bytes (3 bytes -> aligned to 280), 2 Strings (8 bytes -> 288),
        // and 1 Function (112 bytes -> 400) yields size_in_bytes = 400.
        evaluate("400", full31ProgramBase + """
                        fn main() -> u32 {
                            let totals = [
                                3, 2, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
                                0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
                                0,
                            ];
                            let Ok(plan) = plan_sections(&totals) else { return 0; };
                            Header::new(&plan).size_in_bytes
                        }
                        """);

        // Reverse across all 31 real Bun sections: synthesize the unknown Functions count
        // (index 22, 112 bytes each) that produces a 624-byte program image (400 + 2*112 = 624).
        assertEquals(3, query.execute(full31ProgramBase + """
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
                        """, 624).asInt());
    }

    @Test
    public void moduleKeysForwardAndReverseLoaderSynthesis() {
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

        evaluate("#t", base + "fn main() -> bool { is_jsonc_file_name(b\"tsconfig.app.json\") }");
        evaluate("#t", base + "fn main() -> bool { is_url_with_text(b\"data:text/js,1\") }");
        evaluate("(array 97 46 106 115 111 110 63 106 115 111 110)",
                        base + "fn main() -> Vec<u8> { path_of_form(b\"a.json\", Loader::Json) }");

        // Reverse execution of real src/aot/module_keys.rs parses_text_as_data (via matches!):
        // synthesizes all 7 Loader variants that Bun parses as data.
        assertEquals("(((variant Loader Json () 6)) ((variant Loader Jsonc () 7))" + " ((variant Loader Json5 () 8)) ((variant Loader Toml () 9))" +
                        " ((variant Loader Yaml () 10)) ((variant Loader Xml () 11))" + " ((variant Loader Text () 12)))",
                        inferAll.execute(base + "fn main() -> bool { parses_text_as_data(_) }", true).toString());
    }

    @Test
    public void irNameClassConstFnTablesAndClassifyName() {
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

        evaluate("3", base + "fn main() -> usize { CLASSIFIED_WORD_COUNT }");
        evaluate("9", base + "fn main() -> usize { MAX_WORD_LENGTH }");
        evaluate("(variant NameClass Index () 1)", base + "fn main() -> NameClass { classify_name(b\"42\") }");
        evaluate("(variant NameClass CanonicalNumericString () 2)",
                        base + "fn main() -> NameClass { classify_name(b\"NaN\") }");
        evaluate("(variant NameClass Length () 3)", base + "fn main() -> NameClass { classify_name(b\"length\") }");
        evaluate("(variant NameClass Proto () 4)", base + "fn main() -> NameClass { classify_name(b\"__proto__\") }");
        evaluate("(variant NameClass Ordinary () 0)", base + "fn main() -> NameClass { classify_name(b\"hello\") }");
    }

    @Test
    public void irPropertyKeysForwardAndReverse() {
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

        evaluate("(variant Option Some (7))",
                        base + "fn main() -> Option<u32> { PropertyKey::from_text(7).string_name() }");
        evaluate("(variant Option None ())",
                        base + "fn main() -> Option<u32> { PropertyKey::from_well_known_symbol(WellKnownSymbol::Iterator).string_name() }");

        // Reverse: synthesize every PropertyKeyKind whose string_name() returns None even when text is Some(7).
        assertEquals("(((variant PropertyKeyKind WellKnownSymbol () 4)) ((variant PropertyKeyKind CreatedSymbol () 5)))",
                        inferDatumAll.execute(base + """
                                        fn main() -> Option<u32> {
                                            let k = PropertyKey { kind: _, text: Some(7), ..PropertyKey::default() };
                                            k.string_name()
                                        }
                                        """, "(variant Option None ())").toString());
    }

    @Test
    public void irSectionsMutableSectionWriter() {
        String base = """
                        enum ProgramList { Bytes, Strings, Functions }
                        impl ProgramList {
                            const COUNT: usize = 3;
                            fn element_size(self) -> usize {
                                match self {
                                    ProgramList::Bytes => 1,
                                    ProgramList::Strings => 8,
                                    ProgramList::Functions => 16,
                                }
                            }
                        }
                        """ + "\n" + bunSectionsRs + "\n";

        evaluate("(tuple (record WireSpan ((first . 2) (count . 1)))" + " (record WireSpan ((first . 10) (count . 4))) 4 3)",
                        base + """
                                        fn main() -> (WireSpan, WireSpan, u64, u32) {
                                            let mut w = SectionWriter::new([10, 2, 0]);
                                            let s1 = w.push_records(ProgramList::Strings, &[100, 200], 1);
                                            let s2 = w.push_bytes(b"bun!");
                                            (s1, s2, w.count_of(ProgramList::Bytes), w.next_index(ProgramList::Strings))
                                        }
                                        """);
    }

    @Test
    public void parsesUnmodifiedCoreCompilerFilesVerbatim() throws IOException {
        for (String file : new String[]{"lib.rs", "compile.rs", "emit/output.rs", "emit/positions.rs", "ir/wtf8.rs"}) {
            String src = readUpstream(file) + "\nfn main() -> i32 { 1 }\n";
            evaluate("1", src);
        }
    }
}
