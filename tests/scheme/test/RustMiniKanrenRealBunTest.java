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
        bunModRs = readUpstream("mod.rs");
        bunLayoutRs = readUpstream("layout.rs");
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
}
