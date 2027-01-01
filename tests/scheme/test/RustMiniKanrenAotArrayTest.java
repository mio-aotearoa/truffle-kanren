package scheme.test;

import static org.junit.Assert.assertEquals;

import org.graalvm.polyglot.Value;
import org.junit.Test;

/** Exercises borrowed arrays, array maps, and constants used by Bun's AOT layout. */
public class RustMiniKanrenAotArrayTest extends RustMiniKanrenFixture {

    @Test
    public void initializesBunRunningCountsUsingTheSchemaLength() {
        // The initializer from Bun's set_first_indices, with the generated ProgramList count.
        evaluate("(array" + " 0".repeat(31) + ")", """
                        enum ProgramList { Bytes }
                        impl ProgramList { const COUNT: usize = 31; }
                        fn main() {
                            let mut running = [0; ProgramList::COUNT];
                            running
                        }
                        """);
    }

    @Test
    public void arrayRepetitionEvaluatesTheOperandOnceEvenAtLengthZero() {
        evaluate("(tuple (array 1 1) (array) 2)", """
                        const COUNT: usize = 2;
                        fn main() {
                            let mut x = 0;
                            let twice = [{ x = x + 1; x }; COUNT];
                            let empty = [{ x = x + 1; x }; 0];
                            (twice, empty, x)
                        }
                        """);
        evaluate("(array 7 7 7)", "const VALUES: [u8; 3] = [7; 3]; fn main() { VALUES }");
        assertEquals(42, query.execute("fn main() { let xs = [_; 2]; xs[0] + xs[1] }", 84).asInt());
    }

    @Test
    public void arrayRepetitionChecksConstantLengthsAndIndexes() {
        assertEquals("()", query.execute("fn main() { let n = 2; [0; n] }").toString());
        assertEquals("()", query.execute("[0; -1]").toString());
        assertEquals("()", query.execute("[0; 2147483648]").toString());
        assertEquals("()", query.execute("[0; 18446744073709551616]").toString());
        assertEquals("()", query.execute("[0; 2][2]").toString());
    }

    @Test
    public void layoutFunctionsCanIndexBorrowedArrays() {
        evaluate("(variant Result Ok ((record Layout ((starts array 264 272)))))", """
                        const COUNT: usize = 2;
                        struct Layout { starts: [u32; COUNT] }
                        fn layout(totals: &[u64; COUNT]) -> Result<Layout, i32> {
                            let starts = [totals[0] as u32, totals[1] as u32];
                            Ok(Layout { starts: starts })
                        }
                        fn main() { layout(&[264, 272]) }
                        """);
    }

    @Test
    public void bunAotArrayMapWithImmutableCaptures() {
        // Use the section size and alignment operations with a fixed starting offset.
        evaluate("(tuple (array 103079215144 88 136) 103079215144 42)", BUN_ROUND_UP + """
                        fn aligned_sections(offset: u64, element_size: u32) {
                            let totals = [3, 5, 4294967297];
                            let counts = [2, 0, 1].map(|list| totals[list as usize]);
                            let starts = counts.map(|count: u64| {
                                let size = count.saturating_mul(element_size as u64);
                                round_up(offset.saturating_add(size), 4)
                            });
                            let first = || starts[0];
                            let subtract = |a, b,| -> i32 { a - b };
                            (starts, first(), subtract(45, 3))
                        }
                        fn main() { aligned_sections(16, 24) }
                        """);
        evaluate("(array)", "[].map(|x: i32| x + 1)");
        Value mapped = context.eval("scheme", "(import (scheme base)) '(array 42 4)");
        assertEquals(21, query.execute("[_, 2].map(|x| x + x)", mapped).asInt());
    }

    @Test
    public void bunAotArrayMapCarriesSequentialOffsets() {
        evaluate("(tuple (array 16 52 68) 96)", BUN_ROUND_UP + """
                        fn aligned_sections(header: u64, element_size: u32) {
                            let mut offset = header;
                            let totals = [3, 5, 7];
                            let starts = [2, 0, 1].map(|list| {
                                let start = offset;
                                let size = (totals[list as usize] as u64).saturating_mul(element_size as u64);
                                offset = round_up(offset.saturating_add(size), 4);
                                start
                            });
                            (starts, round_up(offset, 8))
                        }
                        fn main() { aligned_sections(16, 5) }
                        """);
    }

    @Test
    public void bunAotLayoutConstants() {
        // ProgramList generated from Bun's pinned AOT schema, with attributes omitted.
        evaluate("(tuple 264 31 0 1 13 936 20 0)", """
                        struct Header;
                        impl Header { pub const WORDS: usize = 66; }
                        const HEADER_SIZE_IN_BYTES: usize = Header::WORDS * 4;
                        enum ProgramList {
                            Bytes = 0, Words = 1, Strings = 2, PropertyKeys = 3, Types = 4,
                            ClassParts = 5, TypeSites = 6, DeclaredTypes = 7, ExpectedResults = 8,
                            Layouts = 9, Fields = 10, StaticFields = 11, Variables = 12,
                            Modules = 13, ModuleRequests = 14, ModuleExports = 15,
                            SyntheticExports = 16, RequiredNames = 17, ColumnAdjustments = 18,
                            ModuleFailures = 19, EvalScopes = 20, EvalBindings = 21,
                            Functions = 22, Code = 23, DataNodes = 24, DataMembers = 25,
                            Data = 26, Entries = 27, HostReads = 28, RuntimeFunctions = 29,
                            WebAssemblyModules = 30,
                        }
                        impl ProgramList {
                            pub const COUNT: usize = 31;
                            pub const ALL: [ProgramList; 31] = [
                                ProgramList::Bytes, ProgramList::Words, ProgramList::Strings,
                                ProgramList::PropertyKeys, ProgramList::Types, ProgramList::ClassParts,
                                ProgramList::TypeSites, ProgramList::DeclaredTypes, ProgramList::ExpectedResults,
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
                        fn section_slot(list: ProgramList) -> usize { list as usize }
                        fn byte_count(list: ProgramList, record_count: u64) -> usize {
                            record_count as usize * list.element_size()
                        }
                        fn main() {
                            let lists = ProgramList::ALL;
                            (HEADER_SIZE_IN_BYTES, ProgramList::COUNT,
                             section_slot(lists[0]), section_slot(lists[1]), section_slot(lists[13]),
                             byte_count(lists[13], 9), byte_count(lists[1], 5), byte_count(lists[0], 0))
                        }
                        """);
    }
}
