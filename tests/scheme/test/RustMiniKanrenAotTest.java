package scheme.test;

import static org.junit.Assert.assertEquals;

import org.graalvm.polyglot.Value;
import org.junit.Test;

/** Exercises the Rust operations used by Bun's AOT section layout. */
public class RustMiniKanrenAotTest extends RustMiniKanrenFixture {

    // Bun's AOT emitter layout.rs, lines 158–160 at 8d5672c5529049f1a9a3453d07e6cd6a1564abc7.
    private static final String BUN_ROUND_UP = """
                    fn round_up(offset: u64, alignment: u64) -> u64 {
                        offset.saturating_add(alignment - 1) / alignment * alignment
                    }
                    """;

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
    public void bunAotSectionAlignment() {
        evaluate("(tuple 16 16 0 24 18446744073709551608)", BUN_ROUND_UP + """
                        fn main() {
                            (round_up(13, 4), round_up(16, 8), round_up(0, 8),
                             round_up(17, 8), round_up(18446744073709551615, 8))
                        }
                        """);
        assertEquals("()", query.execute(BUN_ROUND_UP + "fn main() { round_up(13, 0) }").toString());
        assertEquals("()", query.execute(BUN_ROUND_UP + "fn main() { round_up(18446744073709551616, 8) }").toString());
        evaluate("-2", "-7 / 3");
    }

    @Test
    public void bunAotSectionSizeScalars() {
        // Isolate the cast, index, and saturating product from plan_sections in Bun's layout.rs.
        evaluate("(tuple 103079215128 1 18446744073709551615 0)", """
                        fn section_bytes(count: u64, element_size: u32) -> u64 {
                            count.saturating_mul(element_size as u64)
                        }
                        fn main() {
                            let count = [7, 4294967297][1 as usize];
                            (section_bytes(count, 24), count as u32,
                             section_bytes(18446744073709551615, 2),
                             section_bytes(18446744073709551615, 0))
                        }
                        """);
        evaluate("(tuple 18446744073709551615 2 -1 -1 4294967300)", """
                        fn cast_cases(signed: i32, wide: u64, largest: u64, byte: u16) {
                            (-signed as u64, wide as u32 / 2, byte as i8 as i16,
                             largest as isize, wide as usize)
                        }
                        fn main() { cast_cases(1, 4294967300, 18446744073709551615, 255) }
                        """);
        assertEquals(41, query.execute("_ + (4294967297 as u32)", 42).asInt());
    }

    @Test
    public void checkedIntegerConversionsYieldResults() {
        evaluate("(tuple 0 4294967295 -1 -1 0)", """
                        fn checked(n: i128) -> i128 {
                            match u32::try_from(n) {
                                Result::Ok(value) => value as i128,
                                Result::Err(_) => -1
                            }
                        }
                        fn main() {
                            let too_large = 4294967296;
                            (checked(0), checked(4294967295), checked(too_large), checked(-1),
                             too_large as u32)
                        }
                        """);
        evaluate("(tuple (variant Result Ok (-128)) (variant Result Err (TryFromIntError)) 1)", """
                        fn main() {
                            let mut calls = 0;
                            let accepted = i8::try_from(-128);
                            let rejected = i8::try_from({ calls = calls + 1; 128 });
                            (accepted, rejected, calls)
                        }
                        """);
    }

    @Test
    public void checkedSectionSizeCanReturnFromLetElse() {
        evaluate("(tuple (variant Result Ok (4294967295)) (variant Result Err (4294967296)))", """
                        fn section_limit(offset: u64) {
                            let Ok(size) = u32::try_from(offset) else { return Err(offset); };
                            Ok(size + 1)
                        }
                        fn main() { (section_limit(4294967294), section_limit(4294967296)) }
                        """);
    }

    @Test
    public void namedVariantFieldsPreserveLabelsAndEvaluationOrder() {
        evaluate("(tuple 4294967296 21 3 2)", """
                        enum EmitError {
                            ProgramTooLarge { bytes: u64 },
                            Other { first: i32, last: i32 },
                            Unknown,
                        }
                        struct SectionPlan { sections: i32, size_in_bytes: i32 }
                        fn oversized(offset: u64) -> EmitError {
                            EmitError::ProgramTooLarge { bytes: offset }
                        }
                        fn main() {
                            let bytes = match oversized(4294967296) {
                                EmitError::ProgramTooLarge { bytes } => bytes,
                                _ => 0,
                            };
                            let mut count = 0;
                            let error = EmitError::Other {
                                last: { count = count + 1; count },
                                first: { count = count + 1; count },
                            };
                            let sections = match error {
                                EmitError::Other { first, last: end } => first * 10 + end,
                                _ => 0,
                            };
                            let adjust = match EmitError::Unknown {
                                EmitError::Unknown => true,
                                _ => false,
                            };
                            let adjusted_size = sections - 18;
                            let size_in_bytes = if adjust { adjusted_size } else { 0 };
                            let plan = SectionPlan { sections, size_in_bytes };
                            (bytes, plan.sections, plan.size_in_bytes, count)
                        }
                        """);
        assertEquals(40, query.execute("""
                        enum Reply { Pair { first: i32, second: i32 } }
                        fn main() {
                            match (Reply::Pair { second: 2, first: _ }) {
                                Reply::Pair { second: 2, first } => first + 2,
                                _ => 0,
                            }
                        }
                        """, 42).asInt());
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
