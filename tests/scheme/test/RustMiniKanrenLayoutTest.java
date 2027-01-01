package scheme.test;

import static org.junit.Assert.assertEquals;

import org.junit.Test;

/** Runs the upstream AOT planner against a small schema. */
public class RustMiniKanrenLayoutTest extends RustMiniKanrenFixture {

    // The SectionPlan, plan_sections, and round_up definitions are from Bun's MIT-licensed
    // src/aot/emit/layout.rs at 8d5672c5529049f1a9a3453d07e6cd6a1564abc7.
    private static final String BUN_LAYOUT = """
                    enum ProgramList { Bytes, Words, Strings }
                    impl ProgramList {
                        const COUNT: usize = 3;
                        const ALL: [ProgramList; 3] = [ProgramList::Bytes, ProgramList::Words, ProgramList::Strings];
                        const ELEMENT_SIZES: [usize; 3] = [1, 4, 16];
                        const fn element_size(self) -> usize { Self::ELEMENT_SIZES[self as usize] }
                    }
                    struct Header;
                    impl Header { const WORDS: usize = 66; }
                    struct Section { offset_in_bytes: u32, count: u32 }
                    enum EmitError { ProgramTooLarge { bytes: u64 }, }
                    const HEADER_SIZE_IN_BYTES: usize = Header::WORDS * 4;

                    struct SectionPlan {
                        sections: [Section; ProgramList::COUNT],
                        size_in_bytes: u32,
                    }

                    fn plan_sections(totals: &ListCounts) -> Result<SectionPlan, EmitError> {
                        let mut offset = HEADER_SIZE_IN_BYTES as u64;
                        let starts = ProgramList::ALL.map(|list| {
                            let start = offset;
                            let size = totals[list as usize].saturating_mul(list.element_size() as u64);
                            offset = round_up(offset.saturating_add(size), 4);
                            start
                        });
                        offset = round_up(offset, 8);
                        let Ok(size_in_bytes) = u32::try_from(offset) else {
                            return Err(EmitError::ProgramTooLarge { bytes: offset });
                        };
                        let sections = ProgramList::ALL.map(|list| Section {
                            offset_in_bytes: u32::try_from(starts[list as usize])
                                .expect("a section starts before the end"),
                            count: totals[list as usize] as u32,
                        });
                        Ok(SectionPlan {
                            sections,
                            size_in_bytes,
                        })
                    }

                    fn round_up(offset: u64, alignment: u64) -> u64 {
                        offset.saturating_add(alignment - 1) / alignment * alignment
                    }

                    fn main() {
                        (plan_sections(&[5, 1, 0]), plan_sections(&[4294967040, 0, 0]))
                    }
                    """;

    @Test
    public void plansSectionsAndRejectsAnOversizedProgram() {
        evaluate("(tuple (variant Result Ok ((record SectionPlan ((sections array " + "(record Section ((offset_in_bytes . 264) (count . 5))) " +
                        "(record Section ((offset_in_bytes . 272) (count . 1))) " + "(record Section ((offset_in_bytes . 276) (count . 0)))) " + "(size_in_bytes . 280))))) " +
                        "(variant Result Err ((variant EmitError ProgramTooLarge (4294967304)))))",
                        BUN_LAYOUT);
    }

    @Test
    public void parsesModuleAttributesVisibilityImportsAndCfgTest() {
        evaluate("(tuple (variant Result Ok ((record SectionPlan ((sections array " + "(record Section ((offset_in_bytes . 264) (count . 5))) " +
                        "(record Section ((offset_in_bytes . 272) (count . 1))) " + "(record Section ((offset_in_bytes . 276) (count . 0)))) " + "(size_in_bytes . 280))))) " +
                        "(variant Result Err ((variant EmitError ProgramTooLarge (4294967304)))))",
                        """
                                        use super::{Header, ListCounts, ProgramList};
                                        #[cfg(test)]
                                        use super::extra::{UnusedA, UnusedB};

                                        enum ProgramList { Bytes, Words, Strings }
                                        impl ProgramList {
                                            pub const COUNT: usize = 3;
                                            pub const ALL: [ProgramList; 3] = [ProgramList::Bytes, ProgramList::Words, ProgramList::Strings];
                                            const ELEMENT_SIZES: [usize; 3] = [1, 4, 16];
                                            pub const fn element_size(self) -> usize { Self::ELEMENT_SIZES[self as usize] }
                                        }
                                        struct Header;
                                        impl Header { pub const WORDS: usize = 66; }

                                        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
                                        pub struct Section {
                                            pub offset_in_bytes: u32,
                                            pub(crate) count: u32,
                                        }

                                        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
                                        pub enum EmitError {
                                            ProgramTooLarge { bytes: u64 },
                                        }

                                        const HEADER_SIZE_IN_BYTES: usize = Header::WORDS * 4;

                                        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
                                        pub struct SectionPlan {
                                            pub sections: [Section; ProgramList::COUNT],
                                            pub size_in_bytes: u32,
                                        }

                                        #[allow(dead_code)]
                                        pub fn plan_sections(totals: &ListCounts) -> Result<SectionPlan, EmitError> {
                                            let mut offset = HEADER_SIZE_IN_BYTES as u64;
                                            let starts = ProgramList::ALL.map(|list| {
                                                let start = offset;
                                                let size = totals[list as usize].saturating_mul(list.element_size() as u64);
                                                offset = round_up(offset.saturating_add(size), 4);
                                                start
                                            });
                                            offset = round_up(offset, 8);
                                            let Ok(size_in_bytes) = u32::try_from(offset) else {
                                                return Err(EmitError::ProgramTooLarge { bytes: offset });
                                            };
                                            let sections = ProgramList::ALL.map(|list| Section {
                                                offset_in_bytes: u32::try_from(starts[list as usize])
                                                    .expect("a section starts before the end"),
                                                count: totals[list as usize] as u32,
                                            });
                                            Ok(SectionPlan {
                                                sections,
                                                size_in_bytes,
                                            })
                                        }

                                        pub const fn round_up(offset: u64, alignment: u64) -> u64 {
                                            offset.saturating_add(alignment - 1) / alignment * alignment
                                        }

                                        #[cfg(test)]
                                        const UNUSED_TEST_STRUCT: Section = Section { offset_in_bytes: 0, count: 0 };

                                        fn main() {
                                            (plan_sections(&[5, 1, 0]), plan_sections(&[4294967040, 0, 0]))
                                        }

                                        #[cfg(test)]
                                        mod tests {
                                            use super::*;
                                            #[test]
                                            fn ignored_test_module() {
                                                let msg = "ignored } brace";
                                                plan_sections(&[0, 0, 0]);
                                            }
                                        }
                                        """);
    }

    @Test
    public void reversesBunPlanSectionsToInferUnknownSectionCount() {
        String source = """
                        enum ProgramList { Bytes, Words, Strings }
                        impl ProgramList {
                            const COUNT: usize = 3;
                            const ALL: [ProgramList; 3] = [ProgramList::Bytes, ProgramList::Words, ProgramList::Strings];
                            const ELEMENT_SIZES: [usize; 3] = [1, 4, 16];
                            const fn element_size(self) -> usize { Self::ELEMENT_SIZES[self as usize] }
                        }
                        struct Header;
                        impl Header { const WORDS: usize = 66; }
                        struct Section { offset_in_bytes: u32, count: u32 }
                        enum EmitError { ProgramTooLarge { bytes: u64 }, }
                        const HEADER_SIZE_IN_BYTES: usize = Header::WORDS * 4;

                        struct SectionPlan {
                            sections: [Section; ProgramList::COUNT],
                            size_in_bytes: u32,
                        }

                        fn plan_sections(totals: &ListCounts) -> Result<SectionPlan, EmitError> {
                            let mut offset = HEADER_SIZE_IN_BYTES as u64;
                            let starts = ProgramList::ALL.map(|list| {
                                let start = offset;
                                let size = totals[list as usize].saturating_mul(list.element_size() as u64);
                                offset = round_up(offset.saturating_add(size), 4);
                                start
                            });
                            offset = round_up(offset, 8);
                            let Ok(size_in_bytes) = u32::try_from(offset) else {
                                return Err(EmitError::ProgramTooLarge { bytes: offset });
                            };
                            let sections = ProgramList::ALL.map(|list| Section {
                                offset_in_bytes: u32::try_from(starts[list as usize])
                                    .expect("a section starts before the end"),
                                count: totals[list as usize] as u32,
                            });
                            Ok(SectionPlan {
                                sections,
                                size_in_bytes,
                            })
                        }

                        fn round_up(offset: u64, alignment: u64) -> u64 {
                            offset.saturating_add(alignment - 1) / alignment * alignment
                        }

                        fn main() {
                            plan_sections(&[_, 1, 0])
                        }
                        """;
        var target = context.eval("scheme",
                        "'(variant Result Ok ((record SectionPlan ((sections array " +
                                        "(record Section ((offset_in_bytes . 264) (count . 5))) " +
                                        "(record Section ((offset_in_bytes . 272) (count . 1))) " +
                                        "(record Section ((offset_in_bytes . 276) (count . 0)))) " +
                                        "(size_in_bytes . 280)))))");
        assertEquals(5, query.execute(source, target).asInt());
    }
}
