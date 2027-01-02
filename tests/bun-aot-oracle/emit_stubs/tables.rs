use super::layout::{Source, Task};
use crate::ir::generated::ProgramList;
use crate::ir::{ListCounts, Program, SectionWriter, StringTable};

pub(super) trait RecordTable: Send + Sync {
    fn measure(&self, counts: &mut ListCounts);
    fn write(&self, sections: &mut SectionWriter<'_>);
}

struct ExtraCountsTable(ListCounts);

impl RecordTable for ExtraCountsTable {
    fn measure(&self, counts: &mut ListCounts) {
        for i in 0..ProgramList::COUNT {
            counts[i] += self.0[i];
        }
    }

    fn write(&self, _sections: &mut SectionWriter<'_>) {}
}

pub(super) fn create_table_tasks<'p>(program: &'p Program) -> Vec<Task<'p, 'static>> {
    let mut tasks = vec![Task {
        source: Source::Strings(&program.strings),
        counts: [0; ProgramList::COUNT],
        first_indices: [0; ProgramList::COUNT],
        outputs: Vec::new(),
    }];
    if program.strings.extra_counts.iter().any(|&c| c > 0) {
        tasks.push(Task {
            source: Source::Table(Box::new(ExtraCountsTable(program.strings.extra_counts))),
            counts: [0; ProgramList::COUNT],
            first_indices: [0; ProgramList::COUNT],
            outputs: Vec::new(),
        });
    }
    tasks
}

pub(super) fn write_strings<'p>(strings: &'p StringTable, sections: &mut SectionWriter<'p>) {
    for entry in &strings.entries {
        let span = sections.push_bytes(entry);
        // Each ProgramList::Strings entry is 4 bytes (1 u32 word) in the 31-section schema.
        sections.push_records(ProgramList::Strings, &[span.first], 1);
    }
}
