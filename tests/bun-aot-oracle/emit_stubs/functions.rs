use std::sync::Arc;
use super::layout::{Source, Task};
use crate::ir::generated::{Function, ProgramList};
use crate::ir::{InParallel, ListCounts, SectionWriter};

pub(super) fn create_function_tasks_in_parallel<'p>(
    functions: Vec<Function>,
    _in_parallel: InParallel<'_>,
) -> Vec<Task<'p, 'static>> {
    if functions.is_empty() {
        return Vec::new();
    }
    vec![Task {
        source: Source::Functions(functions),
        counts: [0; ProgramList::COUNT],
        first_indices: [0; ProgramList::COUNT],
        outputs: Vec::new(),
    }]
}

pub(super) fn create_tasks_for_shared_functions<'p>(
    functions: Vec<Arc<Function>>,
) -> Vec<Task<'p, 'static>> {
    if functions.is_empty() {
        return Vec::new();
    }
    vec![Task {
        source: Source::SharedFunctions(functions),
        counts: [0; ProgramList::COUNT],
        first_indices: [0; ProgramList::COUNT],
        outputs: Vec::new(),
    }]
}

pub(super) fn measure<'a>(
    functions: impl Iterator<Item = &'a Function>,
    counts: &mut ListCounts,
) {
    counts[ProgramList::Functions as usize] += functions.count() as u64;
}

pub(super) fn write<'a>(
    functions: impl Iterator<Item = &'a Function>,
    sections: &mut SectionWriter<'_>,
) {
    for f in functions {
        sections.push_records(ProgramList::Functions, &f.words, 1);
    }
}
