use std::sync::Arc;
use crate::ir::generated::Function;
use crate::ir::InParallel;
use crate::link::BodyRemap;

pub struct ExternalFunctionBodies;

pub struct ExternalBodies;

impl ExternalBodies {
    pub fn take_from(
        _functions: &mut Vec<Vec<Arc<Function>>>,
        _remap: BodyRemap,
        _in_parallel: InParallel<'_>,
    ) -> ExternalBodies {
        ExternalBodies
    }

    pub fn size_in_bytes(&self) -> usize {
        0
    }
}
