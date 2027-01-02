use crate::ir::ValueId;
use crate::lower::FunctionLowering;
use bun_sema::hir::ExprId;

pub(super) fn lower_delete(
    lowering: &mut FunctionLowering<'_, '_, '_, '_, '_>,
    _operand: ExprId,
) -> ValueId {
    lowering.builder.undefined()
}
