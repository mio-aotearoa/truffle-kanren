use bun_sema::hir::ExprId;

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct PrintedOperand(pub ExprId);

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum SumOperator {
    Separate,
    Concatenated,
    Joined,
}

impl crate::lower::FunctionLowering<'_, '_, '_, '_, '_> {
    pub(super) fn plan_sums(
        &self,
        _expression: ExprId,
        _spine: &[(bun_sema::hir::BinOp, ExprId)],
        _innermost: ExprId,
    ) -> Option<Vec<SumOperator>> {
        None
    }
}
