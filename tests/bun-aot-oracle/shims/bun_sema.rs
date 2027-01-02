#![allow(non_upper_case_globals)]

//! Minimal `bun_sema` shim providing the HIR/atom/bind/fold types imported by
//! unmodified upstream `src/aot/ir/name_class.rs` and `src/aot/lower/operator.rs`.

pub mod atom {
    pub fn number_to_string(_n: f64) -> &'static [u8] {
        b""
    }

    pub mod known {
        pub const main: u32 = 1;
    }
}

pub mod bind {
    use super::hir::{ExprId, StmtId};

    #[derive(Copy, Clone, PartialEq, Eq, Debug)]
    pub enum Parent {
        None,
        Expr(ExprId),
        Stmt(StmtId),
        FnBody(u32),
        VarInit(u32),
        Prop(u32),
    }

    #[derive(Default)]
    pub struct Bound;

    impl Bound {
        pub fn parent_of_expr(&self, _expr: ExprId) -> Parent {
            Parent::None
        }
        pub fn parent_of_stmt(&self, _stmt: StmtId) -> Parent {
            Parent::None
        }
    }
}

pub mod fold {
    #[derive(Copy, Clone, PartialEq, Eq, Debug)]
    pub enum FoldedValue {
        Unknown,
    }
}

pub mod module_format {
    use super::bind::Bound;
    use super::hir::{ExprId, Hir};

    pub fn main_module_operand(_hir: &Hir, _bound: &Bound, _expr: ExprId) -> Option<ExprId> {
        None
    }
}

pub mod hir {
    use core::ops::{Index, Range};

    #[derive(Copy, Clone, PartialEq, Eq, Hash, Debug, Default)]
    pub struct ExprId(pub u32);

    impl From<u32> for ExprId {
        fn from(v: u32) -> Self {
            Self(v)
        }
    }

    #[derive(Copy, Clone, PartialEq, Eq, Hash, Debug, Default)]
    pub struct StmtId(pub u32);

    #[derive(Copy, Clone, Debug, Default)]
    pub struct IdList<T> {
        pub start: usize,
        pub end: usize,
        _m: core::marker::PhantomData<T>,
    }

    impl<T> IdList<T> {
        pub fn range(self) -> Range<usize> {
            self.start..self.end
        }
    }

    #[derive(Copy, Clone, PartialEq, Eq, Debug)]
    pub enum UnOp {
        Plus,
        Minus,
        BitNot,
        Not,
        Typeof,
        Void,
        Delete,
        PreInc,
        PreDec,
        PostInc,
        PostDec,
    }

    #[derive(Copy, Clone, PartialEq, Eq, Debug)]
    pub enum BinOp {
        Comma,
        Nullish,
        Or,
        And,
        BitOr,
        BitXor,
        BitAnd,
        EqEq,
        NotEq,
        EqEqEq,
        NotEqEq,
        Lt,
        Le,
        Gt,
        Ge,
        In,
        Instanceof,
        Shl,
        Shr,
        UShr,
        Add,
        Sub,
        Mul,
        Div,
        Rem,
        Pow,
    }

    #[derive(Copy, Clone, Debug)]
    pub struct CallSite {
        pub callee: ExprId,
        pub args: IdList<ExprId>,
    }

    #[derive(Copy, Clone, Debug)]
    pub struct VarDecl {
        pub pat: ExprId,
        pub pos: u32,
    }

    #[derive(Copy, Clone, Debug)]
    pub enum ExprKind {
        Param(u32),
        Int(u32),
        Unary { op: UnOp, operand: ExprId },
        Binary { op: BinOp, left: ExprId, right: ExprId },
        PrivateIdentifier(u32),
        Dot { obj: ExprId },
        Index { obj: ExprId },
        Call(usize),
        New(usize),
        Array(IdList<ExprId>),
        Template { exprs: IdList<ExprId> },
        Cond { test: ExprId },
        Assign { target: ExprId, value: ExprId },
    }

    #[derive(Copy, Clone, Debug)]
    pub struct ExprNode {
        pub kind: ExprKind,
        pub pos: u32,
    }

    #[derive(Copy, Clone, Debug)]
    pub enum StmtKind {
        Return(Option<ExprId>),
        Throw(ExprId),
        If { test: ExprId },
        While { test: ExprId },
        Switch { disc: ExprId },
        Expr(ExprId),
        Other,
    }

    #[derive(Copy, Clone, Debug)]
    pub struct StmtNode {
        pub kind: StmtKind,
        pub start: u32,
    }

    #[derive(Default)]
    pub struct Hir {
        pub exprs: Vec<ExprNode>,
        pub stmts: Vec<StmtNode>,
        pub calls: Vec<CallSite>,
        pub decls: Vec<VarDecl>,
        pub ids: Vec<u32>,
        pub text: Vec<u8>,
    }

    impl Hir {
        pub fn push_expr(&mut self, kind: ExprKind) -> ExprId {
            let id = ExprId(self.exprs.len() as u32);
            self.exprs.push(ExprNode { kind, pos: 0 });
            id
        }

        pub fn type_assertion_operand(&self, _expr: ExprId) -> Option<ExprId> {
            None
        }
    }

    impl Index<ExprId> for Hir {
        type Output = ExprNode;
        fn index(&self, id: ExprId) -> &ExprNode {
            &self.exprs[id.0 as usize]
        }
    }

    impl Index<StmtId> for Hir {
        type Output = StmtNode;
        fn index(&self, id: StmtId) -> &StmtNode {
            &self.stmts[id.0 as usize]
        }
    }

    impl Index<usize> for Hir {
        type Output = CallSite;
        fn index(&self, id: usize) -> &CallSite {
            &self.calls[id]
        }
    }

    impl Index<u32> for Hir {
        type Output = VarDecl;
        fn index(&self, id: u32) -> &VarDecl {
            &self.decls[id as usize]
        }
    }

    pub fn is_parenthesized(_hir: &Hir, _expr: ExprId) -> bool {
        false
    }
}
