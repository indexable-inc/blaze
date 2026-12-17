//! F2 Refinement Contracts (`requires` / `ensures`) -> `blaze-formal` Octagon DBM verifier
//! (`blaze-typeck::rules::contracts`).
//!
//! Discharges relational integer preconditions (`requires`), postconditions (`ensures`),
//! call-site precondition checks, and wire/slice offset bounds (`0 <= off && off + width <= len`)
//! using [`blaze_formal::octagon::Octagon`] tight integer closure and strengthening.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators
//! (`BrandedAlloc` / `DropWith`), no formatting or unchecked casts, strictly bounded (Rule 18).

#![blaze::sans_io]

use blaze_air::const_eval_seam::{RequiresConstEvaluator, RequiresConstVal};
use blaze_formal::octagon::{
    BoundsCheckElidedProof, BoundsProofError, OctAssign, OctConstraint, Octagon, VarId,
};
use blaze_formal::{FormalError, ProofDigest};
use blaze_own::{Alloc, AllocFailure, BrandedAlloc, DropWith, LinearGuard, Refused, cap::Vec};

use crate::body::{BinOp, BodyView, Expr, Pat, Stmt, UnOp};
use crate::ids::{ExprId, ItemKey, PatId, StmtId};
use super::const_requires::{ConstRequiresCheckOutcome, ConstRequiresProof};

pub use super::const_requires::MAX_CONTRACT_VARS;
/// Maximum expression nesting depth during octagonal extraction (Rule 18).
const MAX_CONTRACT_DEPTH: usize = 32;
/// Maximum statements walked in one contract verification pass (Rule 18).
const MAX_BODY_STMTS: usize = 512;

/// One wire/slice offset bounds obligation (`0 <= offset_var && offset_var + width <= cap_var`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WireOffsetCheck {
    pub expr: ExprId,
    pub offset_var: VarId,
    pub width: i64,
    pub cap_var: VarId,
}

/// Typed compile-time contract failure emitted when `blaze-formal`'s Octagon DBM proves a
/// contract violation, contradiction, or out-of-bounds wire offset.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ContractViolation {
    UnsupportedClause { expr: ExprId },
    DepthLimitExceeded { expr: ExprId },
    UnsupportedBodyStmt { stmt: StmtId },
    UnsupportedTail { expr: ExprId },
    BodyStmtLimitExceeded { count: usize, max: usize },
    MalformedBody,
    /// An invalid body column, retaining its item-relative index or list range.
    BodyRead(crate::CheckError),
    /// `requires(...)` clauses are mutually contradictory (`Octagon::is_bottom()`).
    UnsatisfiableRequires { expr: ExprId },
    /// A concrete call failed its precondition during constant evaluation.
    ConstRequiresViolated(blaze_air::const_eval_seam::RequiresFailureWitness),
    /// A `requires(...)` precondition at a call site is provably violated or not entailed.
    PreconditionViolated { expr: ExprId, constraint: OctConstraint, provably_false: bool },
    /// An `ensures(...)` postcondition is provably violated (`!post` entailed by exit state).
    PostconditionViolated { expr: ExprId, constraint: OctConstraint },
    /// An `ensures(...)` postcondition could not be proved from `requires` + body transfers.
    PostconditionUnproven { expr: ExprId, constraint: OctConstraint },
    /// A wire/slice offset access `off + width <= cap` could not be proved in bounds.
    WireOffsetOutOfBounds {
        expr: ExprId,
        offset_var: VarId,
        width: i64,
        cap_var: VarId,
        error: BoundsProofError,
    },
    /// Too many integer locals/parameters for the bounded Octagon domain (`> MAX_CONTRACT_VARS`).
    TooManyVars { count: usize, max: usize },
    /// Underlying Octagon solver error (allocation or dimension bound).
    Solver(FormalError),
}

impl From<FormalError> for ContractViolation {
    #[inline]
    fn from(err: FormalError) -> Self {
        Self::Solver(err)
    }
}

/// Rule-74 proof witness minted exclusively by [`verify_body_contracts`] and
/// [`verify_contract_clauses`] after `blaze-formal`'s Octagon DBM discharges all obligations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ContractProof {
    var_count: u16,
    requires_count: u16,
    ensures_count: u16,
    elided_bounds_checks: u16,
    octagon_digest: ProofDigest,
}

impl ContractProof {
    #[inline]
    pub const fn var_count(self) -> u16 {
        self.var_count
    }

    #[inline]
    pub const fn requires_count(self) -> u16 {
        self.requires_count
    }

    #[inline]
    pub const fn ensures_count(self) -> u16 {
        self.ensures_count
    }

    #[inline]
    pub const fn elided_bounds_checks(self) -> u16 {
        self.elided_bounds_checks
    }

    #[inline]
    pub const fn octagon_digest(self) -> ProofDigest {
        self.octagon_digest
    }
}

/// Linear arithmetic term extracted from a Blaze expression (`c`, `v`, `v + c`, `-v + c`, `v + w`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum LinTerm {
    Const(i64),
    VarOffset { var: VarId, offset: i64 },
    NegVarOffset { var: VarId, offset: i64 },
    Sum { lhs: VarId, rhs: VarId },
    Diff { lhs: VarId, rhs: VarId },
}

/// Maps `PatId` bindings in a `BodyView` to dense Octagon `VarId(0..n)` slots.
struct VarMap {
    pats: [PatId; MAX_CONTRACT_VARS],
    len: u16,
}

impl VarMap {
    const fn new() -> Self {
        Self { pats: [PatId(0); MAX_CONTRACT_VARS], len: 0 }
    }

    fn lookup(&self, pat: PatId) -> Option<VarId> {
        (0..self.len).zip(self.pats.iter())
            .find_map(|(index, &candidate)| (candidate == pat).then_some(VarId(index)))
    }

    fn intern(&mut self, pat: PatId) -> Result<VarId, ContractViolation> {
        if let Some(id) = self.lookup(pat) {
            return Ok(id);
        }
        let overflow = ContractViolation::TooManyVars {
            count: usize::from(self.len) + 1,
            max: MAX_CONTRACT_VARS,
        };
        let id = self.len;
        let next = id.checked_add(1).ok_or(overflow)?;
        *self.pats.get_mut(usize::from(id)).ok_or(overflow)? = pat;
        self.len = next;
        Ok(VarId(id))
    }
}

const MAX_WORKLIST_ITEMS: usize = 128;

fn collect_pat_bindings(
    body: &BodyView<'_>,
    pat: PatId,
    vars: &mut VarMap,
    start_depth: usize,
) -> Result<(), ContractViolation> {
    let mut stack: [(PatId, usize); MAX_WORKLIST_ITEMS] = [(pat, start_depth); MAX_WORKLIST_ITEMS];
    let mut top: usize = 1;
    let mut budget = MAX_WORKLIST_ITEMS;
    while top > 0 {
        budget = budget.checked_sub(1).ok_or(ContractViolation::MalformedBody)?;
        top -= 1;
        let &(cur, depth) = stack.get(top).ok_or(ContractViolation::MalformedBody)?;
        if depth >= MAX_CONTRACT_DEPTH {
            return Err(ContractViolation::MalformedBody);
        }
        let mut push = |child: PatId| -> Result<(), ContractViolation> {
            *stack.get_mut(top).ok_or(ContractViolation::MalformedBody)? = (child, depth + 1);
            top += 1;
            Ok(())
        };
        match body.pat(cur).map_err(ContractViolation::BodyRead)? {
            Pat::Bind { sub, .. } => {
                if vars.lookup(cur).is_some() {
                    return Err(ContractViolation::MalformedBody);
                }
                vars.intern(cur)?;
                if let Some(inner) = sub {
                    push(inner)?;
                }
            }
            Pat::Ref { inner, .. } => push(inner)?,
            Pat::Tuple { elems, .. } => {
                let list = body.pat_list(elems).map_err(ContractViolation::BodyRead)?;
                for &child in list.iter().rev() {
                    push(child)?;
                }
            }
            Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) => {}
            // Skipping nested bindings would shift the dense indices used by wire checks.
            Pat::Missing | Pat::TupleStruct { .. }
            | Pat::Struct { .. } | Pat::Record { .. } | Pat::Or { .. } | Pat::Slice { .. }
            | Pat::Range { .. } | Pat::Regex { .. } => return Err(ContractViolation::MalformedBody),
        }
    }
    Ok(())
}

/// Only these nodes can participate in a transfer or a clause. Each consumer
/// must also visit every operand before it can accept the expression.
enum PureExpr {
    Paren(ExprId),
    Integer,
    Local(PatId),
    Neg(ExprId),
    Binary(BinOp, ExprId, ExprId),
}

fn pure_expr(node: Expr) -> Option<PureExpr> {
    match node {
        Expr::Paren(inner) => Some(PureExpr::Paren(inner)),
        Expr::Lit(crate::body::Lit::Int(_)) => Some(PureExpr::Integer),
        Expr::Local(pat) => Some(PureExpr::Local(pat)),
        Expr::Unary { op: UnOp::Neg, operand } => Some(PureExpr::Neg(operand)),
        Expr::Binary { op, lhs, rhs } => Some(PureExpr::Binary(op, lhs, rhs)),
        Expr::Missing | Expr::Lit(_) | Expr::Path(_) | Expr::Block { .. } | Expr::If { .. }
        | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
        | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. }
        | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. }
        | Expr::Unary { op: UnOp::Not | UnOp::Deref, .. }
        | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. }
        | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. }
        | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. }
        | Expr::Await(_) | Expr::Do(_) | Expr::Defer(_) | Expr::AsyncBlock { .. } | Expr::Underscore
        | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. }
        | Expr::Asm { .. } => None,
    }
}

#[derive(Clone, Copy)]
enum LinOp {
    Eval(ExprId, usize),
    Neg,
    Add,
    Sub,
}

fn extract_lin_term(
    body: &BodyView<'_>,
    expr: ExprId,
    vars: &VarMap,
    int_lit: &impl Fn(ExprId) -> Option<i64>,
    start_depth: usize,
    uninitialized: Option<VarId>,
) -> Option<LinTerm> {
    let mut ops: [LinOp; MAX_WORKLIST_ITEMS] = [LinOp::Neg; MAX_WORKLIST_ITEMS];
    let mut op_len: usize = 1;
    *ops.first_mut()? = LinOp::Eval(expr, start_depth);
    let mut vals: [LinTerm; MAX_WORKLIST_ITEMS] = [LinTerm::Const(0); MAX_WORKLIST_ITEMS];
    let mut val_len: usize = 0;

    let mut budget = MAX_WORKLIST_ITEMS;
    while op_len > 0 {
        budget = budget.checked_sub(1)?;
        op_len -= 1;
        let &op = ops.get(op_len)?;
        match op {
            LinOp::Eval(cur, depth) => {
                if depth >= MAX_CONTRACT_DEPTH {
                    return None;
                }
                let node = body.expr(cur).ok()?;
                match pure_expr(node)? {
                    PureExpr::Paren(inner) => {
                        *ops.get_mut(op_len)? = LinOp::Eval(inner, depth + 1);
                        op_len += 1;
                    }
                    PureExpr::Integer => {
                        let c = int_lit(cur)?;
                        *vals.get_mut(val_len)? = LinTerm::Const(c);
                        val_len += 1;
                    }
                    PureExpr::Local(pat) => {
                        let var = vars.lookup(pat)?;
                        if Some(var) == uninitialized {
                            return None;
                        }
                        *vals.get_mut(val_len)? = LinTerm::VarOffset { var, offset: 0 };
                        val_len += 1;
                    }
                    PureExpr::Neg(operand) => {
                        *ops.get_mut(op_len)? = LinOp::Neg;
                        op_len += 1;
                        *ops.get_mut(op_len)? = LinOp::Eval(operand, depth + 1);
                        op_len += 1;
                    }
                    PureExpr::Binary(op, lhs, rhs) => {
                        *ops.get_mut(op_len)? = match op {
                            BinOp::Add => LinOp::Add,
                            BinOp::Sub => LinOp::Sub,
                            BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::BitAnd | BinOp::BitOr
                            | BinOp::BitXor | BinOp::Shl | BinOp::Shr | BinOp::Eq | BinOp::Ne
                            | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And
                            | BinOp::Or => return None,
                        };
                        op_len += 1;
                        *ops.get_mut(op_len)? = LinOp::Eval(rhs, depth + 1);
                        op_len += 1;
                        *ops.get_mut(op_len)? = LinOp::Eval(lhs, depth + 1);
                        op_len += 1;
                    }
                }
            }
            LinOp::Neg => {
                val_len = val_len.checked_sub(1)?;
                let operand = *vals.get(val_len)?;
                let res = match operand {
                    LinTerm::Const(c) => c.checked_neg().map(LinTerm::Const),
                    LinTerm::VarOffset { var, offset } => {
                        offset.checked_neg().map(|neg| LinTerm::NegVarOffset { var, offset: neg })
                    }
                    LinTerm::NegVarOffset { var, offset } => {
                        offset.checked_neg().map(|neg| LinTerm::VarOffset { var, offset: neg })
                    }
                    LinTerm::Diff { lhs, rhs } => Some(LinTerm::Diff { lhs: rhs, rhs: lhs }),
                    LinTerm::Sum { .. } => None,
                }?;
                *vals.get_mut(val_len)? = res;
                val_len += 1;
            }
            LinOp::Add => {
                val_len = val_len.checked_sub(1)?;
                let r = *vals.get(val_len)?;
                val_len = val_len.checked_sub(1)?;
                let l = *vals.get(val_len)?;
                let res = match (l, r) {
                    (LinTerm::Const(a), LinTerm::Const(b)) => a.checked_add(b).map(LinTerm::Const),
                    (LinTerm::VarOffset { var, offset }, LinTerm::Const(c))
                    | (LinTerm::Const(c), LinTerm::VarOffset { var, offset }) => {
                        offset.checked_add(c).map(|o| LinTerm::VarOffset { var, offset: o })
                    }
                    (LinTerm::NegVarOffset { var, offset }, LinTerm::Const(c))
                    | (LinTerm::Const(c), LinTerm::NegVarOffset { var, offset }) => {
                        offset.checked_add(c).map(|o| LinTerm::NegVarOffset { var, offset: o })
                    }
                    (
                        LinTerm::VarOffset { var: a, offset: 0 },
                        LinTerm::VarOffset { var: b, offset: 0 },
                    ) => Some(LinTerm::Sum { lhs: a, rhs: b }),
                    (LinTerm::Sum { .. } | LinTerm::Diff { .. }, _)
                    | (_, LinTerm::Sum { .. } | LinTerm::Diff { .. })
                    | (LinTerm::VarOffset { .. } | LinTerm::NegVarOffset { .. },
                       LinTerm::VarOffset { .. } | LinTerm::NegVarOffset { .. }) => None,
                }?;
                *vals.get_mut(val_len)? = res;
                val_len += 1;
            }
            LinOp::Sub => {
                val_len = val_len.checked_sub(1)?;
                let r = *vals.get(val_len)?;
                val_len = val_len.checked_sub(1)?;
                let l = *vals.get(val_len)?;
                let res = match (l, r) {
                    (LinTerm::Const(a), LinTerm::Const(b)) => a.checked_sub(b).map(LinTerm::Const),
                    (LinTerm::VarOffset { var, offset }, LinTerm::Const(c)) => {
                        offset.checked_sub(c).map(|o| LinTerm::VarOffset { var, offset: o })
                    }
                    (LinTerm::Const(c), LinTerm::VarOffset { var, offset }) => {
                        c.checked_sub(offset).map(|o| LinTerm::NegVarOffset { var, offset: o })
                    }
                    (
                        LinTerm::VarOffset { var: a, offset: 0 },
                        LinTerm::VarOffset { var: b, offset: 0 },
                    ) => Some(LinTerm::Diff { lhs: a, rhs: b }),
                    (LinTerm::Sum { .. } | LinTerm::Diff { .. } | LinTerm::NegVarOffset { .. }, _)
                    | (_, LinTerm::Sum { .. } | LinTerm::Diff { .. } | LinTerm::NegVarOffset { .. })
                    | (LinTerm::VarOffset { .. }, LinTerm::VarOffset { .. }) => None,
                }?;
                *vals.get_mut(val_len)? = res;
                val_len += 1;
            }
        }
    }
    if val_len == 1 { vals.first().copied() } else { None }
}

/// Encodes `lhs <= rhs` (with optional strictness `-1` for `<`) as an [`OctConstraint`].
fn encode_le(lhs: LinTerm, rhs: LinTerm, strict: bool) -> Option<OctConstraint> {
    let shift: i64 = if strict { 1 } else { 0 };
    match (lhs, rhs) {
        // `v + o <= c` <=> `v <= c - o - shift`
        (LinTerm::VarOffset { var, offset }, LinTerm::Const(c)) => {
            let bound = c.checked_sub(offset)?.checked_sub(shift)?;
            Some(OctConstraint::Upper { var, bound })
        }
        // `c <= v + o` <=> `v >= c - o + shift`
        (LinTerm::Const(c), LinTerm::VarOffset { var, offset }) => {
            let bound = c.checked_sub(offset)?.checked_add(shift)?;
            Some(OctConstraint::Lower { var, bound })
        }
        // `v + o1 <= w + o2` <=> `v - w <= o2 - o1 - shift`
        (
            LinTerm::VarOffset { var: a, offset: oa },
            LinTerm::VarOffset { var: b, offset: ob },
        ) => {
            let bound = ob.checked_sub(oa)?.checked_sub(shift)?;
            Some(OctConstraint::Diff { lhs: a, rhs: b, bound })
        }
        // `v + w <= c` <=> `SumUpper { lhs: v, rhs: w, bound: c - shift }`
        (LinTerm::Sum { lhs: a, rhs: b }, LinTerm::Const(c)) => {
            let bound = c.checked_sub(shift)?;
            Some(OctConstraint::SumUpper { lhs: a, rhs: b, bound })
        }
        // `c <= v + w` <=> `-v - w <= -c - shift`
        (LinTerm::Const(c), LinTerm::Sum { lhs: a, rhs: b }) => {
            let bound = c.checked_neg()?.checked_sub(shift)?;
            Some(OctConstraint::SumLower { lhs: a, rhs: b, bound })
        }
        // `v - w <= c` <=> `Diff { lhs: v, rhs: w, bound: c - shift }`
        (LinTerm::Diff { lhs: a, rhs: b }, LinTerm::Const(c)) => {
            let bound = c.checked_sub(shift)?;
            Some(OctConstraint::Diff { lhs: a, rhs: b, bound })
        }
        // `c <= v - w` <=> `w - v <= -c - shift`
        (LinTerm::Const(c), LinTerm::Diff { lhs: a, rhs: b }) => {
            let bound = c.checked_neg()?.checked_sub(shift)?;
            Some(OctConstraint::Diff { lhs: b, rhs: a, bound })
        }
        // `-v + o <= c` <=> `v >= o - c + shift`
        (LinTerm::NegVarOffset { var, offset }, LinTerm::Const(c)) => {
            let bound = offset.checked_sub(c)?.checked_add(shift)?;
            Some(OctConstraint::Lower { var, bound })
        }
        // `c <= -v + o` <=> `v <= o - c - shift`
        (LinTerm::Const(c), LinTerm::NegVarOffset { var, offset }) => {
            let bound = offset.checked_sub(c)?.checked_sub(shift)?;
            Some(OctConstraint::Upper { var, bound })
        }
        (LinTerm::Const(_), LinTerm::Const(_))
        | (LinTerm::VarOffset { .. }, LinTerm::Sum { .. } | LinTerm::Diff { .. } | LinTerm::NegVarOffset { .. })
        | (LinTerm::Sum { .. } | LinTerm::Diff { .. } | LinTerm::NegVarOffset { .. },
           LinTerm::VarOffset { .. } | LinTerm::Sum { .. } | LinTerm::Diff { .. } | LinTerm::NegVarOffset { .. }) => None,
    }
}

/// Encodes `lhs == rhs` as an [`OctConstraint`].
fn encode_eq(lhs: LinTerm, rhs: LinTerm) -> Option<OctConstraint> {
    match (lhs, rhs) {
        (LinTerm::VarOffset { var, offset }, LinTerm::Const(c))
        | (LinTerm::Const(c), LinTerm::VarOffset { var, offset }) => {
            let value = c.checked_sub(offset)?;
            Some(OctConstraint::EqConst { var, value })
        }
        (
            LinTerm::VarOffset { var: a, offset: oa },
            LinTerm::VarOffset { var: b, offset: ob },
        ) => {
            let offset = ob.checked_sub(oa)?;
            Some(OctConstraint::EqOffset { lhs: a, rhs: b, offset })
        }
        (LinTerm::Const(_), LinTerm::Const(_))
        | (LinTerm::Sum { .. } | LinTerm::Diff { .. } | LinTerm::NegVarOffset { .. }, _)
        | (_, LinTerm::Sum { .. } | LinTerm::Diff { .. } | LinTerm::NegVarOffset { .. }) => None,
    }
}

fn constraint_growth<T>(failure: Refused<T>) -> FormalError {
    match failure.why {
        AllocFailure::CapacityOverflow { .. } => FormalError::SizeOverflow,
        AllocFailure::Refused { .. } => FormalError::AllocFailure,
    }
}

/// Extracts atomic [`OctConstraint`]s from a boolean contract expression (`&&`, `<`, `<=`, `>`,
/// `>=`, `==`).
fn extract_constraints(
    body: &BodyView<'_>,
    expr: ExprId,
    vars: &VarMap,
    int_lit: &impl Fn(ExprId) -> Option<i64>,
    out: &mut Vec<(ExprId, OctConstraint)>,
    start_depth: usize,
) -> Result<(), ContractViolation> using alloc: Alloc<'_> {
    let mut stack = [(expr, start_depth); MAX_WORKLIST_ITEMS];
    let mut top: usize = 1;
    let mut budget = MAX_WORKLIST_ITEMS;
    while top > 0 {
        top -= 1;
        let &(cur, depth) = stack.get(top).ok_or(ContractViolation::MalformedBody)?;
        let limit = ContractViolation::DepthLimitExceeded { expr: cur };
        budget = budget.checked_sub(1).ok_or(limit)?;
        if depth >= MAX_CONTRACT_DEPTH {
            return Err(limit);
        }
        let mut push = |child: ExprId| -> Result<(), ContractViolation> {
            *stack.get_mut(top).ok_or(limit)? = (child, depth + 1);
            top += 1;
            Ok(())
        };
        let unsupported = ContractViolation::UnsupportedClause { expr: cur };
        let node = body.expr(cur).map_err(ContractViolation::BodyRead)?;
        match pure_expr(node).ok_or(unsupported)? {
            PureExpr::Paren(inner) => push(inner)?,
            PureExpr::Binary(BinOp::And, lhs, rhs) => {
                push(rhs)?;
                push(lhs)?;
            }
            PureExpr::Binary(op, lhs, rhs) => {
                let l = extract_lin_term(body, lhs, vars, int_lit, depth + 1, None).ok_or(unsupported)?;
                let r = extract_lin_term(body, rhs, vars, int_lit, depth + 1, None).ok_or(unsupported)?;
                let constraint = match op {
                    BinOp::Lt => encode_le(l, r, true),
                    BinOp::Le => encode_le(l, r, false),
                    BinOp::Gt => encode_le(r, l, true),
                    BinOp::Ge => encode_le(r, l, false),
                    BinOp::Eq => encode_eq(l, r),
                    BinOp::Ne | BinOp::Or | BinOp::And | BinOp::Add | BinOp::Sub | BinOp::Mul
                    | BinOp::Div | BinOp::Rem | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor
                    | BinOp::Shl | BinOp::Shr => None,
                };
                if out.len() >= usize::from(u16::MAX) {
                    return Err(FormalError::SizeOverflow.into());
                }
                out.try_push((cur, constraint.ok_or(unsupported)?)).map_err(constraint_growth)?;
            }
            PureExpr::Integer | PureExpr::Local(_) | PureExpr::Neg(_) => return Err(unsupported),
        }
    }
    Ok(())
}

/// Only fully checked, pure terms may lose precision in an assignment.
fn lin_term_to_assign(dst: VarId, term: LinTerm) -> OctAssign {
    match term {
        LinTerm::Const(value) => OctAssign::Const { dst, value },
        LinTerm::VarOffset { var, offset } => OctAssign::AddConst { dst, src: var, delta: offset },
        LinTerm::NegVarOffset { var, offset } => OctAssign::NegAddConst { dst, src: var, delta: offset },
        LinTerm::Sum { .. } | LinTerm::Diff { .. } => OctAssign::Unknown { dst },
    }
}

/// The DBM doubles unary bounds. Widening an overflowing goal to infinity
/// (or clamping it to i64::MIN) would prove a weaker statement. Compare the
/// recovered interval directly against the original goal instead.
fn entails_contract(oct: &Octagon<'_>, goal: OctConstraint) -> Result<bool, FormalError> {
    match goal {
        OctConstraint::Upper { var, bound } => {
            let (_, hi) = oct.interval(var)?;
            Ok(oct.is_bottom() || hi.is_some_and(|v| v <= bound))
        }
        OctConstraint::Lower { var, bound } => {
            let (lo, _) = oct.interval(var)?;
            Ok(oct.is_bottom() || lo.is_some_and(|v| v >= bound))
        }
        OctConstraint::EqConst { var, value } => {
            let (lo, hi) = oct.interval(var)?;
            Ok(oct.is_bottom() || (lo == Some(value) && hi == Some(value)))
        }
        OctConstraint::Diff { .. } | OctConstraint::SumUpper { .. }
        | OctConstraint::SumLower { .. } | OctConstraint::EqOffset { .. } => oct.entails(goal),
    }
}

/// Checks whether `oct` proves `constraint` holds, or proves its negation (violation).
fn check_entailed_or_violated<'id, A: core::alloc::Allocator>(
    oct: &Octagon<'id>,
    constraint: OctConstraint,
    expr: ExprId,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ContractViolation> {
    if entails_contract(oct, constraint)? {
        return Ok(());
    }
    // Distinguish provably violated (`oct ∩ constraint == ⊥`) from merely unproven.
    let mut probe = LinearGuard::new(oct.clone_in(alloc)?, |o: Octagon<'id>| o.drop_with(alloc));
    probe.add_constraint(constraint)?;
    probe.close();
    if probe.is_bottom() {
        return Err(ContractViolation::PostconditionViolated { expr, constraint });
    }
    Err(ContractViolation::PostconditionUnproven { expr, constraint })
}

/// Verifies a standalone specification of `requires` clauses, optional body assignments, wire
/// offset checks, and `ensures` clauses directly through `blaze-formal`'s [`Octagon`] DBM.
pub fn verify_contract_clauses<'a>(
    var_count: u16,
    requires: &[(ExprId, OctConstraint)],
    assignments: &[OctAssign],
    wire_checks: &[WireOffsetCheck],
    ensures: &[(ExprId, OctConstraint)],
    alloc: Alloc<'a>,
) -> Result<ContractProof, ContractViolation> {
    if usize::from(var_count) > MAX_CONTRACT_VARS {
        return Err(ContractViolation::TooManyVars {
            count: usize::from(var_count),
            max: MAX_CONTRACT_VARS,
        });
    }

    let count = |len: usize| u16::try_from(len).map_err(|_: core::num::TryFromIntError| FormalError::SizeOverflow);
    let requires_count = count(requires.len())?;
    let ensures_count = count(ensures.len())?;
    let elided_bounds_checks = count(wire_checks.len())?;
    BrandedAlloc::scope(alloc, |ba| {
        let mut oct = LinearGuard::new(Octagon::top(var_count, ba)?, |o: Octagon<'_>| o.drop_with(ba));

        // 1. Assert all `requires(...)` preconditions and verify satisfiability.
        for &(expr, c) in requires {
            oct.add_constraint(c)?;
            oct.close();
            if oct.is_bottom() {
                return Err(ContractViolation::UnsatisfiableRequires { expr });
            }
        }

        // 2. Apply abstract transfer functions for body statements / return binding.
        for &assign in assignments {
            oct.assign(assign)?;
        }

        // 3. Discharge all wire/slice offset bounds checks (`0 <= off && off + width <= cap`).
        for wc in wire_checks {
            if let Err(error) = oct.prove_bounds_check(wc.offset_var, wc.width, wc.cap_var) {
                return Err(ContractViolation::WireOffsetOutOfBounds {
                    expr: wc.expr,
                    offset_var: wc.offset_var,
                    width: wc.width,
                    cap_var: wc.cap_var,
                    error,
                });
            }
        }

        // 4. Verify every `ensures(...)` postcondition is entailed by the closed exit DBM.
        for &(expr, c) in ensures {
            check_entailed_or_violated(&oct, c, expr, ba)?;
        }

        Ok(ContractProof {
            var_count,
            requires_count,
            ensures_count,
            elided_bounds_checks,
            octagon_digest: oct.state_digest(),
        })
    })
}

/// One resolved predicate and its complete lowering in the caller's variable space.
/// An empty lowering means this predicate has no Octagon representation.
pub struct CallRequires<'a> {
    pub callee: ItemKey,
    pub call_expr: ExprId,
    pub pred_expr: ExprId,
    pub pred_name: &'a str,
    pub referenced_param_indices: &'a [usize],
    pub param_names: &'a [&'a str],
    /// Actual arguments in formal parameter order, including any receiver.
    pub args: &'a [ExprId],
    pub constraints: &'a [(ExprId, OctConstraint)],
}

/// Check a single call-site obligation. Only an Octagon proof returns `Ok(None)`.
pub fn verify_call_requires_with_consteval<'b>(
    body: &'b BodyView<'b>,
    call: &CallRequires<'_>,
    const_lookup: &impl Fn(ExprId) -> Option<RequiresConstVal<'b>>,
    evaluator: &mut impl RequiresConstEvaluator,
    var_count: u16,
    caller_facts: &[OctConstraint],
    alloc: Alloc<'_>,
) -> Result<Option<ConstRequiresProof>, ContractViolation> {
    match crate::rules::const_requires::check_call_requires_const(
        body,
        call.callee,
        call.call_expr,
        call.pred_expr,
        call.pred_name,
        call.referenced_param_indices,
        call.param_names,
        call.args,
        const_lookup,
        evaluator,
    ) {
        ConstRequiresCheckOutcome::Discharged(proof) => Ok(Some(proof)),
        ConstRequiresCheckOutcome::Violated(witness) => Err(ContractViolation::ConstRequiresViolated(witness)),
        ConstRequiresCheckOutcome::RuntimeFallback => {
            if call.constraints.is_empty() {
                return Err(ContractViolation::UnsupportedClause { expr: call.pred_expr });
            }
            verify_call_precondition(var_count, caller_facts, call.constraints, alloc)?;
            Ok(None)
        }
    }
}

/// Checks at a call site whether the caller's known `caller_facts` satisfy a callee's
/// `callee_requires` preconditions via `blaze-formal`'s [`Octagon`] DBM.
pub fn verify_call_precondition<'a>(
    var_count: u16,
    caller_facts: &[OctConstraint],
    callee_requires: &[(ExprId, OctConstraint)],
    alloc: Alloc<'a>,
) -> Result<ProofDigest, ContractViolation> {
    if usize::from(var_count) > MAX_CONTRACT_VARS {
        return Err(ContractViolation::TooManyVars {
            count: usize::from(var_count),
            max: MAX_CONTRACT_VARS,
        });
    }

    BrandedAlloc::scope(alloc, |ba| {
        let mut oct = LinearGuard::new(Octagon::top(var_count, ba)?, |o: Octagon<'_>| o.drop_with(ba));
        for &fact in caller_facts {
            oct.add_constraint(fact)?;
        }
        oct.close();
        for &(expr, req) in callee_requires {
            if !entails_contract(&oct, req)? {
                let mut probe =
                    LinearGuard::new(oct.clone_in(ba)?, |o: Octagon<'_>| o.drop_with(ba));
                probe.add_constraint(req)?;
                probe.close();
                return Err(ContractViolation::PreconditionViolated {
                    expr,
                    constraint: req,
                    provably_false: probe.is_bottom(),
                });
            }
        }
        Ok(oct.state_digest())
    })
}

/// Verifies all `requires(...)` and `ensures(...)` clauses (plus optional wire/slice offset
/// checks) attached to a [`BodyView`] using `blaze-formal`'s Octagon DBM solver.
///
/// `int_lit` maps integer-literal `ExprId`s in `body` to their parsed signed `i64` values.
pub fn verify_body_contracts<'a>(
    body: &BodyView<'_>,
    int_lit: impl Fn(ExprId) -> Option<i64>,
    extra_wire_checks: &[WireOffsetCheck],
    alloc: Alloc<'a>,
) -> Result<ContractProof, ContractViolation> {
    let mut vars = VarMap::new();

    // 1. Only parameter bindings are visible in requires clauses.
    for &p in body.params {
        collect_pat_bindings(body, p, &mut vars, 0)?;
    }

    let root = body.expr(body.root).map_err(ContractViolation::BodyRead)?;
    let (root_stmts, root_tail): (&[StmtId], Option<ExprId>) =
        if let Expr::Block { stmts, tail, .. } = root {
            (body.stmt_list(stmts).map_err(ContractViolation::BodyRead)?, tail)
        } else {
            (&[], Some(body.root))
        };
    if root_stmts.len() > MAX_BODY_STMTS {
        return Err(ContractViolation::BodyStmtLimitExceeded {
            count: root_stmts.len(),
            max: MAX_BODY_STMTS,
        });
    }

    // 2. Lower `requires(...)` clauses into octagonal constraints.
    let mut req_constraints = crate::scratch_vec::<(ExprId, OctConstraint)>(alloc);
    for &req_expr in body.requires {
        with alloc = alloc { extract_constraints(body, req_expr, &vars, &int_lit, &mut req_constraints, 0) }?;
    }

    // Reserve the return slot after requires, preserving the variable order used by wire checks.
    let ret_var = match body.ensures_ret {
        Some(pat) => {
            let pattern = body.pat(pat).map_err(ContractViolation::BodyRead)?;
            let Pat::Bind { sub: None, ann, .. } = pattern else {
                return Err(ContractViolation::MalformedBody);
            };
            if ann.by_ref.is_some() || vars.lookup(pat).is_some() || root_tail.is_none() {
                return Err(ContractViolation::MalformedBody);
            }
            Some(vars.intern(pat)?)
        }
        None => None,
    };

    // Postconditions see parameters and the result, never body-local bindings.
    let mut ens_constraints = crate::scratch_vec::<(ExprId, OctConstraint)>(alloc);
    for &ens_expr in body.ensures {
        with alloc = alloc { extract_constraints(body, ens_expr, &vars, &int_lit, &mut ens_constraints, 0) }?;
    }

    // 3. Lower straight-line `let x = expr;` assignments + return value binding.
    let mut assigns = crate::scratch_vec::<OctAssign>(alloc);
    for &sid in root_stmts {
        let unsupported = ContractViolation::UnsupportedBodyStmt { stmt: sid };
        let stmt = body.stmt(sid).map_err(ContractViolation::BodyRead)?;
        let Stmt::Let { pat, init: Some(init), else_: None, .. } = stmt else {
            return Err(unsupported);
        };
        let pattern = body.pat(pat).map_err(ContractViolation::BodyRead)?;
        let Pat::Bind { sub: None, ann, .. } = pattern else {
            return Err(unsupported);
        };
        if ann.by_ref.is_some() || vars.lookup(pat).is_some() {
            return Err(unsupported);
        }
        let term = extract_lin_term(body, init, &vars, &int_lit, 0, ret_var).ok_or(unsupported)?;
        with alloc = alloc { assigns.try_push(lin_term_to_assign(vars.intern(pat)?, term)) }.map_err(constraint_growth)?;
    }
    // Even an unbound return value can mutate a variable mentioned by an ensures clause.
    if let Some(expr) = root_tail {
        let term = extract_lin_term(body, expr, &vars, &int_lit, 0, ret_var)
            .ok_or(ContractViolation::UnsupportedTail { expr })?;
        if let Some(dst) = ret_var {
            with alloc = alloc { assigns.try_push(lin_term_to_assign(dst, term)) }.map_err(constraint_growth)?;
        }
    }

    verify_contract_clauses(
        vars.len,
        &req_constraints,
        &assigns,
        extra_wire_checks,
        &ens_constraints,
        alloc,
    )
}

/// Convenience helper: discharges a single wire-header offset check (`0 <= off && off + width <= cap`)
/// given `requires` constraints, returning the Rule-74 [`BoundsCheckElidedProof`] directly.
pub fn prove_wire_offset<'a>(
    var_count: u16,
    requires: &[OctConstraint],
    offset_var: VarId,
    width: i64,
    cap_var: VarId,
    alloc: Alloc<'a>,
) -> Result<BoundsCheckElidedProof, ContractViolation> {
    if usize::from(var_count) > MAX_CONTRACT_VARS {
        return Err(ContractViolation::TooManyVars {
            count: usize::from(var_count),
            max: MAX_CONTRACT_VARS,
        });
    }
    BrandedAlloc::scope(alloc, |ba| {
        let mut oct = LinearGuard::new(Octagon::top(var_count, ba)?, |o: Octagon<'_>| o.drop_with(ba));
        for &c in requires {
            oct.add_constraint(c)?;
        }
        oct.close();
        oct.prove_bounds_check(offset_var, width, cap_var).map_err(|error| {
            ContractViolation::WireOffsetOutOfBounds {
                expr: ExprId(0),
                offset_var,
                width,
                cap_var,
                error,
            }
        })
    })
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, BinOp, BoundsProofError, CallRequires, ContractViolation, Expr, ExprId, ItemKey,
        MAX_BODY_STMTS, MAX_CONTRACT_DEPTH, OctAssign, OctConstraint, ProofDigest,
        VarId, WireOffsetCheck, prove_wire_offset, verify_body_contracts, verify_call_precondition,
        verify_call_requires_with_consteval, verify_contract_clauses,
    };
    use crate::fixture::Bb;

    #[test]
    fn call_requires_checks_constants_before_octagon_and_preserves_unknown_goals() {
        use crate::const_requires::{BuiltinRequiresEvaluator, BuiltinRequiresOp, BuiltinRequiresRegistry};

        let h = blaze_own::testing::heap();
        let mut b = Bb::new();
        let p = b.param("x");
        let x = b.local(p);
        let zero = b.int_valued(None, 0);
        let one = b.int_valued(None, 1);
        let f = b.path(&["f"]);
        let good = b.call(f, &[one, one]);
        let bad = b.call(f, &[zero, one]);
        let dynamic = b.call(f, &[x, one]);
        let body = b.view(ItemKey(1), dynamic);
        let callee = ItemKey(2);
        let pred = ExprId(7);
        let entries = [(callee, pred, BuiltinRequiresOp::Ge)];
        let registry = BuiltinRequiresRegistry::new(&entries);
        let constraint = OctConstraint::Lower { var: VarId(0), bound: 1 };
        let goals = [(pred, constraint)];
        let check = |call_expr, arg, facts: &[OctConstraint], constraints: &[(ExprId, OctConstraint)]| {
            verify_call_requires_with_consteval(
                &body,
                &CallRequires {
                    callee, call_expr, pred_expr: pred, pred_name: "x >= min",
                    referenced_param_indices: &[0, 1], param_names: &["x", "min"],
                    args: &[arg, one], constraints,
                },
                &|_| None,
                &mut BuiltinRequiresEvaluator::new(registry),
                1, facts, h.alloc(),
            )
        };
        assert!(matches!(check(good, one, &[], &[]), Ok(Some(proof))
            if proof.call_expr == good && proof.pred_expr == pred && proof.callee == callee));
        assert!(matches!(check(bad, zero, &[constraint], &goals),
            Err(ContractViolation::ConstRequiresViolated(witness)) if witness.predicate_str() == "x >= min"));
        assert_eq!(check(dynamic, x, &[constraint], &goals), Ok(None));
        assert_eq!(check(dynamic, x, &[], &goals), Err(ContractViolation::PreconditionViolated {
            expr: pred, constraint, provably_false: false,
        }));
        assert_eq!(check(dynamic, x, &[], &[]), Err(ContractViolation::UnsupportedClause { expr: pred }));
    }

    #[test]
    fn contract_scopes_release_octagons_and_probes_before_returning() -> Result<(), ContractViolation> {
        use blaze_own::Erased;
        use blaze_own::testing::{Counting, TestHeap};

        let heap = Erased::new(Counting::new(TestHeap));
        let alloc = Alloc::of(&heap);
        let off = VarId(0);
        let len = VarId(1);
        let facts = [
            OctConstraint::Lower { var: off, bound: 0 },
            OctConstraint::Diff { lhs: off, rhs: len, bound: -4 },
        ];
        let requires = [(ExprId(1), facts[0]), (ExprId(2), facts[1])];
        let impossible = [(ExprId(3), OctConstraint::Upper { var: off, bound: -1 })];

        assert!(matches!(
            verify_contract_clauses(2, &requires, &[], &[], &impossible, alloc),
            Err(ContractViolation::PostconditionViolated { .. })
        ));
        heap.inner().assert_empty();
        assert!(matches!(
            verify_call_precondition(2, &facts, &impossible, alloc),
            Err(ContractViolation::PreconditionViolated { provably_false: true, .. })
        ));
        heap.inner().assert_empty();

        let proof = prove_wire_offset(2, &facts, off, 4, len, alloc)?;
        heap.inner().assert_empty();
        assert_eq!(proof.width(), 4);
        Ok(())
    }

    #[test]
    fn unsupported_clauses_cannot_disappear_from_a_conjunction() {
        let h = blaze_own::testing::heap();
        let mut b = Bb::new();
        let p = b.param("x");
        let x = b.local(p);
        let zero = b.int(None);
        let eq = b.e(Expr::Binary { op: BinOp::Eq, lhs: x, rhs: zero });
        let ne = b.e(Expr::Binary { op: BinOp::Ne, lhs: x, rhs: zero });
        let both = b.e(Expr::Binary { op: BinOp::And, lhs: eq, rhs: ne });
        let either = b.e(Expr::Binary { op: BinOp::Or, lhs: eq, rhs: ne });
        let falsity = b.e(Expr::Lit(crate::body::Lit::Bool(false)));
        let nonlinear = b.e(Expr::Binary { op: BinOp::Mul, lhs: x, rhs: x });
        let comparison = b.e(Expr::Binary { op: BinOp::Eq, lhs: nonlinear, rhs: zero });
        let requires = [eq];
        for (clause, expr) in [
            (ne, ne), (both, ne), (either, either), (falsity, falsity), (comparison, comparison),
        ] {
            let ensures = [clause];
            let mut body = b.view(ItemKey(1), x);
            body.requires = &requires;
            body.ensures = &ensures;
            assert_eq!(
                verify_body_contracts(&body, |_| Some(0), &[], h.alloc()),
                Err(ContractViolation::UnsupportedClause { expr }),
            );
        }
    }

    #[test]
    fn widened_unary_goals_cannot_prove_contracts() {
        let h = blaze_own::testing::heap();
        let expr = ExprId(1);
        let var = VarId(0);
        for constraint in [
            OctConstraint::Upper { var, bound: 1_i64 << 62 },
            OctConstraint::Lower { var, bound: -(1_i64 << 62) },
        ] {
            let goals = [(expr, constraint)];
            assert_eq!(
                verify_contract_clauses(1, &[], &[], &[], &goals, h.alloc()),
                Err(ContractViolation::PostconditionUnproven { expr, constraint }),
            );
            assert_eq!(
                verify_call_precondition(1, &[], &goals, h.alloc()),
                Err(ContractViolation::PreconditionViolated { expr, constraint, provably_false: false }),
            );
        }
    }

    #[test]
    fn result_is_only_visible_to_postconditions() {
        let h = blaze_own::testing::heap();
        let mut b = Bb::new();
        let p = b.param("x");
        let x = b.local(p);
        let r = b.bind("r");
        let result = b.local(r);
        let y = b.bind("y");
        let local = b.local(y);
        let init = b.let_(y, None, x);
        let valid = b.block(&[init], Some(local));
        let eq = b.e(Expr::Binary { op: BinOp::Eq, lhs: result, rhs: x });
        let leaked = b.e(Expr::Binary { op: BinOp::Eq, lhs: local, rhs: x });
        let verify = |root: ExprId, clause: ExprId| {
            let ensures = [clause];
            let mut body = b.view(ItemKey(1), root);
            body.ensures_ret = Some(r);
            body.ensures = &ensures;
            verify_body_contracts(&body, |_| None, &[], h.alloc())
        };
        assert_eq!(verify(valid, eq).map(|proof| proof.ensures_count()), Ok(1));
        assert_eq!(verify(result, eq), Err(ContractViolation::UnsupportedTail { expr: result }));
        assert_eq!(verify(valid, leaked), Err(ContractViolation::UnsupportedClause { expr: leaked }));
    }

    #[test]
    fn too_deep_postcondition_is_an_error() {
        let h = blaze_own::testing::heap();
        let mut b = Bb::new();
        let p = b.param("x");
        let x = b.local(p);
        let zero = b.int(None);
        let eq = b.e(Expr::Binary { op: BinOp::Eq, lhs: x, rhs: zero });
        let mut clause = eq;
        for _ in 0..MAX_CONTRACT_DEPTH {
            clause = b.e(Expr::Paren(clause));
        }
        let ensures = [clause];
        let mut body = b.view(ItemKey(1), x);
        body.ensures = &ensures;
        assert_eq!(
            verify_body_contracts(&body, |_| Some(0), &[], h.alloc()),
            Err(ContractViolation::DepthLimitExceeded { expr: eq }),
        );

        // A shallow DAG can still exceed the visit budget when expanded.
        let mut wide = eq;
        for _ in 0..7 {
            wide = b.e(Expr::Binary { op: BinOp::And, lhs: wide, rhs: wide });
        }
        let ensures = [wide];
        let mut body = b.view(ItemKey(1), x);
        body.ensures = &ensures;
        assert!(matches!(
            verify_body_contracts(&body, |_| Some(0), &[], h.alloc()),
            Err(ContractViolation::DepthLimitExceeded { .. }),
        ));
    }

    #[test]
    fn assignments_in_statements_tails_and_initializers_invalidate_the_proof() {
        let h = blaze_own::testing::heap();
        let mut b = Bb::new();
        let p = b.param_mut("x");
        let x = b.local(p);
        let zero = b.int(None);
        let one = b.int(None);
        let eq = b.e(Expr::Binary { op: BinOp::Eq, lhs: x, rhs: zero });
        let assign = b.e(Expr::Assign { lhs: x, rhs: one });
        let update = b.e(Expr::AssignOp { op: BinOp::Add, lhs: x, rhs: one });
        let call = b.call(x, &[]);
        let branch = b.if_(eq, x, Some(one));
        let stmt = b.semi(assign);
        let block = b.block(&[stmt], Some(x));
        let y = b.bind("y");
        let init = b.let_(y, None, block);
        let nested = b.block(&[init], Some(x));
        let paren = b.e(Expr::Paren(assign));
        let tail = b.block(&[], Some(paren));
        let pure = b.let_(y, None, x);
        let local = b.local(y);
        let valid = b.block(&[pure], Some(local));
        let clauses = [eq];
        let verify = |root: ExprId| {
            let mut body = b.view(ItemKey(1), root);
            body.requires = &clauses;
            body.ensures = &clauses;
            verify_body_contracts(&body, |id| Some(i64::from(id == one)), &[], h.alloc())
        };
        assert_eq!(verify(valid).map(|proof| proof.ensures_count()), Ok(1));
        assert_eq!(verify(block), Err(ContractViolation::UnsupportedBodyStmt { stmt }));
        assert_eq!(verify(nested), Err(ContractViolation::UnsupportedBodyStmt { stmt: init }));
        for expr in [assign, update, call, branch] {
            assert_eq!(verify(expr), Err(ContractViolation::UnsupportedTail { expr }));
        }
        assert_eq!(verify(tail), Err(ContractViolation::UnsupportedTail { expr: paren }));
    }

    #[test]
    fn malformed_root_or_statement_list_cannot_yield_a_proof() {
        let h = blaze_own::testing::heap();
        let mut b = Bb::new();
        let value = b.int(None);
        let stmt = b.semi(value);
        let root = b.block(&[stmt], None);
        let mut body = b.view(ItemKey(1), root);
        body.stmt_lists = &[];
        assert_eq!(
            verify_body_contracts(&body, |_| Some(0), &[], h.alloc()),
            Err(ContractViolation::BodyRead(crate::CheckError::Malformed(
                crate::Malformed::List { column: "stmt_lists", start: 0, len: 1 },
            ))),
        );
        body.root = ExprId(u32::MAX);
        assert_eq!(
            verify_body_contracts(&body, |_| Some(0), &[], h.alloc()),
            Err(ContractViolation::BodyRead(crate::CheckError::Malformed(
                crate::Malformed::Expr(body.root),
            ))),
        );
    }

    #[test]
    fn oversized_body_is_never_truncated() {
        let h = blaze_own::testing::heap();
        let mut b = Bb::new();
        let p = b.param("x");
        let x = b.local(p);
        let zero = b.int(None);
        let eq = b.e(Expr::Binary { op: BinOp::Eq, lhs: x, rhs: zero });
        let stmt = b.semi(x);
        let root = b.block(&[stmt; MAX_BODY_STMTS + 1], Some(x));
        let clauses = [eq];
        let mut body = b.view(ItemKey(1), root);
        body.requires = &clauses;
        body.ensures = &clauses;
        assert_eq!(
            verify_body_contracts(&body, |_| Some(0), &[], h.alloc()),
            Err(ContractViolation::BodyStmtLimitExceeded {
                count: MAX_BODY_STMTS + 1,
                max: MAX_BODY_STMTS,
            }),
        );
    }

    #[test]
    fn octagon_proves_valid_requires_ensures_and_wire_offset() -> Result<(), ContractViolation> {
        let h = blaze_own::testing::heap();
        let off = VarId(0);
        let len = VarId(1);
        let ret = VarId(2);

        // `requires(off >= 0 && off + 8 <= len)` -> body `ret = off + 4` -> `ensures(ret + 4 <= len)`
        let reqs = [
            (ExprId(1), OctConstraint::Lower { var: off, bound: 0 }),
            (ExprId(2), OctConstraint::Diff { lhs: off, rhs: len, bound: -8 }),
        ];
        let assigns = [OctAssign::AddConst { dst: ret, src: off, delta: 4 }];
        let wire_checks = [WireOffsetCheck { expr: ExprId(3), offset_var: off, width: 8, cap_var: len }];
        let ensures = [(ExprId(4), OctConstraint::Diff { lhs: ret, rhs: len, bound: -4 })];

        let proof = verify_contract_clauses(3, &reqs, &assigns, &wire_checks, &ensures, h.alloc())?;
        assert_eq!(proof.requires_count(), 2);
        assert_eq!(proof.ensures_count(), 1);
        assert_eq!(proof.elided_bounds_checks(), 1);
        assert_ne!(proof.octagon_digest(), ProofDigest::ZERO);
        Ok(())
    }

    #[test]
    fn octagon_refuses_violated_postcondition_and_oob_wire_offset() {
        let h = blaze_own::testing::heap();
        let x = VarId(0);
        let r = VarId(1);

        // `requires(x >= 0)` -> body `r = x + 1` -> `ensures(r <= x)` (provably false!)
        let reqs = [(ExprId(1), OctConstraint::Lower { var: x, bound: 0 })];
        let assigns = [OctAssign::AddConst { dst: r, src: x, delta: 1 }];
        let bad_ens = [(ExprId(2), OctConstraint::Diff { lhs: r, rhs: x, bound: 0 })];

        let err = verify_contract_clauses(2, &reqs, &assigns, &[], &bad_ens, h.alloc())
            .expect_err("provably false postcondition must fail at compile time");
        assert!(matches!(err, ContractViolation::PostconditionViolated { expr: ExprId(2), .. }));

        // Out-of-bounds wire offset: `requires(off >= 0 && off + 4 <= len)` trying 8-byte read!
        let off = VarId(0);
        let len = VarId(1);
        let oob_err = prove_wire_offset(
            2,
            &[
                OctConstraint::Lower { var: off, bound: 0 },
                OctConstraint::Diff { lhs: off, rhs: len, bound: -4 },
            ],
            off,
            8,
            len,
            h.alloc(),
        )
        .expect_err("8-byte read with only 4-byte headroom must fail");
        assert!(matches!(
            oob_err,
            ContractViolation::WireOffsetOutOfBounds {
                width: 8,
                error: BoundsProofError::UpperBoundNotProved { width: 8, .. },
                ..
            }
        ));
    }

    #[test]
    fn octagon_refuses_contradictory_requires_and_bad_call_precondition() {
        let h = blaze_own::testing::heap();
        let x = VarId(0);
        // Contradictory `requires(x >= 10 && x <= 5)`.
        let bad_reqs = [
            (ExprId(1), OctConstraint::Lower { var: x, bound: 10 }),
            (ExprId(2), OctConstraint::Upper { var: x, bound: 5 }),
        ];
        let err = verify_contract_clauses(1, &bad_reqs, &[], &[], &[], h.alloc())
            .expect_err("contradictory requires must fail");
        assert_eq!(err, ContractViolation::UnsatisfiableRequires { expr: ExprId(2) });

        // Call-site precondition violation: caller has `x == 0`, callee requires `x >= 1`.
        let call_err = verify_call_precondition(
            1,
            &[OctConstraint::EqConst { var: x, value: 0 }],
            &[(ExprId(9), OctConstraint::Lower { var: x, bound: 1 })],
            h.alloc(),
        )
        .expect_err("provably violated call precondition must fail");
        assert_eq!(
            call_err,
            ContractViolation::PreconditionViolated {
                expr: ExprId(9),
                constraint: OctConstraint::Lower { var: x, bound: 1 },
                provably_false: true,
            }
        );
    }
}
