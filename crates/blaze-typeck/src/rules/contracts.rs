//! F2 Refinement Contracts (`requires` / `ensures`) -> `blaze-formal` Octagon DBM verifier
//! (`blaze-typeck::rules::contracts`).
//!
//! Discharges relational integer preconditions (`requires`), postconditions (`ensures`),
//! call-site precondition checks, and wire/slice offset bounds (`0 <= off && off + width <= len`)
//! using [`blaze_formal::octagon::Octagon`] tight integer closure and strengthening.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators
//! (`BrandedAlloc` / `DropWith`), zero `core::fmt`, zero `as` casts, strictly bounded (Rule 18).

#![blaze::sans_io]

use blaze_formal::octagon::{
    BoundsCheckElidedProof, BoundsProofError, OctAssign, OctConstraint, Octagon, VarId,
};
use blaze_formal::{FormalError, ProofDigest};
use blaze_own::{Alloc, BrandedAlloc, DropWith, LinearGuard, Vec, with_brand};

use crate::body::{BinOp, BodyView, Expr, Pat, Stmt, UnOp};
use crate::ids::{ExprId, PatId};

/// Maximum number of tracked integer variables per verified function contract (Rule 18).
pub const MAX_CONTRACT_VARS: usize = 64;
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
    /// `requires(...)` clauses are mutually contradictory (`Octagon::is_bottom()`).
    UnsatisfiableRequires { expr: ExprId },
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
    len: usize,
}

impl VarMap {
    const fn new() -> Self {
        Self { pats: [PatId(0); MAX_CONTRACT_VARS], len: 0 }
    }

    fn lookup(&self, pat: PatId) -> Option<VarId> {
        let mut i = 0usize;
        while i < self.len {
            if self.pats[i] == pat {
                return u16::try_from(i).ok().map(VarId);
            }
            i += 1;
        }
        None
    }

    fn intern(&mut self, pat: PatId) -> Result<VarId, ContractViolation> {
        if let Some(id) = self.lookup(pat) {
            return Ok(id);
        }
        if self.len >= MAX_CONTRACT_VARS {
            return Err(ContractViolation::TooManyVars {
                count: self.len + 1,
                max: MAX_CONTRACT_VARS,
            });
        }
        let idx = self.len;
        self.pats[idx] = pat;
        self.len += 1;
        u16::try_from(idx).map(VarId).map_err(|_| ContractViolation::TooManyVars {
            count: self.len,
            max: MAX_CONTRACT_VARS,
        })
    }

    fn count_u16(&self) -> u16 {
        u16::try_from(self.len).unwrap_or(u16::MAX)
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
    while top > 0 {
        top -= 1;
        let Some(&(cur, depth)) = stack.get(top) else {
            break;
        };
        if depth >= MAX_CONTRACT_DEPTH {
            continue;
        }
        let Ok(p) = body.pat(cur) else {
            continue;
        };
        match p {
            Pat::Bind { sub, .. } => {
                let _ = vars.intern(cur)?;
                if let Some(inner) = sub
                    && let Some(slot) = stack.get_mut(top)
                {
                    *slot = (inner, depth + 1);
                    top += 1;
                }
            }
            Pat::Ref { inner, .. } => {
                if let Some(slot) = stack.get_mut(top) {
                    *slot = (inner, depth + 1);
                    top += 1;
                }
            }
            Pat::Tuple { elems, .. } => {
                if let Ok(list) = body.pat_list(elems) {
                    for &child in list.iter().rev() {
                        if let Some(slot) = stack.get_mut(top) {
                            *slot = (child, depth + 1);
                            top += 1;
                        }
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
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
) -> Option<LinTerm> {
    let mut ops: [LinOp; MAX_WORKLIST_ITEMS] = [LinOp::Neg; MAX_WORKLIST_ITEMS];
    let mut op_len: usize = 1;
    if let Some(slot) = ops.get_mut(0) {
        *slot = LinOp::Eval(expr, start_depth);
    }
    let mut vals: [LinTerm; MAX_WORKLIST_ITEMS] = [LinTerm::Const(0); MAX_WORKLIST_ITEMS];
    let mut val_len: usize = 0;

    while op_len > 0 {
        op_len -= 1;
        let &op = ops.get(op_len)?;
        match op {
            LinOp::Eval(cur, depth) => {
                if depth >= MAX_CONTRACT_DEPTH {
                    return None;
                }
                let node = body.expr(cur).ok()?;
                match node {
                    Expr::Paren(inner) => {
                        *ops.get_mut(op_len)? = LinOp::Eval(inner, depth + 1);
                        op_len += 1;
                    }
                    Expr::Lit(_) => {
                        let c = int_lit(cur)?;
                        *vals.get_mut(val_len)? = LinTerm::Const(c);
                        val_len += 1;
                    }
                    Expr::Local(pat) => {
                        let var = vars.lookup(pat)?;
                        *vals.get_mut(val_len)? = LinTerm::VarOffset { var, offset: 0 };
                        val_len += 1;
                    }
                    Expr::Unary { op: UnOp::Neg, operand } => {
                        *ops.get_mut(op_len)? = LinOp::Neg;
                        op_len += 1;
                        *ops.get_mut(op_len)? = LinOp::Eval(operand, depth + 1);
                        op_len += 1;
                    }
                    Expr::Binary { op: BinOp::Add, lhs, rhs } => {
                        *ops.get_mut(op_len)? = LinOp::Add;
                        op_len += 1;
                        *ops.get_mut(op_len)? = LinOp::Eval(rhs, depth + 1);
                        op_len += 1;
                        *ops.get_mut(op_len)? = LinOp::Eval(lhs, depth + 1);
                        op_len += 1;
                    }
                    Expr::Binary { op: BinOp::Sub, lhs, rhs } => {
                        *ops.get_mut(op_len)? = LinOp::Sub;
                        op_len += 1;
                        *ops.get_mut(op_len)? = LinOp::Eval(rhs, depth + 1);
                        op_len += 1;
                        *ops.get_mut(op_len)? = LinOp::Eval(lhs, depth + 1);
                        op_len += 1;
                    }
                    _ => return None,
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
                    _ => None,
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
                    _ => None,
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
        _ => None,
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
        _ => None,
    }
}

/// Extracts atomic [`OctConstraint`]s from a boolean contract expression (`&&`, `<`, `<=`, `>`,
/// `>=`, `==`).
fn extract_constraints<'a>(
    body: &BodyView<'_>,
    expr: ExprId,
    vars: &VarMap,
    int_lit: &impl Fn(ExprId) -> Option<i64>,
    out: &mut Vec<(ExprId, OctConstraint), Alloc<'a>>,
    start_depth: usize,
) {
    let mut stack: [(ExprId, usize); MAX_WORKLIST_ITEMS] = [(expr, start_depth); MAX_WORKLIST_ITEMS];
    let mut top: usize = 1;
    while top > 0 {
        top -= 1;
        let Some(&(cur, depth)) = stack.get(top) else {
            break;
        };
        if depth >= MAX_CONTRACT_DEPTH {
            continue;
        }
        let Ok(node) = body.expr(cur) else {
            continue;
        };
        match node {
            Expr::Paren(inner) => {
                if let Some(slot) = stack.get_mut(top) {
                    *slot = (inner, depth + 1);
                    top += 1;
                }
            }
            Expr::Binary { op: BinOp::And, lhs, rhs } => {
                if let Some(slot) = stack.get_mut(top) {
                    *slot = (rhs, depth + 1);
                    top += 1;
                }
                if let Some(slot) = stack.get_mut(top) {
                    *slot = (lhs, depth + 1);
                    top += 1;
                }
            }
            Expr::Binary { op, lhs, rhs } => {
                let Some(l) = extract_lin_term(body, lhs, vars, int_lit, depth + 1) else {
                    continue;
                };
                let Some(r) = extract_lin_term(body, rhs, vars, int_lit, depth + 1) else {
                    continue;
                };
                let constraint = match op {
                    BinOp::Lt => encode_le(l, r, true),
                    BinOp::Le => encode_le(l, r, false),
                    BinOp::Gt => encode_le(r, l, true),
                    BinOp::Ge => encode_le(r, l, false),
                    BinOp::Eq => encode_eq(l, r),
                    _ => None,
                };
                if let Some(c) = constraint {
                    out.push((cur, c));
                }
            }
            _ => {}
        }
    }
}

/// Converts a linear expression into an exact [`OctAssign`] for destination variable `dst`.
fn lin_term_to_assign(dst: VarId, term: Option<LinTerm>) -> OctAssign {
    match term {
        Some(LinTerm::Const(value)) => OctAssign::Const { dst, value },
        Some(LinTerm::VarOffset { var, offset }) => {
            OctAssign::AddConst { dst, src: var, delta: offset }
        }
        Some(LinTerm::NegVarOffset { var, offset }) => {
            OctAssign::NegAddConst { dst, src: var, delta: offset }
        }
        _ => OctAssign::Unknown { dst },
    }
}

/// Checks whether `oct` proves `constraint` holds, or proves its negation (violation).
fn check_entailed_or_violated<'id, A: core::alloc::Allocator>(
    oct: &Octagon<'id>,
    constraint: OctConstraint,
    expr: ExprId,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<(), ContractViolation> {
    if oct.entails(constraint)? {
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

    with_brand(|brand| {
        let ba = BrandedAlloc::new(alloc, brand);
        let mut oct = LinearGuard::new(Octagon::top(var_count, &ba)?, |o: Octagon<'_>| {
            o.drop_with(&ba)
        });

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
        let mut elided: u16 = 0;
        for wc in wire_checks {
            match oct.prove_bounds_check(wc.offset_var, wc.width, wc.cap_var) {
                Ok(_proof) => {
                    elided = elided.saturating_add(1);
                }
                Err(error) => {
                    return Err(ContractViolation::WireOffsetOutOfBounds {
                        expr: wc.expr,
                        offset_var: wc.offset_var,
                        width: wc.width,
                        cap_var: wc.cap_var,
                        error,
                    });
                }
            }
        }

        // 4. Verify every `ensures(...)` postcondition is entailed by the closed exit DBM.
        for &(expr, c) in ensures {
            check_entailed_or_violated(&oct, c, expr, &ba)?;
        }

        Ok(ContractProof {
            var_count,
            requires_count: u16::try_from(requires.len()).unwrap_or(u16::MAX),
            ensures_count: u16::try_from(ensures.len()).unwrap_or(u16::MAX),
            elided_bounds_checks: elided,
            octagon_digest: oct.state_digest(),
        })
    })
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

    with_brand(|brand| {
        let ba = BrandedAlloc::new(alloc, brand);
        let mut oct = LinearGuard::new(Octagon::top(var_count, &ba)?, |o: Octagon<'_>| {
            o.drop_with(&ba)
        });
        for &fact in caller_facts {
            oct.add_constraint(fact)?;
        }
        oct.close();
        for &(expr, req) in callee_requires {
            if !oct.entails(req)? {
                let mut probe =
                    LinearGuard::new(oct.clone_in(&ba)?, |o: Octagon<'_>| o.drop_with(&ba));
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

    // 1. Intern parameter bindings, `ensures_ret` binding, and local `let` bindings.
    for &p in body.params {
        collect_pat_bindings(body, p, &mut vars, 0)?;
    }
    let ret_var = match body.ensures_ret {
        Some(ret_pat) => {
            collect_pat_bindings(body, ret_pat, &mut vars, 0)?;
            vars.lookup(ret_pat)
        }
        None => None,
    };

    // Walk top-level block statements in `body.root` to intern `let` locals.
    let mut root_stmts: &[crate::ids::StmtId] = &[];
    let mut root_tail: Option<ExprId> = Some(body.root);
    if let Ok(Expr::Block { stmts, tail, .. }) = body.expr(body.root) {
        if let Ok(sl) = body.stmt_list(stmts) {
            root_stmts = sl;
        }
        root_tail = tail;
    }

    for &sid in root_stmts.iter().take(MAX_BODY_STMTS) {
        if let Ok(Stmt::Let { pat, .. }) = body.stmt(sid) {
            collect_pat_bindings(body, pat, &mut vars, 0)?;
        }
    }

    // 2. Lower `requires(...)` clauses into octagonal constraints.
    let mut req_constraints: Vec<(ExprId, OctConstraint), Alloc<'a>> = Vec::new_in(alloc);
    for &req_expr in body.requires {
        extract_constraints(body, req_expr, &vars, &int_lit, &mut req_constraints, 0);
    }

    // 3. Lower straight-line `let x = expr;` assignments + return value binding.
    let mut assigns: Vec<OctAssign, Alloc<'a>> = Vec::new_in(alloc);
    for &sid in root_stmts.iter().take(MAX_BODY_STMTS) {
        if let Ok(Stmt::Let { pat, init, .. }) = body.stmt(sid)
            && let Some(dst) = vars.lookup(pat)
        {
            let term = init.and_then(|e| extract_lin_term(body, e, &vars, &int_lit, 0));
            assigns.push(lin_term_to_assign(dst, term));
        }
    }
    if let (Some(dst), Some(tail_expr)) = (ret_var, root_tail) {
        let term = extract_lin_term(body, tail_expr, &vars, &int_lit, 0);
        assigns.push(lin_term_to_assign(dst, term));
    }

    // 4. Lower `ensures(...)` clauses into octagonal proof obligations.
    let mut ens_constraints: Vec<(ExprId, OctConstraint), Alloc<'a>> = Vec::new_in(alloc);
    for &ens_expr in body.ensures {
        extract_constraints(body, ens_expr, &vars, &int_lit, &mut ens_constraints, 0);
    }

    verify_contract_clauses(
        vars.count_u16(),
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
    with_brand(|brand| {
        let ba = BrandedAlloc::new(alloc, brand);
        let mut oct = LinearGuard::new(Octagon::top(var_count, &ba)?, |o: Octagon<'_>| {
            o.drop_with(&ba)
        });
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
    use super::*;

    #[test]
    fn octagon_proves_valid_requires_ensures_and_wire_offset() {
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

        let proof = verify_contract_clauses(3, &reqs, &assigns, &wire_checks, &ensures, h.alloc())
            .expect("valid relational contract and 8-byte wire offset must verify");
        assert_eq!(proof.requires_count(), 2);
        assert_eq!(proof.ensures_count(), 1);
        assert_eq!(proof.elided_bounds_checks(), 1);
        assert_ne!(proof.octagon_digest(), ProofDigest::ZERO);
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
