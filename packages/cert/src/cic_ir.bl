//! IR-agnostic proof-carrying intermediate representation (`CicFn`, `CicExpr`),
//! deterministic concrete evaluator, falsifier-first + vacuity engine, and direct
//! in-memory lowering into Blaze's Lean 4 CIC kernel ([`crate::lean_kernel::KernelEnv`]).
//!
//! Zero external prover binaries, zero `.lean` files, strict `#![no_std]` and
//! `#![forbid(unsafe_code)]`, explicit [`Alloc`] everywhere, and fully deterministic.

use core::fmt;

use blaze_int::{Int, idx, len32};
use blaze_own::cap::{String, Vec};
use blaze_own::Alloc;

use crate::opt_gate::splitmix64;
use crate::guarded::{Guarded, format_scratch, guard};

use crate::cic_prelude::Prelude;
use crate::lean_kernel::{DeclKind, Expr, ExprId, KernelEnv, KernelError, LevelId, NameId};

/// Maximum recursion depth for expression evaluation and lowering.
const MAX_EVAL_DEPTH: u32 = 256;
/// Bound expanded work even for a shallow DAG with repeated children.
const MAX_EXPR_STEPS: usize = 4096;

/// Maximum Cartesian domain size for exhaustive falsification before switching to
/// corner-case + seeded SplitMix64 sampling.
const MAX_EXHAUSTIVE_DOMAIN: u64 = 4_096;

/// Proof-carrying value type in the IR-agnostic verification layer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CicTy {
    Bool,
    Nat,
    Uint(u8),
    Int(u8),
    Unit,
}

impl CicTy {
    /// Bit width for fixed-width machine integers (`Uint(w)` / `Int(w)`).
    #[inline]
    pub const fn bit_width(self) -> Option<u8> {
        match self {
            Self::Uint(w) | Self::Int(w) => Some(w),
            Self::Bool | Self::Nat | Self::Unit => None,
        }
    }

    #[inline]
    pub const fn is_signed(self) -> bool {
        matches!(self, Self::Int(_))
    }

    #[inline]
    pub const fn is_unsigned(self) -> bool {
        matches!(self, Self::Uint(_) | Self::Nat)
    }

    #[inline]
    pub const fn is_word(self) -> bool {
        matches!(self, Self::Uint(_) | Self::Int(_))
    }

    #[inline]
    pub const fn is_bool(self) -> bool {
        matches!(self, Self::Bool)
    }
}

/// Binary operator in [`CicExpr::BinOp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CicBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    /// Raw bitvector shift, zero-filled for counts at least the word width.
    Shl,
    /// Raw bitvector shift with an unsigned count. Signed words replicate
    /// their sign bit even on overshift, as in the CIC-to-BV lowering.
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
}

impl CicBinOp {
    #[inline]
    pub const fn is_comparison(self) -> bool {
        matches!(self, Self::Eq | Self::Ne | Self::Lt | Self::Le | Self::Gt | Self::Ge)
    }

    #[inline]
    pub const fn is_logical(self) -> bool {
        matches!(self, Self::And | Self::Or | Self::Implies)
    }

    #[inline]
    pub const fn returns_bool(self) -> bool {
        self.is_comparison() || self.is_logical()
    }
}

/// Unary operator in [`CicExpr::UnOp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CicUnOp {
    Not,
    Neg,
    BitNot,
}

/// Arena index into [`CicFn::exprs`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CicExprId(pub u32);

/// Expression node stored in [`CicFn::exprs`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CicExpr {
    Param(u32),
    Result,
    BoolLit(bool),
    IntLit(i128),
    UintLit(u64),
    UnOp { op: CicUnOp, arg: CicExprId },
    BinOp { op: CicBinOp, lhs: CicExprId, rhs: CicExprId },
    Select { cond: CicExprId, then_val: CicExprId, else_val: CicExprId },
    Trap,
    Ub,
}

/// Named typed parameter of a [`CicFn`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CicParam<'a> {
    pub name: &'a str,
    pub ty: CicTy,
}

/// Parameters in declaration order, addressed by their position in the signature.
#[derive(Debug)]
pub struct CicParams<'a>(Guarded<'a, Vec<CicParam<'a>>>);

impl<'a> CicParams<'a> {
    pub fn get(&self, index: usize) -> Option<&CicParam<'a>> {
        self.as_slice().get(index)
    }

    pub fn as_slice(&self) -> &[CicParam<'a>] {
        self.0.as_slice()
    }

    pub fn iter(&self) -> core::slice::Iter<'_, CicParam<'a>> {
        self.0.iter()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// IR-agnostic function or theorem with explicit preconditions (`requires`) and
/// postconditions (`ensures`).
#[derive(Debug)]
pub struct CicFn<'a> {
    pub name: Guarded<'a, String>,
    pub params: CicParams<'a>,
    pub ret_ty: CicTy,
    pub exprs: Guarded<'a, Vec<CicExpr>>,
    pub body: CicExprId,
    pub requires: Guarded<'a, Vec<CicExprId>>,
    pub ensures: Guarded<'a, Vec<CicExprId>>,
    pub is_theorem: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RefinementMode {
    WellFormed,
    Exact,
    Modular,
    /// Exact contract body or postcondition, under checked preconditions.
    Contract,
}

impl RefinementMode {
    fn child(self, modular: bool) -> Self {
        match self {
            Self::WellFormed => Self::WellFormed,
            Self::Contract => Self::Contract,
            Self::Modular if modular => Self::Modular,
            Self::Exact | Self::Modular => Self::Exact,
        }
    }
}

#[derive(Clone, Copy)]
struct CheckedExpr {
    expected: CicTy,
    mode: RefinementMode,
    depth: u32,
    cost: usize,
}

impl<'a> CicFn<'a> {
    /// Create a new empty [`CicFn`] in `alloc`.
    pub fn new_in(name: &str, ret_ty: CicTy, alloc: Alloc<'a>) -> Self {
        Self {
            name: with alloc = alloc { Guarded::from_str(name) },
            params: CicParams(guard(Vec::new(), alloc)),
            ret_ty,
            exprs: guard(Vec::new(), alloc),
            body: CicExprId(0),
            requires: guard(Vec::new(), alloc),
            ensures: guard(Vec::new(), alloc),
            is_theorem: false,
        }
    }

    /// Append a typed parameter and return its 0-based parameter index.
    /// At capacity, return the reserved invalid index without appending.
    pub fn add_param(&mut self, name: &'a str, ty: CicTy) -> u32 {
        let id = len32(self.params.len()).unwrap_or(u32::MAX);
        if id == u32::MAX {
            return id;
        }
        self.params.0.push(CicParam { name, ty });
        id
    }

    /// Append an expression node and return its [`CicExprId`].
    /// At capacity, return the reserved invalid ID without appending.
    pub fn push_expr(&mut self, expr: CicExpr) -> CicExprId {
        let id = len32(self.exprs.len()).unwrap_or(u32::MAX);
        if id == u32::MAX {
            return CicExprId(id);
        }
        self.exprs.push(expr);
        CicExprId(id)
    }

    /// Set the body expression of the function or theorem.
    #[inline]
    pub fn set_body(&mut self, body: CicExprId) {
        self.body = body;
    }

    /// Append a precondition expression (must evaluate to `Bool`).
    #[inline]
    pub fn add_requires(&mut self, req: CicExprId) {
        self.requires.push(req);
    }

    /// Append a postcondition expression (may reference [`CicExpr::Result`]).
    #[inline]
    pub fn add_ensures(&mut self, ens: CicExprId) {
        self.ensures.push(ens);
    }

    /// Mark whether this item is a boolean theorem (`body` must hold for all inputs
    /// satisfying `requires`) rather than a value-returning function with `ensures`.
    #[inline]
    pub fn set_theorem(&mut self, is_theorem: bool) {
        self.is_theorem = is_theorem;
    }

    // Once an insertion could have been dropped, even a previously valid root
    // cannot certify the requested function. Also cover directly populated arenas.
    pub(crate) fn has_id_space(&self) -> bool {
        self.params.len() < idx(u32::MAX) && self.exprs.len() < idx(u32::MAX)
    }

    /// Look up expression `id` if in bounds.
    #[inline]
    pub fn expr(&self, id: CicExprId) -> Option<CicExpr> {
        if !self.has_id_space() {
            return None;
        }
        self.exprs.as_slice().get(idx(id.0)).copied()
    }

    /// Infer the [`CicTy`] of expression `id` (best-effort, bounded depth).
    pub fn infer_expr_ty(&self, id: CicExprId) -> CicTy {
        self.infer_expr_ty_rec(id, 0)
    }

    fn infer_expr_ty_rec(&self, id: CicExprId, depth: u32) -> CicTy {
        if depth > MAX_EVAL_DEPTH {
            return self.ret_ty;
        }
        let Some(expr) = self.expr(id) else {
            return self.ret_ty;
        };
        match expr {
            CicExpr::Param(p) => self
                .params
                .as_slice()
                .get(idx(p))
                .map_or(self.ret_ty, |param| param.ty),
            CicExpr::Result => self.ret_ty,
            CicExpr::BoolLit(_) => CicTy::Bool,
            CicExpr::IntLit(_) => CicTy::Int(64),
            CicExpr::UintLit(_) => CicTy::Uint(64),
            CicExpr::UnOp { op, arg } => match op {
                CicUnOp::Not => CicTy::Bool,
                CicUnOp::Neg | CicUnOp::BitNot => self.infer_expr_ty_rec(arg, depth + 1),
            },
            CicExpr::BinOp { op, lhs, rhs } => {
                if op.returns_bool() {
                    CicTy::Bool
                } else {
                    self.infer_numeric_pair_ty(lhs, rhs, depth + 1)
                }
            }
            CicExpr::Select { then_val, else_val, .. } => {
                if matches!(self.expr(then_val), Some(CicExpr::Trap | CicExpr::Ub)) {
                    self.infer_expr_ty_rec(else_val, depth + 1)
                } else if matches!(self.expr(else_val), Some(CicExpr::Trap | CicExpr::Ub)) {
                    self.infer_expr_ty_rec(then_val, depth + 1)
                } else {
                    self.infer_numeric_pair_ty(then_val, else_val, depth + 1)
                }
            }
            CicExpr::Trap | CicExpr::Ub => self.ret_ty,
        }
    }

    fn infer_numeric_pair_ty(&self, lhs: CicExprId, rhs: CicExprId, depth: u32) -> CicTy {
        let lhs_is_lit = matches!(self.expr(lhs), Some(CicExpr::IntLit(_) | CicExpr::UintLit(_)));
        let rhs_is_lit = matches!(self.expr(rhs), Some(CicExpr::IntLit(_) | CicExpr::UintLit(_)));
        if (lhs_is_lit && !rhs_is_lit)
            || matches!(self.expr(rhs), Some(CicExpr::Param(_) | CicExpr::Result))
        {
            return self.infer_expr_ty_rec(rhs, depth);
        }
        self.infer_expr_ty_rec(lhs, depth)
    }

    // Literals have no width of their own. Carry the enclosing result type
    // through arithmetic and select arms, stopping at comparisons.
    fn operand_ty(&self, op: CicBinOp, lhs: CicExprId, rhs: CicExprId, expected: CicTy) -> CicTy {
        if op.returns_bool() {
            self.infer_numeric_pair_ty(lhs, rhs, 0)
        } else {
            expected
        }
    }

    fn positive_divisor(&self, rhs: CicExprId, ty: CicTy) -> bool {
        let n = match self.expr(rhs) {
            Some(CicExpr::UintLit(n)) => i128::from(n),
            Some(CicExpr::IntLit(n)) => n,
            Some(CicExpr::Param(_) | CicExpr::Result | CicExpr::BoolLit(_) | CicExpr::UnOp { .. }
                | CicExpr::BinOp { .. } | CicExpr::Select { .. } | CicExpr::Trap | CicExpr::Ub)
            | None => return false,
        };
        let upper = match ty {
            CicTy::Int(w) => max_signed(w),
            CicTy::Uint(w) => i128::from(mask_u64(w)),
            CicTy::Nat => i128::from(u64::MAX),
            CicTy::Bool | CicTy::Unit => return false,
        };
        n > 0 && n <= upper
    }

    // An unsigned upper bound before modular reduction. Only contract
    // conclusions can use premises, never the premises themselves.
    fn unsigned_bound(&self, id: CicExprId, w: u8, mode: RefinementMode) -> u64 {
        if let Some(CicExpr::UintLit(n)) = self.expr(id) {
            return n;
        }
        let mut bound = mask_u64(w);
        if let Some(CicExpr::BinOp { op: CicBinOp::Div, rhs, .. }) = self.expr(id) {
            if let Some(CicExpr::UintLit(divisor)) = self.expr(rhs) {
                if divisor != 0 {
                    return bound / divisor;
                }
            }
        }
        if mode == RefinementMode::Contract && matches!(self.expr(id), Some(CicExpr::Param(_))) {
            for &req in self.requires.as_slice() {
                if let Some(CicExpr::BinOp { op: CicBinOp::Lt, lhs, rhs }) = self.expr(req) {
                    if lhs == id {
                        // The exact premise check requires both operands to be
                        // Uint(w), so a nonliteral RHS is at most 2^w - 1.
                        let upper = if let Some(CicExpr::UintLit(n)) = self.expr(rhs) {
                            n
                        } else {
                            mask_u64(w)
                        };
                        bound = bound.min(upper.saturating_sub(1));
                    }
                }
            }
        }
        bound
    }

    pub(crate) fn refinement_well_formed(&self) -> bool {
        self.check_refinement(RefinementMode::WellFormed, true)
    }

    pub(crate) fn refinement_supported(&self, source_ub: bool) -> bool {
        // The UB proof quantifies over every target outcome. Preconditions
        // still appear in the theorem, so they must lower exactly.
        self.check_refinement(RefinementMode::Modular, !source_ub)
    }

    pub(crate) fn exact_preconditions(&self) -> bool {
        self.check_refinement(RefinementMode::Exact, false)
    }

    fn check_refinement(&self, mode: RefinementMode, check_body: bool) -> bool {
        let valid = |ty: CicTy| !ty.bit_width().is_some_and(|w| w == 0 || w > 64);
        if !self.has_id_space() || !valid(self.ret_ty) || !self.params.as_slice().iter().all(|p| valid(p.ty)) {
            return false;
        }
        let mut memo = guard(Vec::<Option<CheckedExpr>>::new(), self.exprs.allocator());
        with alloc = self.exprs.allocator() {
            memo.get_mut().resize(self.exprs.len(), None);
        }
        // Charge expanded size even on cache hits: the concrete evaluator
        // and term lowering both follow every edge of the expanded tree.
        let mut steps = MAX_EXPR_STEPS;
        let cache = memo.get_mut().as_mut_slice();
        let outcome = matches!(self.expr(self.body), Some(CicExpr::Trap | CicExpr::Ub));
        let premise_mode = if mode == RefinementMode::Contract {
            RefinementMode::Exact
        } else {
            mode.child(false)
        };
        self.requires.as_slice().iter().all(|&req| {
            self.refinement_expr_supported(req, CicTy::Bool, premise_mode, 0, &mut steps, cache)
        }) && (!check_body || outcome || self.refinement_expr_supported(
            self.body, self.ret_ty, mode, 0, &mut steps, cache,
        )) && (mode != RefinementMode::Contract || self.ensures.as_slice().iter().all(|&ens| {
            self.refinement_expr_supported(ens, CicTy::Bool, mode, 0, &mut steps, cache)
        }))
    }

    fn refinement_expr_supported(
        &self,
        id: CicExprId,
        expected: CicTy,
        mode: RefinementMode,
        depth: u32,
        steps: &mut usize,
        memo: &mut [Option<CheckedExpr>],
    ) -> bool {
        if depth > MAX_EVAL_DEPTH || *steps == 0 {
            return false;
        }
        let Some(expr) = self.expr(id) else { return false };
        if let Some(Some(hit)) = memo.get(idx(id.0)) {
            if hit.expected == expected && hit.mode == mode && hit.depth == depth {
                if hit.cost > *steps {
                    return false;
                }
                *steps -= hit.cost;
                return true;
            }
        }
        let start = *steps;
        *steps -= 1;
        let mut child = |arg, ty, modulo| {
            self.refinement_expr_supported(arg, ty, mode.child(modulo), depth + 1, steps, memo)
        };
        let well_formed_only = mode == RefinementMode::WellFormed;
        let ok = match expr {
            CicExpr::Param(i) => {
                self.params.as_slice().get(idx(i)).is_some_and(|p| p.ty == expected)
            }
            CicExpr::BoolLit(_) => expected == CicTy::Bool,
            CicExpr::UintLit(n) => {
                expected == CicTy::Nat || matches!(expected, CicTy::Uint(w) if n <= mask_u64(w))
            }
            CicExpr::IntLit(n) => {
                matches!(expected, CicTy::Int(w) if n >= min_signed(w) && n <= max_signed(w))
                    && (well_formed_only || n >= 0)
            }
            CicExpr::Select { cond, then_val, else_val } => {
                child(cond, CicTy::Bool, false)
                    && child(then_val, expected, mode == RefinementMode::Modular)
                    && child(else_val, expected, mode == RefinementMode::Modular)
            }
            CicExpr::UnOp { op, arg } => {
                let valid = match op {
                    CicUnOp::Not => expected.is_bool(),
                    CicUnOp::BitNot => expected.is_bool() || (well_formed_only && expected.is_word()),
                    CicUnOp::Neg => well_formed_only && expected.is_word(),
                };
                valid && child(arg, expected, false)
            }
            CicExpr::BinOp { op, lhs, rhs } => {
                let ty = self.operand_ty(op, lhs, rhs, expected);
                let result_ty = if op.returns_bool() { CicTy::Bool } else { ty };
                if expected != result_ty {
                    return false;
                }
                // Equality modulo 2^w survives unsigned addition and multiplication.
                // Comparisons, division and branch conditions need exact operands.
                let numeric = ty.is_word() || ty == CicTy::Nat;
                let supported = match op {
                    CicBinOp::Add | CicBinOp::Mul => match ty {
                        CicTy::Uint(w) if !well_formed_only && mode != RefinementMode::Modular => {
                            let a = self.unsigned_bound(lhs, w, mode);
                            let b = self.unsigned_bound(rhs, w, mode);
                            let value = if op == CicBinOp::Add {
                                a.checked_add(b)
                            } else {
                                a.checked_mul(b)
                            };
                            value.is_some_and(|n| n <= mask_u64(w))
                        }
                        CicTy::Uint(_) => true,
                        CicTy::Nat => well_formed_only || mode == RefinementMode::Contract,
                        CicTy::Int(_) => well_formed_only,
                        CicTy::Bool | CicTy::Unit => false,
                    },
                    CicBinOp::Sub => (ty == CicTy::Nat && mode == RefinementMode::Contract)
                        || (numeric && well_formed_only),
                    CicBinOp::Shl | CicBinOp::Shr => numeric && well_formed_only,
                    CicBinOp::Div | CicBinOp::Rem => numeric && (well_formed_only
                        || (ty.is_unsigned() && self.positive_divisor(rhs, ty))),
                    CicBinOp::And | CicBinOp::Or | CicBinOp::Implies => ty.is_bool(),
                    CicBinOp::BitAnd | CicBinOp::BitOr | CicBinOp::BitXor
                    | CicBinOp::Eq | CicBinOp::Ne | CicBinOp::Lt | CicBinOp::Le
                    | CicBinOp::Gt | CicBinOp::Ge => ty != CicTy::Unit
                        && (well_formed_only || !ty.is_signed()),
                };
                let modulo = matches!(op, CicBinOp::Add | CicBinOp::Mul);
                supported && child(lhs, ty, modulo) && child(rhs, ty, modulo)
            }
            CicExpr::Result => mode == RefinementMode::Contract && expected == self.ret_ty,
            CicExpr::Trap | CicExpr::Ub => false,
        };
        if ok {
            let Some(slot) = memo.get_mut(idx(id.0)) else { return false };
            *slot = Some(CheckedExpr { expected, mode, depth, cost: start - *steps });
        }
        ok
    }
}

/// Concrete runtime value produced by [`eval_fn`] and [`eval_expr`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EvalVal {
    Bool(bool),
    Int(i128),
    Uint(u64),
    Unit,
    Trap,
    Ub,
}

impl fmt::Display for EvalVal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Bool(b) => write!(f, "{b}"),
            Self::Int(n) => write!(f, "{n}"),
            Self::Uint(n) => write!(f, "{n}"),
            Self::Unit => write!(f, "()"),
            Self::Trap => write!(f, "trap"),
            Self::Ub => write!(f, "ub"),
        }
    }
}

/// Concrete counterexample witnessing that a theorem, contract, or refinement fails.
#[derive(Debug)]
pub struct Counterexample<'a> {
    pub inputs: Guarded<'a, Vec<EvalVal>>,
    pub output: EvalVal,
    pub reason: Guarded<'a, String>,
}

// =================================================================================================
// Machine-Width Arithmetic Helpers
// =================================================================================================

#[inline]
pub(crate) const fn mask_u64(width: u8) -> u64 {
    if width == 0 {
        0
    } else if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

#[inline]
pub(crate) const fn min_signed(width: u8) -> i128 {
    if width == 0 {
        0
    } else if width >= 128 {
        i128::MIN
    } else {
        -(1i128 << (width - 1))
    }
}

#[inline]
pub(crate) const fn max_signed(width: u8) -> i128 {
    if width == 0 {
        0
    } else if width >= 128 {
        i128::MAX
    } else {
        (1i128 << (width - 1)) - 1
    }
}

#[inline]
pub(crate) const fn wrap_signed(val: i128, width: u8) -> i128 {
    if width == 0 {
        0
    } else if width >= 128 {
        val
    } else {
        let shift = 128 - blaze_int::Cast::<u8, u32>::widen(width);
        val.wrapping_shl(shift).wrapping_shr(shift)
    }
}

#[inline]
const fn low_u64_of_i128(val: i128) -> u64 {
    let b = val.to_le_bytes();
    u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]])
}

// =================================================================================================
// Concrete Evaluator
// =================================================================================================

/// Evaluate `func.body` on concrete parameter values `args`.
pub fn eval_fn(func: &CicFn<'_>, args: &[EvalVal]) -> EvalVal {
    eval_expr(func, func.body, args, None)
}

/// Evaluate expression `id` inside `func` under concrete parameter values `args`
/// and optional postcondition `ret_val` (for [`CicExpr::Result`]).
pub fn eval_expr(
    func: &CicFn<'_>,
    id: CicExprId,
    args: &[EvalVal],
    ret_val: Option<EvalVal>,
) -> EvalVal {
    let mut incomplete = false;
    let mut steps = MAX_EXPR_STEPS;
    let expected = if id == func.body { func.ret_ty } else { func.infer_expr_ty(id) };
    eval_expr_rec(func, id, args, ret_val, expected, 0, &mut incomplete, &mut steps)
}

fn eval_expr_checked(
    func: &CicFn<'_>,
    id: CicExprId,
    args: &[EvalVal],
    ret_val: Option<EvalVal>,
) -> Option<EvalVal> {
    let mut incomplete = false;
    let mut steps = MAX_EXPR_STEPS;
    let expected = if id == func.body { func.ret_ty } else { func.infer_expr_ty(id) };
    let val = eval_expr_rec(func, id, args, ret_val, expected, 0, &mut incomplete, &mut steps);
    if incomplete { None } else { Some(val) }
}

pub(crate) fn eval_fn_checked(func: &CicFn<'_>, args: &[EvalVal]) -> Option<EvalVal> {
    eval_expr_checked(func, func.body, args, None)
}

fn eval_expr_rec(
    func: &CicFn<'_>,
    id: CicExprId,
    args: &[EvalVal],
    ret_val: Option<EvalVal>,
    expected: CicTy,
    depth: u32,
    incomplete: &mut bool,
    steps: &mut usize,
) -> EvalVal {
    if depth > MAX_EVAL_DEPTH || *steps == 0 {
        // A resource limit is not an observed program trap.
        *incomplete = true;
        return EvalVal::Trap;
    }
    *steps -= 1;
    let Some(expr) = func.expr(id) else {
        *incomplete = true;
        return EvalVal::Trap;
    };
    let mut child = |arg, ty, ovf: &mut bool| {
        eval_expr_rec(func, arg, args, ret_val, ty, depth + 1, ovf, steps)
    };
    match expr {
        CicExpr::Param(p) => args.get(idx(p)).copied().unwrap_or(EvalVal::Trap),
        CicExpr::Result => ret_val.unwrap_or(EvalVal::Trap),
        CicExpr::BoolLit(b) => EvalVal::Bool(b),
        CicExpr::IntLit(n) => EvalVal::Int(n),
        CicExpr::UintLit(n) => EvalVal::Uint(n),
        CicExpr::Trap => EvalVal::Trap,
        CicExpr::Ub => EvalVal::Ub,
        CicExpr::Select { cond, then_val, else_val } => {
            match child(cond, CicTy::Bool, incomplete) {
                EvalVal::Bool(true) => child(then_val, expected, incomplete),
                EvalVal::Bool(false) => child(else_val, expected, incomplete),
                EvalVal::Ub => EvalVal::Ub,
                EvalVal::Int(_) | EvalVal::Uint(_) | EvalVal::Unit | EvalVal::Trap => EvalVal::Trap,
            }
        }
        CicExpr::UnOp { op, arg } => {
            eval_unop(op, child(arg, expected, incomplete), expected)
        }
        CicExpr::BinOp { op, lhs, rhs } => {
            // Short-circuiting boolean connectives.
            match op {
                CicBinOp::And => {
                    return match child(lhs, CicTy::Bool, incomplete) {
                        EvalVal::Bool(false) => EvalVal::Bool(false),
                        EvalVal::Bool(true) => child(rhs, CicTy::Bool, incomplete),
                        EvalVal::Ub => EvalVal::Ub,
                        EvalVal::Int(_) | EvalVal::Uint(_) | EvalVal::Unit | EvalVal::Trap => EvalVal::Trap,
                    };
                }
                CicBinOp::Or => {
                    return match child(lhs, CicTy::Bool, incomplete) {
                        EvalVal::Bool(true) => EvalVal::Bool(true),
                        EvalVal::Bool(false) => child(rhs, CicTy::Bool, incomplete),
                        EvalVal::Ub => EvalVal::Ub,
                        EvalVal::Int(_) | EvalVal::Uint(_) | EvalVal::Unit | EvalVal::Trap => EvalVal::Trap,
                    };
                }
                CicBinOp::Implies => {
                    return match child(lhs, CicTy::Bool, incomplete) {
                        EvalVal::Bool(false) => EvalVal::Bool(true),
                        EvalVal::Bool(true) => child(rhs, CicTy::Bool, incomplete),
                        EvalVal::Ub => EvalVal::Ub,
                        EvalVal::Int(_) | EvalVal::Uint(_) | EvalVal::Unit | EvalVal::Trap => EvalVal::Trap,
                    };
                }
                CicBinOp::Add | CicBinOp::Sub | CicBinOp::Mul | CicBinOp::Div | CicBinOp::Rem
                | CicBinOp::BitAnd | CicBinOp::BitOr | CicBinOp::BitXor | CicBinOp::Shl | CicBinOp::Shr
                | CicBinOp::Eq | CicBinOp::Ne | CicBinOp::Lt | CicBinOp::Le | CicBinOp::Gt | CicBinOp::Ge => {}
            }

            let op_ty = func.operand_ty(op, lhs, rhs, expected);
            let lv = child(lhs, op_ty, incomplete);
            if matches!(lv, EvalVal::Ub | EvalVal::Trap) {
                return lv;
            }
            let rv = child(rhs, op_ty, incomplete);
            if matches!(rv, EvalVal::Ub | EvalVal::Trap) {
                return rv;
            }
            eval_binop_checked(op, lv, rv, op_ty, incomplete)
        }
    }
}

fn eval_unop(op: CicUnOp, v: EvalVal, ty: CicTy) -> EvalVal {
    if matches!(v, EvalVal::Trap | EvalVal::Ub) {
        return v;
    }
    match op {
        CicUnOp::Not => match v {
            EvalVal::Bool(b) => EvalVal::Bool(!b),
            EvalVal::Int(_) | EvalVal::Uint(_) | EvalVal::Unit | EvalVal::Trap | EvalVal::Ub => EvalVal::Trap,
        },
        CicUnOp::Neg => match (ty, v) {
            (CicTy::Int(w), EvalVal::Int(n)) => EvalVal::Int(wrap_signed(n.wrapping_neg(), w)),
            (CicTy::Uint(w), EvalVal::Uint(n)) => {
                EvalVal::Uint(0u64.wrapping_sub(n) & mask_u64(w))
            }
            (CicTy::Nat, EvalVal::Uint(_)) => EvalVal::Uint(0),
            (_, EvalVal::Int(n)) => EvalVal::Int(n.wrapping_neg()),
            (_, EvalVal::Uint(n)) => EvalVal::Uint(0u64.wrapping_sub(n)),
            (_, EvalVal::Bool(_) | EvalVal::Unit | EvalVal::Trap | EvalVal::Ub) => EvalVal::Trap,
        },
        CicUnOp::BitNot => match (ty, v) {
            (CicTy::Bool, EvalVal::Bool(b)) => EvalVal::Bool(!b),
            (CicTy::Int(w), EvalVal::Int(n)) => EvalVal::Int(wrap_signed(!n, w)),
            (CicTy::Uint(w), EvalVal::Uint(n)) => EvalVal::Uint((!n) & mask_u64(w)),
            (_, EvalVal::Int(n)) => EvalVal::Int(!n),
            (_, EvalVal::Uint(n)) => EvalVal::Uint(!n),
            (_, EvalVal::Bool(_) | EvalVal::Unit | EvalVal::Trap | EvalVal::Ub) => EvalVal::Trap,
        },
    }
}

fn coerce_to_uint(v: EvalVal, width: u8) -> Option<u64> {
    let m = mask_u64(width);
    match v {
        EvalVal::Uint(u) => Some(u & m),
        EvalVal::Int(i) => Some(low_u64_of_i128(i) & m),
        EvalVal::Bool(_) | EvalVal::Unit | EvalVal::Trap | EvalVal::Ub => None,
    }
}

fn coerce_to_nat(v: EvalVal) -> Option<u64> {
    match v {
        EvalVal::Uint(u) => Some(u),
        EvalVal::Int(i) => {
            if i <= 0 {
                Some(0)
            } else {
                Some(u64::try_from(i).unwrap_or(u64::MAX))
            }
        }
        EvalVal::Bool(_) | EvalVal::Unit | EvalVal::Trap | EvalVal::Ub => None,
    }
}

fn coerce_to_int(v: EvalVal, width: u8) -> Option<i128> {
    match v {
        EvalVal::Int(i) => Some(wrap_signed(i, width)),
        EvalVal::Uint(u) => Some(wrap_signed(i128::from(u), width)),
        EvalVal::Bool(_) | EvalVal::Unit | EvalVal::Trap | EvalVal::Ub => None,
    }
}

#[cfg(test)]
fn eval_binop(op: CicBinOp, lv: EvalVal, rv: EvalVal, op_ty: CicTy) -> EvalVal {
    let mut nat_overflow = false;
    eval_binop_checked(op, lv, rv, op_ty, &mut nat_overflow)
}

fn eval_binop_checked(
    op: CicBinOp,
    lv: EvalVal,
    rv: EvalVal,
    op_ty: CicTy,
    nat_overflow: &mut bool,
) -> EvalVal {
    // Boolean equality/inequality/comparisons.
    if let (EvalVal::Bool(a), EvalVal::Bool(b)) = (lv, rv) {
        return match op {
            CicBinOp::Eq => EvalVal::Bool(a == b),
            CicBinOp::Ne => EvalVal::Bool(a != b),
            CicBinOp::Lt => EvalVal::Bool(!a && b),
            CicBinOp::Le => EvalVal::Bool(!a || b),
            CicBinOp::Gt => EvalVal::Bool(a && !b),
            CicBinOp::Ge => EvalVal::Bool(a || !b),
            CicBinOp::BitAnd | CicBinOp::And => EvalVal::Bool(a && b),
            CicBinOp::BitOr | CicBinOp::Or => EvalVal::Bool(a || b),
            CicBinOp::BitXor => EvalVal::Bool(a ^ b),
            CicBinOp::Implies => EvalVal::Bool(!a || b),
            CicBinOp::Add | CicBinOp::Sub | CicBinOp::Mul | CicBinOp::Div | CicBinOp::Rem
            | CicBinOp::Shl | CicBinOp::Shr => EvalVal::Trap,
        };
    }

    if let (EvalVal::Unit, EvalVal::Unit) = (lv, rv) {
        return match op {
            CicBinOp::Eq | CicBinOp::Le | CicBinOp::Ge => EvalVal::Bool(true),
            CicBinOp::Ne | CicBinOp::Lt | CicBinOp::Gt => EvalVal::Bool(false),
            CicBinOp::Add | CicBinOp::Sub | CicBinOp::Mul | CicBinOp::Div | CicBinOp::Rem
            | CicBinOp::BitAnd | CicBinOp::BitOr | CicBinOp::BitXor | CicBinOp::Shl | CicBinOp::Shr
            | CicBinOp::And | CicBinOp::Or | CicBinOp::Implies => EvalVal::Trap,
        };
    }

    match op_ty {
        CicTy::Uint(w) if w == 0 || w > 64 => EvalVal::Trap,
        CicTy::Int(w) if w == 0 || w > 128 => EvalVal::Trap,
        CicTy::Nat => {
            let (Some(a), Some(b)) = (coerce_to_nat(lv), coerce_to_nat(rv)) else {
                return EvalVal::Trap;
            };
            match op {
                CicBinOp::Add => match a.checked_add(b) {
                    Some(v) => EvalVal::Uint(v),
                    None => {
                        *nat_overflow = true;
                        EvalVal::Uint(u64::MAX)
                    }
                },
                CicBinOp::Sub => EvalVal::Uint(a.saturating_sub(b)),
                CicBinOp::Mul => match a.checked_mul(b) {
                    Some(v) => EvalVal::Uint(v),
                    None => {
                        *nat_overflow = true;
                        EvalVal::Uint(u64::MAX)
                    }
                },
                CicBinOp::Div => {
                    if b == 0 {
                        EvalVal::Trap
                    } else {
                        EvalVal::Uint(a / b)
                    }
                }
                CicBinOp::Rem => {
                    if b == 0 {
                        EvalVal::Trap
                    } else {
                        EvalVal::Uint(a % b)
                    }
                }
                CicBinOp::BitAnd => EvalVal::Uint(a & b),
                CicBinOp::BitOr => EvalVal::Uint(a | b),
                CicBinOp::BitXor => EvalVal::Uint(a ^ b),
                CicBinOp::Shl => {
                    if b >= 64 {
                        if a != 0 {
                            *nat_overflow = true;
                        }
                        EvalVal::Uint(0)
                    } else {
                        if a != 0 && u64::from(a.leading_zeros()) < b {
                            *nat_overflow = true;
                        }
                        EvalVal::Uint(a << b)
                    }
                }
                CicBinOp::Shr => {
                    if b >= 64 {
                        EvalVal::Uint(0)
                    } else {
                        EvalVal::Uint(a >> b)
                    }
                }
                CicBinOp::Eq => EvalVal::Bool(a == b),
                CicBinOp::Ne => EvalVal::Bool(a != b),
                CicBinOp::Lt => EvalVal::Bool(a < b),
                CicBinOp::Le => EvalVal::Bool(a <= b),
                CicBinOp::Gt => EvalVal::Bool(a > b),
                CicBinOp::Ge => EvalVal::Bool(a >= b),
                CicBinOp::And | CicBinOp::Or | CicBinOp::Implies => EvalVal::Trap,
            }
        }
        CicTy::Uint(w) => {
            let (Some(a), Some(b)) = (coerce_to_uint(lv, w), coerce_to_uint(rv, w)) else {
                return EvalVal::Trap;
            };
            let m = mask_u64(w);
            match op {
                CicBinOp::Add => EvalVal::Uint(a.wrapping_add(b) & m),
                CicBinOp::Sub => EvalVal::Uint(a.wrapping_sub(b) & m),
                CicBinOp::Mul => EvalVal::Uint(a.wrapping_mul(b) & m),
                CicBinOp::Div => {
                    if b == 0 {
                        EvalVal::Trap
                    } else {
                        EvalVal::Uint((a / b) & m)
                    }
                }
                CicBinOp::Rem => {
                    if b == 0 {
                        EvalVal::Trap
                    } else {
                        EvalVal::Uint((a % b) & m)
                    }
                }
                CicBinOp::BitAnd => EvalVal::Uint((a & b) & m),
                CicBinOp::BitOr => EvalVal::Uint((a | b) & m),
                CicBinOp::BitXor => EvalVal::Uint((a ^ b) & m),
                CicBinOp::Shl => {
                    if b >= u64::from(w) {
                        EvalVal::Uint(0)
                    } else {
                        EvalVal::Uint((a << b) & m)
                    }
                }
                CicBinOp::Shr => {
                    if b >= u64::from(w) {
                        EvalVal::Uint(0)
                    } else {
                        EvalVal::Uint((a >> b) & m)
                    }
                }
                CicBinOp::Eq => EvalVal::Bool(a == b),
                CicBinOp::Ne => EvalVal::Bool(a != b),
                CicBinOp::Lt => EvalVal::Bool(a < b),
                CicBinOp::Le => EvalVal::Bool(a <= b),
                CicBinOp::Gt => EvalVal::Bool(a > b),
                CicBinOp::Ge => EvalVal::Bool(a >= b),
                CicBinOp::And | CicBinOp::Or | CicBinOp::Implies => EvalVal::Trap,
            }
        }
        CicTy::Int(w) => {
            let (Some(a), Some(b)) = (coerce_to_int(lv, w), coerce_to_int(rv, w)) else {
                return EvalVal::Trap;
            };
            match op {
                CicBinOp::Add => EvalVal::Int(wrap_signed(a.wrapping_add(b), w)),
                CicBinOp::Sub => EvalVal::Int(wrap_signed(a.wrapping_sub(b), w)),
                CicBinOp::Mul => EvalVal::Int(wrap_signed(a.wrapping_mul(b), w)),
                CicBinOp::Div => {
                    if b == 0 || (a == min_signed(w) && b == -1) {
                        EvalVal::Trap
                    } else {
                        EvalVal::Int(wrap_signed(a / b, w))
                    }
                }
                CicBinOp::Rem => {
                    if b == 0 {
                        EvalVal::Trap
                    } else {
                        // Only division traps on MIN / -1. Its remainder is zero.
                        EvalVal::Int(a.wrapping_rem(b))
                    }
                }
                CicBinOp::BitAnd => EvalVal::Int(wrap_signed(a & b, w)),
                CicBinOp::BitOr => EvalVal::Int(wrap_signed(a | b, w)),
                CicBinOp::BitXor => EvalVal::Int(wrap_signed(a ^ b, w)),
                CicBinOp::Shl if b < 0 || b >= i128::from(w) => EvalVal::Int(0),
                CicBinOp::Shl => {
                    let sh = u32::try_from(b).unwrap_or(0);
                    EvalVal::Int(wrap_signed(a.wrapping_shl(sh), w))
                }
                CicBinOp::Shr if b < 0 || b >= i128::from(w) => {
                    EvalVal::Int(if a < 0 { -1 } else { 0 })
                }
                CicBinOp::Shr => {
                    let sh = u32::try_from(b).unwrap_or(0);
                    EvalVal::Int(a.wrapping_shr(sh))
                }
                CicBinOp::Eq => EvalVal::Bool(a == b),
                CicBinOp::Ne => EvalVal::Bool(a != b),
                CicBinOp::Lt => EvalVal::Bool(a < b),
                CicBinOp::Le => EvalVal::Bool(a <= b),
                CicBinOp::Gt => EvalVal::Bool(a > b),
                CicBinOp::Ge => EvalVal::Bool(a >= b),
                CicBinOp::And | CicBinOp::Or | CicBinOp::Implies => EvalVal::Trap,
            }
        }
        CicTy::Bool | CicTy::Unit => EvalVal::Trap,
    }
}

// =================================================================================================
// Deterministic SplitMix64 & SMT Corner-Case Generator
// =================================================================================================

/// Harvest integer constants appearing anywhere in `funcs` so corner-case generation
/// automatically hits boundaries (`k - 1`, `k`, `k + 1`).
fn harvest_literals<'a>(funcs: &[&CicFn<'_>]) -> Guarded<'a, Vec<i128>> using alloc: Alloc<'a> {
    let mut out = guard(Vec::new(), alloc);
    for func in funcs {
        for &e in func.exprs.as_slice() {
            let n = match e {
                CicExpr::IntLit(n) => n,
                CicExpr::UintLit(n) => i128::from(n),
                CicExpr::Param(_) | CicExpr::Result | CicExpr::BoolLit(_) | CicExpr::UnOp { .. }
                | CicExpr::BinOp { .. } | CicExpr::Select { .. } | CicExpr::Trap | CicExpr::Ub => continue,
            };
            if out.len() < 64 && !out.as_slice().contains(&n) {
                out.get_mut().push(n);
            }
        }
    }
    out
}

fn push_unique_val(out: &mut Vec<EvalVal>, v: EvalVal) using alloc: Alloc<'_> {
    if !out.as_slice().contains(&v) {
        out.push(v);
    }
}

fn small_domain_size(ty: CicTy) -> Option<u64> {
    match ty {
        CicTy::Unit => Some(1),
        CicTy::Bool => Some(2),
        CicTy::Uint(w) | CicTy::Int(w) if w <= 8 => Some(1u64 << w),
        CicTy::Int(_) | CicTy::Uint(_) | CicTy::Nat => None,
    }
}

fn small_domain_val(ty: CicTy, index: u64) -> EvalVal {
    match ty {
        CicTy::Unit => EvalVal::Unit,
        CicTy::Bool => EvalVal::Bool((index & 1) != 0),
        CicTy::Uint(w) => EvalVal::Uint(index & mask_u64(w)),
        CicTy::Int(w) => {
            let raw = i128::from(index);
            EvalVal::Int(wrap_signed(min_signed(w).wrapping_add(raw), w))
        }
        CicTy::Nat => EvalVal::Uint(index),
    }
}

fn corner_values_for_ty<'a>(
    ty: CicTy,
    literals: &[i128],
) -> Guarded<'a, Vec<EvalVal>> using alloc: Alloc<'a> {
    let mut storage = guard(Vec::new(), alloc);
    let vals = storage.get_mut();
    match ty {
        CicTy::Unit => {
            vals.push(EvalVal::Unit);
        }
        CicTy::Bool => {
            vals.push(EvalVal::Bool(false));
            vals.push(EvalVal::Bool(true));
        }
        CicTy::Nat => {
            for v in [
                0u64, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 31, 32, 63, 64, 100, 127,
                128, 255, 256, 1_000, 65_535, 1_000_000,
            ] {
                push_unique_val(vals, EvalVal::Uint(v));
            }
            for &lit in literals {
                for delta in [-1i128, 0, 1] {
                    let c = lit.saturating_add(delta);
                    if c >= 0 && c <= i128::from(1u64 << 30) {
                        let u = u64::try_from(c).unwrap_or(0);
                        push_unique_val(vals, EvalVal::Uint(u));
                    }
                }
            }
        }
        CicTy::Uint(w) => {
            let m = mask_u64(w);
            let half = m >> 1;
            let base = [
                0u64,
                1,
                2,
                3,
                4,
                5,
                7,
                8,
                9,
                10,
                15,
                16,
                31,
                32,
                63,
                64,
                127,
                128,
                255,
                m,
                m.saturating_sub(1),
                m.saturating_sub(2),
                half,
                half.saturating_add(1),
                0x5555_5555_5555_5555u64 & m,
                0xAAAA_AAAA_AAAA_AAAAu64 & m,
            ];
            for v in base {
                push_unique_val(vals, EvalVal::Uint(v & m));
            }
            for shift in 0..w.min(64) {
                let p = (1u64 << shift) & m;
                push_unique_val(vals, EvalVal::Uint(p));
                push_unique_val(vals, EvalVal::Uint(p.wrapping_sub(1) & m));
            }
            for &lit in literals {
                for delta in [-1i128, 0, 1] {
                    let u = low_u64_of_i128(lit.wrapping_add(delta)) & m;
                    push_unique_val(vals, EvalVal::Uint(u));
                }
            }
        }
        CicTy::Int(w) => {
            let min = min_signed(w);
            let max = max_signed(w);
            let base = [
                0i128,
                1,
                2,
                // Keep MIN and -1 inside the 16-by-16 binary corner grid.
                min,
                -1,
                3,
                4,
                5,
                7,
                8,
                9,
                10,
                15,
                16,
                -2,
                -3,
                -4,
                -7,
                -8,
                -10,
                min.saturating_add(1),
                max,
                max.saturating_sub(1),
                min / 2,
                max / 2,
                wrap_signed(0x5555_5555_5555_5555i128, w),
                wrap_signed(0x2AAA_AAAA_AAAA_AAAAi128, w),
            ];
            for v in base {
                push_unique_val(vals, EvalVal::Int(wrap_signed(v, w)));
            }
            for shift in 0..w.saturating_sub(1).min(63) {
                let p = 1i128 << shift;
                push_unique_val(vals, EvalVal::Int(wrap_signed(p, w)));
                push_unique_val(vals, EvalVal::Int(wrap_signed(-p, w)));
            }
            for &lit in literals {
                for delta in [-1i128, 0, 1] {
                    let c = wrap_signed(lit.wrapping_add(delta), w);
                    push_unique_val(vals, EvalVal::Int(c));
                }
            }
        }
    }
    storage
}

fn sample_val(ty: CicTy, rng: &mut u64, corners: &[EvalVal], draw_idx: u32) -> EvalVal {
    // 25% pick a corner value, 25% pick a small-magnitude value, 50% full range.
    let mode = draw_idx & 3;
    if mode == 0 && !corners.is_empty() {
        let len_u64: u64 = corners.len().widen_to();
        let pick = splitmix64(rng) % len_u64;
        if let Ok(i) = usize::try_from(pick) {
            if let Some(&corner) = corners.get(i) {
                return corner;
            }
        }
    }
    let r = splitmix64(rng);
    match ty {
        CicTy::Unit => EvalVal::Unit,
        CicTy::Bool => EvalVal::Bool((r & 1) != 0),
        CicTy::Nat => {
            if mode == 1 {
                EvalVal::Uint(r & 63)
            } else {
                EvalVal::Uint(r & ((1u64 << 28) - 1))
            }
        }
        CicTy::Uint(w) => {
            let m = mask_u64(w);
            if mode == 1 {
                EvalVal::Uint((r & 63) & m)
            } else {
                EvalVal::Uint(r & m)
            }
        }
        CicTy::Int(w) => {
            if mode == 1 {
                let small = i128::from(r & 63) - 32;
                EvalVal::Int(wrap_signed(small, w))
            } else {
                EvalVal::Int(wrap_signed(i128::from(i64::from_ne_bytes(r.to_ne_bytes())), w))
            }
        }
    }
}

/// Iterate deterministic test inputs for `params`:
/// 1. Exhaustive enumeration when the full Cartesian domain has `<= MAX_EXHAUSTIVE_DOMAIN` tuples.
/// 2. Otherwise: corner-case sweeps + small corner grid + `samples` seeded SplitMix64 draws.
/// Stops immediately when `visitor` returns `Some(T)`.
fn visit_test_inputs<T>(
    params: &[CicParam<'_>],
    literals: &[i128],
    samples: u32,
    seed: u64,
    mut visitor: impl FnMut(&[EvalVal]) -> Option<T>,
) -> Option<T> using alloc: Alloc<'_> {
    let arity = params.len();
    if arity == 0 {
        return visitor(&[]);
    }

    // 1. Check for small exhaustive Cartesian domain.
    let mut total: Option<u64> = Some(1);
    let mut size_storage = guard(Vec::with_capacity(arity), alloc);
    let sizes = size_storage.get_mut();
    for p in params {
        if let Some(sz) = small_domain_size(p.ty) {
            sizes.push(sz);
            total = total.and_then(|acc| acc.checked_mul(sz));
        } else {
            total = None;
            break;
        }
    }
    if let Some(total_count) = total.filter(|&n| n <= MAX_EXHAUSTIVE_DOMAIN) {
        let mut tuple_storage = guard(Vec::from_elem(EvalVal::Unit, arity), alloc);
        let tuple = tuple_storage.get_mut();
        for combo in 0..total_count {
            let mut rem = combo;
            for ((slot, param), &sz) in tuple.as_mut_slice().iter_mut().zip(params).zip(sizes.as_slice()) {
                let d = rem % sz;
                rem /= sz;
                *slot = small_domain_val(param.ty, d);
            }
            if let Some(hit) = visitor(tuple.as_slice()) {
                return Some(hit);
            }
        }
        return None;
    }

    // 2. Corner-case tables per parameter.
    let mut corner_storage = guard(Vec::with_capacity(arity), alloc);
    let corners = corner_storage.get_mut();
    let mut max_corners = 0usize;
    for p in params {
        let c = corner_values_for_ty(p.ty, literals);
        max_corners = max_corners.max(c.len());
        corners.push(c);
    }

    let mut tuple_storage = guard(Vec::with_capacity(arity), alloc);
    let tuple = tuple_storage.get_mut();
    for table in corners.as_slice() {
        tuple.push(*table.as_slice().first()?);
    }

    // 2a. Diagonal sweep over corners (hits equal-arg cases like `x == y`).
    for k in 0..max_corners {
        for (slot, table) in tuple.as_mut_slice().iter_mut().zip(corners.as_slice()) {
            let c = table.as_slice();
            *slot = *c.get(k % c.len())?;
        }
        if let Some(hit) = visitor(tuple.as_slice()) {
            return Some(hit);
        }
    }

    // 2b. Single-parameter sweeps holding other parameters at corners[0], [1], [2].
    for base_idx in 0..3usize {
        for (active, active_table) in corners.as_slice().iter().enumerate() {
            for (slot, table) in tuple.as_mut_slice().iter_mut().zip(corners.as_slice()) {
                let c = table.as_slice();
                *slot = *c.get(base_idx % c.len())?;
            }
            for &v in active_table.as_slice() {
                *tuple.as_mut_slice().get_mut(active)? = v;
                if let Some(hit) = visitor(tuple.as_slice()) {
                    return Some(hit);
                }
            }
        }
    }

    // 2c. Pairwise Cartesian grid for 2-arg functions over first 16 corners (<= 256 cases).
    if let [first, second] = corners.as_slice() {
        for &v0 in first.as_slice().iter().take(16) {
            for &v1 in second.as_slice().iter().take(16) {
                if let Some(hit) = visitor(&[v0, v1]) {
                    return Some(hit);
                }
            }
        }
    }

    // 3. Deterministic SplitMix64 random sampling.
    let mut rng = seed ^ 0xA24B_AED4_963E_E407;
    let draw_count = samples.max(64);
    for draw in 0..draw_count {
        for ((slot, param), table) in tuple.as_mut_slice().iter_mut().zip(params).zip(corners.as_slice()) {
            *slot = sample_val(param.ty, &mut rng, table.as_slice(), draw);
        }
        if let Some(hit) = visitor(tuple.as_slice()) {
            return Some(hit);
        }
    }

    None
}

pub(crate) fn requires_hold(func: &CicFn<'_>, args: &[EvalVal]) -> bool {
    for &req in func.requires.as_slice() {
        if eval_expr_checked(func, req, args, None) != Some(EvalVal::Bool(true)) {
            return false;
        }
    }
    true
}

impl<'a> Counterexample<'a> {
    fn new(args: &[EvalVal], output: EvalVal, reason: fmt::Arguments<'_>) -> Self
    using alloc: Alloc<'a>
    {
        Self {
            inputs: guard(Vec::from_slice(args), alloc),
            output,
            reason: format_scratch(alloc, reason),
        }
    }
}

/// Falsifier-first check on a single [`CicFn`].
///
/// - For `is_theorem == true`: returns an immediate [`Counterexample`] if any input
///   satisfying `requires` evaluates `body` to anything other than `Bool(true)`.
/// - For `is_theorem == false`: returns an immediate [`Counterexample`] if any input
///   satisfying `requires` causes `body` to `Trap`/`Ub` or violates any `ensures` clause.
pub fn falsify_fn<'a>(
    func: &CicFn<'a>,
    samples: u32,
    seed: u64,
) -> Option<Counterexample<'a>> using alloc: Alloc<'a> {
    let literals = harvest_literals(&[func]);
    let visit = |args: &[EvalVal]| {
        if !requires_hold(func, args) {
            return None;
        }
        let Some(out) = eval_fn_checked(func, args) else {
            return None;
        };
        if func.is_theorem {
            if out != EvalVal::Bool(true) {
                return Some(with alloc = alloc {
                    Counterexample::new(args, out, format_args!(
                        "theorem `{}` evaluated to {} (expected true)",
                        func.name.as_str(),
                        out
                    ))
                });
            }
        } else {
            if matches!(out, EvalVal::Trap | EvalVal::Ub) {
                return Some(with alloc = alloc {
                    Counterexample::new(args, out, format_args!(
                        "function `{}` evaluated to {} while preconditions held",
                        func.name.as_str(),
                        out
                    ))
                });
            }
            for (i, &ens) in func.ensures.as_slice().iter().enumerate() {
                let Some(ok) = eval_expr_checked(func, ens, args, Some(out)) else {
                    return None;
                };
                if ok != EvalVal::Bool(true) {
                    return Some(with alloc = alloc {
                        Counterexample::new(args, out, format_args!(
                            "function `{}` violated ensures[{}] (got {}, result = {})",
                            func.name.as_str(),
                            i,
                            ok,
                            out
                        ))
                    });
                }
            }
        }
        None
    };
    visit_test_inputs(func.params.as_slice(), literals.as_slice(), samples, seed, visit)
}

/// Falsifier-first check on refinement `after` refines `before` (`Outcome.Refines (after args) (before args)`).
///
/// Any input where `before` does not produce `EvalVal::Ub` and `after` differs from `before`
/// returns an immediate [`Counterexample`].
pub fn falsify_refinement<'a>(
    before: &CicFn<'a>,
    after: &CicFn<'a>,
    samples: u32,
    seed: u64,
) -> Option<Counterexample<'a>> using alloc: Alloc<'a> {
    if before.params.len() != after.params.len() {
        return Some(Counterexample::new(
            &[],
            EvalVal::Trap,
            format_args!(
                "arity mismatch: before has {} params, after has {}",
                before.params.len(),
                after.params.len()
            ),
        ));
    }
    let literals = harvest_literals(&[before, after]);
    let visit = |args: &[EvalVal]| {
        if !requires_hold(before, args) {
            return None;
        }
        let Some(b_val) = eval_fn_checked(before, args) else {
            return None;
        };
        if b_val == EvalVal::Ub {
            // Any outcome refines UB.
            return None;
        }
        let Some(a_val) = eval_fn_checked(after, args) else {
            return None;
        };
        if a_val != b_val {
            return Some(with alloc = alloc {
                Counterexample::new(args, a_val, format_args!(
                    "refinement `{}` -> `{}` failed: before = {}, after = {}",
                    before.name.as_str(),
                    after.name.as_str(),
                    b_val,
                    a_val
                ))
            });
        }
        None
    };
    visit_test_inputs(before.params.as_slice(), literals.as_slice(), samples, seed, visit)
}

/// Verify that at least one concrete input satisfies all `requires` clauses of `func`.
///
/// Returns `true` when preconditions are satisfiable (non-vacuous), and `false` when no
/// tested input satisfies all `requires` (catching unsatisfiable preconditions such as
/// `x > 10 && x < 5`).
pub fn check_vacuity<'a>(
    func: &CicFn<'a>,
    samples: u32,
    seed: u64,
) -> bool using alloc: Alloc<'a> {
    if func.requires.is_empty() {
        return true;
    }
    let literals = harvest_literals(&[func]);
    visit_test_inputs(
        func.params.as_slice(),
        literals.as_slice(),
        samples.max(256),
        seed,
        |args| requires_hold(func, args).then_some(()),
    )
    .is_some()
}

// =================================================================================================
// Adaptive CIC Builders (Over Prelude's NameId Fields + KernelEnv Introspection)
// =================================================================================================

/// Construct a CIC `Nat` constant: uses `Nat.zero` / `Nat.succ` for small numerals (`<= 16`)
/// so pattern matching and recursor iota-reduction fire syntactically, and `Expr::Lit(Nat)` above.
pub(crate) fn cic_nat<'a>(env: &mut KernelEnv<'a>, prelude: &Prelude, n: u64) -> ExprId {
    if n <= 16 {
        let mut cur = env.mk_const(prelude.nat_zero, &[]);
        let succ_c = env.mk_const(prelude.nat_succ, &[]);
        for _ in 0..n {
            cur = env.mk_app(succ_c, cur);
        }
        cur
    } else {
        env.mk_lit_nat(n)
    }
}

/// Construct a CIC `Word` literal from `u64` via `Word.mk`.
pub(crate) fn cic_word_lit<'a>(env: &mut KernelEnv<'a>, prelude: &Prelude, v: u64) -> ExprId {
    let n = cic_nat(env, prelude, v);
    let mk_c = env.mk_const(prelude.word_mk, &[]);
    env.mk_app(mk_c, n)
}

/// Check whether declaration `name` takes a leading type (`Sort _`) parameter.
pub(crate) fn decl_takes_leading_type(env: &KernelEnv<'_>, name: NameId) -> bool {
    let Some(ty) = env.decl_ty(name) else {
        return false;
    };
    matches!(
        env.expr(ty),
        Expr::ForallE { binder_ty, .. } if matches!(env.expr(binder_ty), Expr::Sort(_))
    )
}

/// Apply the type argument, inferring its universe only for polymorphic declarations.
fn apply_type(env: &mut KernelEnv<'_>, name: NameId, ty: ExprId) -> Result<ExprId, KernelError> {
    let head = if env.decl_level_params(name).len() == 1 {
        let u = env.infer_sort(ty)?;
        env.mk_const(name, &[u])
    } else {
        env.mk_const(name, &[])
    };
    Ok(env.mk_app(head, ty))
}

/// Construct `Eq α a b` adapting cleanly to `Eq`'s universe level parameter count (`0` or `1`).
pub(crate) fn cic_eq<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    ty: ExprId,
    lhs: ExprId,
    rhs: ExprId,
) -> Result<ExprId, KernelError> {
    let eq = apply_type(env, prelude.eq, ty)?;
    Ok(env.mk_apps(eq, &[lhs, rhs]))
}

/// Construct `Eq.refl α a` adapting cleanly to `Eq.refl`'s universe level parameter count.
pub(crate) fn cic_eq_refl<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    ty: ExprId,
    a: ExprId,
) -> Result<ExprId, KernelError> {
    let refl = apply_type(env, prelude.eq_refl, ty)?;
    Ok(env.mk_app(refl, a))
}

/// Construct `Eq.rec α a (fun x _ => motive_fn x) minor b h_ab` with zero axioms.
pub(crate) fn cic_eq_subst<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    alpha: ExprId,
    a: ExprId,
    b: ExprId,
    h_ab: ExprId,
    motive_fn: ExprId,
    minor: ExprId,
) -> Result<ExprId, KernelError> {
    let u = env.infer_sort(alpha)?;
    let (x_id, x_fv) = env.try_mk_fresh_fvar(alpha)?;
    let eq_a_x = cic_eq(env, prelude, alpha, a, x_fv)?;
    let m_x_raw = env.mk_app(motive_fn, x_fv);
    let m_x = env.whnf(m_x_raw)?;
    let v = env.infer_sort(m_x)?;

    let (h_id, _) = env.try_mk_fresh_fvar(eq_a_x)?;
    let body_under_h = env.abstract_fvar(m_x, h_id)?;
    let inner_lam = env.mk_lam(eq_a_x, body_under_h);
    let body_under_x = env.abstract_fvar(inner_lam, x_id)?;
    let motive = env.mk_lam(alpha, body_under_x);

    let rec_c = match env.decl_level_params(prelude.eq_rec).len() {
        2 => env.mk_const(prelude.eq_rec, &[v, u]),
        1 => env.mk_const(prelude.eq_rec, &[u]),
        _ => env.mk_const(prelude.eq_rec, &[]),
    };
    Ok(env.mk_apps(rec_c, &[alpha, a, motive, minor, b, h_ab]))
}

/// Construct a pure-CIC proof of `Eq α b a` from `h_ab : Eq α a b`.
pub(crate) fn cic_eq_symm<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    alpha: ExprId,
    a: ExprId,
    b: ExprId,
    h_ab: ExprId,
) -> Result<ExprId, KernelError> {
    let (x_id, x_fv) = env.try_mk_fresh_fvar(alpha)?;
    let eq_x_a = cic_eq(env, prelude, alpha, x_fv, a)?;
    let abs = env.abstract_fvar(eq_x_a, x_id)?;
    let motive_fn = env.mk_lam(alpha, abs);
    let refl_a = cic_eq_refl(env, prelude, alpha, a)?;
    cic_eq_subst(env, prelude, alpha, a, b, h_ab, motive_fn, refl_a)
}

/// Construct a pure-CIC proof of `Eq α a c` from `h_ab : Eq α a b` and `h_bc : Eq α b c`.
pub(crate) fn cic_eq_trans<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    alpha: ExprId,
    a: ExprId,
    b: ExprId,
    c: ExprId,
    h_ab: ExprId,
    h_bc: ExprId,
) -> Result<ExprId, KernelError> {
    let (x_id, x_fv) = env.try_mk_fresh_fvar(alpha)?;
    let eq_a_x = cic_eq(env, prelude, alpha, a, x_fv)?;
    let abs = env.abstract_fvar(eq_a_x, x_id)?;
    let motive_fn = env.mk_lam(alpha, abs);
    cic_eq_subst(env, prelude, alpha, b, c, h_bc, motive_fn, h_ab)
}

/// Construct a pure-CIC proof of `Eq β (f a) (f b)` from `h_ab : Eq α a b`.
pub(crate) fn cic_congr_arg<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    alpha: ExprId,
    f: ExprId,
    a: ExprId,
    b: ExprId,
    h_ab: ExprId,
) -> Result<ExprId, KernelError> {
    let fa = env.mk_app(f, a);
    let beta = env.infer_type(fa)?;
    let (x_id, x_fv) = env.try_mk_fresh_fvar(alpha)?;
    let fx = env.mk_app(f, x_fv);
    let eq_fa_fx = cic_eq(env, prelude, beta, fa, fx)?;
    let abs = env.abstract_fvar(eq_fa_fx, x_id)?;
    let motive_fn = env.mk_lam(alpha, abs);
    let refl_fa = cic_eq_refl(env, prelude, beta, fa)?;
    cic_eq_subst(env, prelude, alpha, a, b, h_ab, motive_fn, refl_fa)
}

/// Construct `@False.rec (fun _ => target_ty) false_proof`.
pub(crate) fn cic_false_elim<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    false_proof: ExprId,
    target_ty: ExprId,
) -> Result<ExprId, KernelError> {
    let v = env.infer_sort(target_ty)?;
    let false_c = env.mk_const(prelude.prop_false, &[]);
    let (fv_id, _) = env.try_mk_fresh_fvar(false_c)?;
    let body = env.abstract_fvar(target_ty, fv_id)?;
    let motive = env.mk_lam(false_c, body);
    let rec_c = match env.decl_level_params(prelude.false_rec).len() {
        1 => env.mk_const(prelude.false_rec, &[v]),
        _ => env.mk_const(prelude.false_rec, &[]),
    };
    Ok(env.mk_apps(rec_c, &[motive, false_proof]))
}

/// Pure-CIC constructor discrimination for `Bool` (`false = true` or `true = false`) and `Nat`
/// (`zero = succ _` or `succ _ = zero`) yielding a closed proof of `False` with zero axioms.
pub(crate) fn cic_ctor_ne_false<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    ty: ExprId,
    lhs: ExprId,
    rhs: ExprId,
    h_eq: ExprId,
) -> Option<ExprId> {
    let lw = env.whnf(lhs).ok()?;
    let rw = env.whnf(rhs).ok()?;

    let prop = env.mk_prop();
    let true_c = env.mk_const(prelude.prop_true, &[]);
    let true_intro = env.mk_const(prelude.true_intro, &[]);
    let false_c = env.mk_const(prelude.prop_false, &[]);
    let type0_lvl: LevelId = env.mk_level_nat(1);

    let bool_ty = env.mk_const(prelude.ty_bool, &[]);
    if env.is_def_eq(ty, bool_ty).unwrap_or(false) {
        let bf = env.mk_const(prelude.bool_false, &[]);
        let bt = env.mk_const(prelude.bool_true, &[]);
        let (is_l_false, is_r_true) = (
            env.is_def_eq(lw, bf).unwrap_or(false),
            env.is_def_eq(rw, bt).unwrap_or(false),
        );
        let (is_l_true, is_r_false) = (
            env.is_def_eq(lw, bt).unwrap_or(false),
            env.is_def_eq(rw, bf).unwrap_or(false),
        );
        if !(is_l_false && is_r_true) && !(is_l_true && is_r_false) {
            return None;
        }
        // Build `motive = fun b : Bool => Bool.rec.{1} (fun _ => Prop) m_false m_true b`
        // where `m_false` is `True` if `lhs == false`, else `False`.
        let Ok((b_id, b_fv)) = env.try_mk_fresh_fvar(bool_ty) else { return None };
        let Ok((m_id, _)) = env.try_mk_fresh_fvar(bool_ty) else { return None };
        let const_prop_abs = env.abstract_fvar(prop, m_id).ok()?;
        let const_prop = env.mk_lam(bool_ty, const_prop_abs);
        let rec_c = match env.decl_level_params(prelude.bool_rec).len() {
            1 => env.mk_const(prelude.bool_rec, &[type0_lvl]),
            _ => env.mk_const(prelude.bool_rec, &[]),
        };
        // Determine constructor order of `Bool` (`false` = ctor 0, `true` = ctor 1).
        let false_is_first = matches!(
            env.decl_kind(prelude.bool_false),
            Some(DeclKind::Ctor { ctor_idx: 0, .. })
        );
        let (minor0, minor1) = if is_l_false {
            if false_is_first { (true_c, false_c) } else { (false_c, true_c) }
        } else if false_is_first {
            (false_c, true_c)
        } else {
            (true_c, false_c)
        };
        let disc_app = env.mk_apps(rec_c, &[const_prop, minor0, minor1, b_fv]);
        let motive_abs = env.abstract_fvar(disc_app, b_id).ok()?;
        let motive_fn = env.mk_lam(bool_ty, motive_abs);
        return cic_eq_subst(env, prelude, bool_ty, lhs, rhs, h_eq, motive_fn, true_intro).ok();
    }

    let nat_ty = env.mk_const(prelude.ty_nat, &[]);
    if env.is_def_eq(ty, nat_ty).unwrap_or(false) {
        let zero_c = env.mk_const(prelude.nat_zero, &[]);
        let is_zero = |env: &mut KernelEnv<'a>, e: ExprId| -> bool {
            env.is_def_eq(e, zero_c).unwrap_or(false)
        };
        let is_succ = |env: &KernelEnv<'a>, e: ExprId| -> bool {
            match env.expr(e) {
                Expr::App(f, _) => {
                    matches!(env.expr(f), Expr::Const { name, .. } if name == prelude.nat_succ)
                }
                Expr::Lit(crate::lean_kernel::Literal::Nat(n)) => n > 0,
                Expr::BVar(_) | Expr::FVar { .. } | Expr::Sort(_) | Expr::Const { .. }
                | Expr::Lam { .. } | Expr::ForallE { .. } | Expr::LetE { .. } | Expr::Proj { .. }
                | Expr::Lit(crate::lean_kernel::Literal::Str(_)) => false,
            }
        };
        let z_eq_s = is_zero(env, lw) && is_succ(env, rw);
        let s_eq_z = is_succ(env, lw) && is_zero(env, rw);
        if !z_eq_s && !s_eq_z {
            return None;
        }
        let Ok((n_id, n_fv)) = env.try_mk_fresh_fvar(nat_ty) else { return None };
        let Ok((m_id, _)) = env.try_mk_fresh_fvar(nat_ty) else { return None };
        let const_prop_abs = env.abstract_fvar(prop, m_id).ok()?;
        let const_prop = env.mk_lam(nat_ty, const_prop_abs);
        let Ok((k_id, _)) = env.try_mk_fresh_fvar(nat_ty) else { return None };
        let Ok((ih_id, _)) = env.try_mk_fresh_fvar(prop) else { return None };
        let (z_branch, s_ret) = if z_eq_s { (true_c, false_c) } else { (false_c, true_c) };
        let s_inner_abs = env.abstract_fvar(s_ret, ih_id).ok()?;
        let s_inner = env.mk_lam(prop, s_inner_abs);
        let s_branch_abs = env.abstract_fvar(s_inner, k_id).ok()?;
        let s_branch = env.mk_lam(nat_ty, s_branch_abs);
        let rec_c = match env.decl_level_params(prelude.nat_rec).len() {
            1 => env.mk_const(prelude.nat_rec, &[type0_lvl]),
            _ => env.mk_const(prelude.nat_rec, &[]),
        };
        let disc_app = env.mk_apps(rec_c, &[const_prop, z_branch, s_branch, n_fv]);
        let motive_abs = env.abstract_fvar(disc_app, n_id).ok()?;
        let motive_fn = env.mk_lam(nat_ty, motive_abs);
        return cic_eq_subst(env, prelude, nat_ty, lhs, rhs, h_eq, motive_fn, true_intro).ok();
    }

    None
}

/// Lift a value `v` to `Word` if `Outcome` is monomorphic over `Word`.
fn lift_to_word_if_needed<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    val_ty: ExprId,
    val: ExprId,
) -> Result<ExprId, KernelError> {
    let word_ty = env.mk_const(prelude.ty_word, &[]);
    if env.is_def_eq(val_ty, word_ty)? {
        return Ok(val);
    }
    let nat_ty = env.mk_const(prelude.ty_nat, &[]);
    if env.is_def_eq(val_ty, nat_ty)? {
        let mk_c = env.mk_const(prelude.word_mk, &[]);
        return Ok(env.mk_app(mk_c, val));
    }
    let bool_ty = env.mk_const(prelude.ty_bool, &[]);
    if env.is_def_eq(val_ty, bool_ty)? {
        let w1 = cic_word_lit(env, prelude, 1);
        let w0 = cic_word_lit(env, prelude, 0);
        return Ok(prelude.mk_app3(env, prelude.word_select, val, w1, w0));
    }
    Err(KernelError::TypeMismatch { expected: word_ty, got: val_ty })
}

/// Construct `Outcome.ok` adapting automatically to polymorphic `Outcome α` vs monomorphic `Outcome`.
pub(crate) fn cic_outcome_ok<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    val_ty: ExprId,
    val: ExprId,
) -> Result<ExprId, KernelError> {
    if decl_takes_leading_type(env, prelude.outcome_ok) {
        let ok = apply_type(env, prelude.outcome_ok, val_ty)?;
        Ok(env.mk_app(ok, val))
    } else {
        let w = lift_to_word_if_needed(env, prelude, val_ty, val)?;
        Ok(prelude.mk_outcome_ok(env, w))
    }
}

fn adaptive_head(
    env: &mut KernelEnv<'_>,
    name: NameId,
    val_ty: ExprId,
) -> Result<ExprId, KernelError> {
    if decl_takes_leading_type(env, name) {
        apply_type(env, name, val_ty)
    } else {
        Ok(env.mk_const(name, &[]))
    }
}

pub(crate) fn cic_outcome_refines<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    val_ty: ExprId,
    after_out: ExprId,
    before_out: ExprId,
) -> Result<ExprId, KernelError> {
    let head = adaptive_head(env, prelude.outcome_refines, val_ty)?;
    Ok(env.mk_apps(head, &[after_out, before_out]))
}

pub(crate) fn cic_refines_refl<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    val_ty: ExprId,
    out: ExprId,
) -> Result<ExprId, KernelError> {
    let head = adaptive_head(env, prelude.refines_refl, val_ty)?;
    Ok(env.mk_apps(head, &[out]))
}

pub(crate) fn cic_refines_ub<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    val_ty: ExprId,
    after_out: ExprId,
) -> Result<ExprId, KernelError> {
    let head = adaptive_head(env, prelude.refines_ub, val_ty)?;
    Ok(env.mk_apps(head, &[after_out]))
}

pub(crate) fn cic_bool_cond<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    branch_ty: ExprId,
    cond: ExprId,
    then_v: ExprId,
    else_v: ExprId,
) -> Result<ExprId, KernelError> {
    let head = adaptive_head(env, prelude.bool_cond, branch_ty)?;
    Ok(env.mk_apps(head, &[cond, then_v, else_v]))
}

// =================================================================================================
// Direct IR -> CIC Lowering (Zero Textual Lean Generation)
// =================================================================================================

/// Return the CIC type expression in `env` corresponding to `ty`.
pub fn lower_ty_to_cic<'a>(env: &mut KernelEnv<'a>, prelude: &Prelude, ty: CicTy) -> ExprId {
    match ty {
        CicTy::Bool => env.mk_const(prelude.ty_bool, &[]),
        CicTy::Nat => env.mk_const(prelude.ty_nat, &[]),
        CicTy::Uint(_) | CicTy::Int(_) => env.mk_const(prelude.ty_word, &[]),
        CicTy::Unit => env.mk_const(prelude.prop_true, &[]),
    }
}

/// Convert a boolean-valued CIC expression `b : Bool` into a CIC `Prop` (`Eq Bool b Bool.true`).
pub fn bool_expr_to_prop<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    bool_expr: ExprId,
) -> Result<ExprId, KernelError> {
    let bool_ty = env.mk_const(prelude.ty_bool, &[]);
    let true_val = prelude.mk_bool(env, true);
    cic_eq(env, prelude, bool_ty, bool_expr, true_val)
}

/// Lower a [`CicExpr`] directly into an in-memory [`KernelEnv`] [`ExprId`] using [`Prelude`].
///
/// Every parameter `Param(i)` maps to `param_fvars[i]`; `Result` maps to `ret_expr`.
/// `Trap` and `Ub` are handled at the outcome layer by [`lower_fn_to_outcome_cic`].
pub fn lower_expr_to_cic<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    func: &CicFn<'_>,
    expr_id: CicExprId,
    param_fvars: &[ExprId],
    ret_expr: Option<ExprId>,
) -> Result<ExprId, KernelError> {
    let expected = if expr_id == func.body { func.ret_ty } else { func.infer_expr_ty(expr_id) };
    let mut steps = MAX_EXPR_STEPS;
    lower_expr_with_expected_ty(env, prelude, func, expr_id, expected, param_fvars, ret_expr, 0, &mut steps)
}

fn lower_expr_with_expected_ty<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    func: &CicFn<'_>,
    expr_id: CicExprId,
    expected: CicTy,
    param_fvars: &[ExprId],
    ret_expr: Option<ExprId>,
    depth: u32,
    steps: &mut usize,
) -> Result<ExprId, KernelError> {
    *steps = steps.checked_sub(1).ok_or(KernelError::FuelExhausted)?;
    if depth > MAX_EVAL_DEPTH {
        return Err(KernelError::DepthExceeded);
    }
    let Some(expr) = func.expr(expr_id) else {
        return Err(KernelError::LooseBVar(expr_id.0));
    };
    let actual = func.infer_expr_ty(expr_id);
    if expected.is_bool() != actual.is_bool() || actual == CicTy::Unit {
        return Err(KernelError::TypeMismatch {
            expected: lower_ty_to_cic(env, prelude, expected),
            got: lower_ty_to_cic(env, prelude, actual),
        });
    }
    match expr {
        CicExpr::Param(i) => {
            if idx(i) >= func.params.len() {
                return Err(KernelError::LooseBVar(i));
            }
            param_fvars.get(idx(i)).copied().ok_or(KernelError::LooseBVar(i))
        }
        CicExpr::Result => ret_expr.ok_or(KernelError::LooseBVar(u32::MAX)),
        CicExpr::BoolLit(b) => Ok(prelude.mk_bool(env, b)),
        CicExpr::IntLit(n) if expected == CicTy::Nat => {
            let u = u64::try_from(n).map_err(|cause| KernelError::NatLiteralOutOfRange { value: n, cause })?;
            Ok(cic_nat(env, prelude, u))
        }
        CicExpr::UintLit(n) if expected == CicTy::Nat => Ok(cic_nat(env, prelude, n)),
        CicExpr::UintLit(n) => Ok(cic_word_lit(env, prelude, n)),
        CicExpr::IntLit(n) => Ok(cic_word_lit(env, prelude, low_u64_of_i128(n))),
        CicExpr::Trap | CicExpr::Ub => Err(KernelError::TypeMismatch {
            expected: lower_ty_to_cic(env, prelude, func.ret_ty),
            got: env.mk_const(prelude.ty_outcome, &[]),
        }),
        CicExpr::UnOp { op, arg } => {
            let arg_ty = expected;
            if op == CicUnOp::Neg || !arg_ty.is_bool() {
                return Err(KernelError::TypeMismatch {
                    expected: env.mk_const(prelude.ty_bool, &[]),
                    got: lower_ty_to_cic(env, prelude, arg_ty),
                });
            }
            let a = lower_expr_with_expected_ty(
                env,
                prelude,
                func,
                arg,
                arg_ty,
                param_fvars,
                ret_expr,
                depth + 1,
                steps,
            )?;
            let c = env.mk_const(prelude.bool_not, &[]);
            Ok(env.mk_app(c, a))
        }
        CicExpr::BinOp { op, lhs, rhs } => {
            let pair_ty = func.operand_ty(op, lhs, rhs, expected);
            // Word is an unbounded natural. It has neither signed order
            // nor fixed-width truncation, underflow or sign-filling shifts.
            if (pair_ty.is_signed() && op.is_comparison())
                || (pair_ty.is_word() && matches!(op, CicBinOp::Shl | CicBinOp::Shr | CicBinOp::Sub))
            {
                return Err(KernelError::TypeMismatch {
                    expected: lower_ty_to_cic(env, prelude, pair_ty),
                    got: env.mk_const(prelude.ty_nat, &[]),
                });
            }
            // The prelude only models unsigned division, totalized at zero.
            // Require a divisor that stays positive at the operand width.
            if matches!(op, CicBinOp::Div | CicBinOp::Rem)
                && (!pair_ty.is_unsigned() || !func.positive_divisor(rhs, pair_ty))
            {
                return Err(KernelError::TypeMismatch {
                    expected: lower_ty_to_cic(env, prelude, pair_ty),
                    got: env.mk_const(prelude.ty_outcome, &[]),
                });
            }
            let l = lower_expr_with_expected_ty(
                env,
                prelude,
                func,
                lhs,
                pair_ty,
                param_fvars,
                ret_expr,
                depth + 1,
                steps,
            )?;
            let r = lower_expr_with_expected_ty(
                env,
                prelude,
                func,
                rhs,
                pair_ty,
                param_fvars,
                ret_expr,
                depth + 1,
                steps,
            )?;
            match pair_ty {
                CicTy::Bool => lower_bool_binop(env, prelude, op, l, r),
                CicTy::Nat => lower_nat_binop(env, prelude, op, l, r),
                CicTy::Uint(_) | CicTy::Int(_) | CicTy::Unit => {
                    lower_word_binop(env, prelude, op, l, r)
                }
            }
        }
        CicExpr::Select { cond, then_val, else_val } => {
            let c = lower_expr_with_expected_ty(
                env,
                prelude,
                func,
                cond,
                CicTy::Bool,
                param_fvars,
                ret_expr,
                depth + 1,
                steps,
            )?;
            let branch_ty = expected;
            let t = lower_expr_with_expected_ty(
                env,
                prelude,
                func,
                then_val,
                branch_ty,
                param_fvars,
                ret_expr,
                depth + 1,
                steps,
            )?;
            let e = lower_expr_with_expected_ty(
                env,
                prelude,
                func,
                else_val,
                branch_ty,
                param_fvars,
                ret_expr,
                depth + 1,
                steps,
            )?;
            match branch_ty {
                CicTy::Bool => {
                    let bool_ty = env.mk_const(prelude.ty_bool, &[]);
                    cic_bool_cond(env, prelude, bool_ty, c, t, e)
                }
                CicTy::Nat => {
                    let nat_ty = env.mk_const(prelude.ty_nat, &[]);
                    cic_bool_cond(env, prelude, nat_ty, c, t, e)
                }
                CicTy::Uint(_) | CicTy::Int(_) | CicTy::Unit => {
                    Ok(prelude.mk_app3(env, prelude.word_select, c, t, e))
                }
            }
        }
    }
}

fn lower_bool_binop<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    op: CicBinOp,
    l: ExprId,
    r: ExprId,
) -> Result<ExprId, KernelError> {
    Ok(match op {
        CicBinOp::And | CicBinOp::BitAnd => prelude.mk_app2(env, prelude.bool_and, l, r),
        CicBinOp::Or | CicBinOp::BitOr => prelude.mk_app2(env, prelude.bool_or, l, r),
        CicBinOp::BitXor | CicBinOp::Ne => prelude.mk_app2(env, prelude.bool_xor, l, r),
        CicBinOp::Eq => prelude.mk_app2(env, prelude.bool_beq, l, r),
        CicBinOp::Implies | CicBinOp::Le => {
            let not_c = env.mk_const(prelude.bool_not, &[]);
            let not_l = env.mk_app(not_c, l);
            prelude.mk_app2(env, prelude.bool_or, not_l, r)
        }
        CicBinOp::Lt => {
            let not_c = env.mk_const(prelude.bool_not, &[]);
            let not_l = env.mk_app(not_c, l);
            prelude.mk_app2(env, prelude.bool_and, not_l, r)
        }
        CicBinOp::Gt => {
            let not_c = env.mk_const(prelude.bool_not, &[]);
            let not_r = env.mk_app(not_c, r);
            prelude.mk_app2(env, prelude.bool_and, l, not_r)
        }
        CicBinOp::Ge => {
            let not_c = env.mk_const(prelude.bool_not, &[]);
            let not_r = env.mk_app(not_c, r);
            prelude.mk_app2(env, prelude.bool_or, l, not_r)
        }
        CicBinOp::Add | CicBinOp::Sub | CicBinOp::Mul | CicBinOp::Div | CicBinOp::Rem
        | CicBinOp::Shl | CicBinOp::Shr => return Err(KernelError::TypeMismatch {
            expected: env.mk_const(prelude.ty_word, &[]),
            got: env.mk_const(prelude.ty_bool, &[]),
        }),
    })
}

fn lower_nat_binop<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    op: CicBinOp,
    l: ExprId,
    r: ExprId,
) -> Result<ExprId, KernelError> {
    Ok(match op {
        CicBinOp::Add => prelude.mk_app2(env, prelude.nat_add, l, r),
        CicBinOp::Sub => prelude.mk_app2(env, prelude.nat_sub, l, r),
        CicBinOp::Mul => prelude.mk_app2(env, prelude.nat_mul, l, r),
        CicBinOp::Eq => prelude.mk_app2(env, prelude.nat_beq, l, r),
        CicBinOp::Ne => {
            let eq = prelude.mk_app2(env, prelude.nat_beq, l, r);
            let not_c = env.mk_const(prelude.bool_not, &[]);
            env.mk_app(not_c, eq)
        }
        CicBinOp::Le => prelude.mk_app2(env, prelude.nat_ble, l, r),
        CicBinOp::Lt => prelude.mk_app2(env, prelude.nat_blt, l, r),
        CicBinOp::Ge => prelude.mk_app2(env, prelude.nat_ble, r, l),
        CicBinOp::Gt => prelude.mk_app2(env, prelude.nat_blt, r, l),
        CicBinOp::Div | CicBinOp::Rem | CicBinOp::BitAnd | CicBinOp::BitOr | CicBinOp::BitXor
        | CicBinOp::Shl | CicBinOp::Shr | CicBinOp::And | CicBinOp::Or | CicBinOp::Implies => {
            let mk_c = env.mk_const(prelude.word_mk, &[]);
            let wl = env.mk_app(mk_c, l);
            let wr = env.mk_app(mk_c, r);
            let wres = lower_word_binop(env, prelude, op, wl, wr)?;
            let val_c = env.mk_const(prelude.word_val, &[]);
            env.mk_app(val_c, wres)
        }
    })
}

fn lower_word_binop<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    op: CicBinOp,
    l: ExprId,
    r: ExprId,
) -> Result<ExprId, KernelError> {
    let op_name = match op {
        CicBinOp::Add => prelude.word_add,
        CicBinOp::Sub => prelude.word_sub,
        CicBinOp::Mul => prelude.word_mul,
        CicBinOp::Div => prelude.word_div,
        CicBinOp::Rem => prelude.word_rem,
        CicBinOp::BitAnd => prelude.word_and,
        CicBinOp::BitOr => prelude.word_or,
        CicBinOp::BitXor => prelude.word_xor,
        CicBinOp::Shl => prelude.word_shl,
        CicBinOp::Shr => prelude.word_shr,
        CicBinOp::Eq => prelude.word_eq,
        CicBinOp::Ne => prelude.word_ne,
        CicBinOp::Lt => prelude.word_lt,
        CicBinOp::Le => prelude.word_le,
        CicBinOp::Gt => prelude.word_gt,
        CicBinOp::Ge => prelude.word_ge,
        CicBinOp::And | CicBinOp::Or | CicBinOp::Implies => return Err(KernelError::TypeMismatch {
            expected: env.mk_const(prelude.ty_bool, &[]),
            got: env.mk_const(prelude.ty_word, &[]),
        }),
    };
    Ok(prelude.mk_app2(env, op_name, l, r))
}

/// Lower a [`CicFn`] body directly into a CIC `Outcome` expression (`Outcome.ok`,
/// `Outcome.trap`, or `Outcome.ub`) applied to `param_fvars`.
pub fn lower_fn_to_outcome_cic<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    func: &CicFn<'_>,
    param_fvars: &[ExprId],
) -> Result<ExprId, KernelError> {
    let val_ty = lower_ty_to_cic(env, prelude, func.ret_ty);
    match func.expr(func.body) {
        Some(CicExpr::Trap) => adaptive_head(env, prelude.outcome_trap, val_ty),
        Some(CicExpr::Ub) => adaptive_head(env, prelude.outcome_ub, val_ty),
        Some(CicExpr::Param(_) | CicExpr::Result | CicExpr::BoolLit(_) | CicExpr::UnOp { .. }
            | CicExpr::BinOp { .. } | CicExpr::Select { .. } | CicExpr::IntLit(_) | CicExpr::UintLit(_))
        | None => {
            let val = lower_expr_to_cic(env, prelude, func, func.body, param_fvars, None)?;
            cic_outcome_ok(env, prelude, val_ty, val)
        }
    }
}

pub(crate) struct LoweredParams<'a> {
    binders: Guarded<'a, Vec<(u32, ExprId)>>,
    exprs: Guarded<'a, Vec<ExprId>>,
}

impl LoweredParams<'_> {
    pub(crate) fn binders(&self) -> &[(u32, ExprId)] {
        self.binders.as_slice()
    }

    pub(crate) fn exprs(&self) -> &[ExprId] {
        self.exprs.as_slice()
    }
}

pub(crate) fn lower_params<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    func: &CicFn<'_>,
) -> Result<LoweredParams<'a>, KernelError> {
    with alloc = env.alloc() {
        let arity = func.params.len();
        let mut binders = guard(Vec::with_capacity(arity), alloc);
        let mut exprs = guard(Vec::with_capacity(arity), alloc);
        for p in func.params.as_slice() {
            let ty = lower_ty_to_cic(env, prelude, p.ty);
            let (id, expr) = env.try_mk_fresh_fvar(ty)?;
            binders.get_mut().push((id, ty));
            exprs.get_mut().push(expr);
        }
        Ok(LoweredParams { binders, exprs })
    }
}

/// Lower a [`CicFn`] into a closed CIC `Prop` theorem type quantifying over all
/// parameters and preconditions (`∀ p0 ... pk, req0 → ... → goal`).
pub fn lower_fn_to_prop_cic<'a>(
    env: &mut KernelEnv<'a>,
    prelude: &Prelude,
    func: &CicFn<'_>,
) -> Result<ExprId, KernelError> {
    if !func.check_refinement(RefinementMode::Contract, true) {
        return Err(KernelError::TypeMismatch {
            expected: lower_ty_to_cic(env, prelude, func.ret_ty),
            got: env.mk_const(prelude.ty_outcome, &[]),
        });
    }
    let params = lower_params(env, prelude, func)?;

    let body_cic = lower_expr_to_cic(env, prelude, func, func.body, params.exprs(), None)?;

    // Build conclusion Prop.
    let conclusion = if func.is_theorem {
        bool_expr_to_prop(env, prelude, body_cic)?
    } else if func.ensures.is_empty() {
        env.mk_const(prelude.prop_true, &[])
    } else {
        let mut conj: Option<ExprId> = None;
        for &ens in func.ensures.as_slice() {
            let ens_b = lower_expr_to_cic(
                env,
                prelude,
                func,
                ens,
                params.exprs(),
                Some(body_cic),
            )?;
            let ens_p = bool_expr_to_prop(env, prelude, ens_b)?;
            conj = Some(match conj {
                None => ens_p,
                Some(prev) => prelude.mk_app2(env, prelude.prop_and, prev, ens_p),
            });
        }
        conj.unwrap_or_else(|| env.mk_const(prelude.prop_true, &[]))
    };

    // Wrap preconditions as implications: `req_0 → req_1 → ... → conclusion`.
    let mut prop = conclusion;
    for &req in func.requires.as_slice().iter().rev() {
        let req_b = lower_expr_to_cic(env, prelude, func, req, params.exprs(), None)?;
        let req_p = bool_expr_to_prop(env, prelude, req_b)?;
        prop = env.mk_arrow(req_p, prop)?;
    }

    // Abstract all parameter FVars into outer `ForallE` binders.
    for &(id, ty) in params.binders().iter().rev() {
        let abs = env.abstract_fvar(prop, id)?;
        prop = env.mk_forall(ty, abs);
    }

    Ok(prop)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn nat_literal_outcome_with_bool_parameter() {
        let a = alloc();
        let mut env = KernelEnv::new_in(a);
        let prelude = Prelude::install(&mut env).expect("install CIC prelude");
        let mut f = CicFn::new_in("one", CicTy::Nat, a);
        f.add_param("flag", CicTy::Bool);
        let one = f.push_expr(CicExpr::UintLit(1));
        f.set_body(one);

        let params = lower_params(&mut env, &prelude, &f).expect("valid parameter binders");
        let outcome = lower_fn_to_outcome_cic(&mut env, &prelude, &f, params.exprs()).expect("lower fixture to CIC outcome");
        env.infer_type(outcome).expect("infer fixture type");
        let nat = env.mk_const(prelude.ty_nat, &[]);
        let value = cic_nat(&mut env, &prelude, 1);
        let expected = cic_outcome_ok(&mut env, &prelude, nat, value).expect("construct successful CIC outcome");
        assert!(env.is_def_eq(outcome, expected).expect("check definitional equality"));
    }

    #[test]
    fn falsifies_irreflexive_gt_on_i32() {
        let a = alloc();
        let mut f = CicFn::new_in("grows", CicTy::Bool, a);
        let x = f.add_param("x", CicTy::Int(32));
        let px = f.push_expr(CicExpr::Param(x));
        let gt = f.push_expr(CicExpr::BinOp { op: CicBinOp::Gt, lhs: px, rhs: px });
        f.set_body(gt);
        f.set_theorem(true);

        let ce = with alloc = a { falsify_fn(&f, 128, 0) }.expect("x > x must be falsified");
        assert_eq!(ce.output, EvalVal::Bool(false));
        assert_eq!(ce.inputs.len(), 1);
    }

    #[test]
    fn detects_vacuous_precondition() {
        let a = alloc();
        let mut f = CicFn::new_in("vacuous_fn", CicTy::Int(32), a);
        let x = f.add_param("x", CicTy::Int(32));
        let px = f.push_expr(CicExpr::Param(x));
        let ten = f.push_expr(CicExpr::IntLit(10));
        let five = f.push_expr(CicExpr::IntLit(5));
        let gt10 = f.push_expr(CicExpr::BinOp { op: CicBinOp::Gt, lhs: px, rhs: ten });
        let lt5 = f.push_expr(CicExpr::BinOp { op: CicBinOp::Lt, lhs: px, rhs: five });
        let both = f.push_expr(CicExpr::BinOp { op: CicBinOp::And, lhs: gt10, rhs: lt5 });
        f.add_requires(both);
        f.set_body(px);

        let satisfiable = with alloc = a { check_vacuity(&f, 256, 0) };
        assert!(!satisfiable, "x > 10 && x < 5 must be flagged vacuous");
    }

    #[test]
    fn typed_bodies_and_select_supply_literal_widths() {
        let a = alloc();
        for w in [1u8, 8, 32, 64] {
            let mut f = CicFn::new_in("signed", CicTy::Int(w), a);
            let lhs = f.push_expr(CicExpr::IntLit(min_signed(w)));
            let rhs = f.push_expr(CicExpr::IntLit(-1));
            for (op, expected) in [(CicBinOp::Div, EvalVal::Trap), (CicBinOp::Rem, EvalVal::Int(0))] {
                let body = f.push_expr(CicExpr::BinOp { op, lhs, rhs });
                f.set_body(body);
                assert!(f.refinement_well_formed());
                assert_eq!(eval_fn(&f, &[]), expected);
            }
        }

        let mut f = CicFn::new_in("narrow", CicTy::Uint(8), a);
        f.add_param("x", CicTy::Uint(8));
        let x = f.push_expr(CicExpr::Param(0));
        let cond = f.push_expr(CicExpr::BoolLit(true));
        let zero = f.push_expr(CicExpr::UintLit(0));
        let ones = f.push_expr(CicExpr::UnOp { op: CicUnOp::BitNot, arg: zero });
        let select = f.push_expr(CicExpr::Select { cond, then_val: ones, else_val: x });
        f.set_body(select);
        assert_eq!(f.infer_expr_ty(select), CicTy::Uint(8));
        assert_eq!(eval_fn(&f, &[EvalVal::Uint(0)]), EvalVal::Uint(255));
        let one = f.push_expr(CicExpr::UintLit(1));
        let sum = f.push_expr(CicExpr::BinOp { op: CicBinOp::Add, lhs: select, rhs: one });
        f.set_body(sum);
        assert_eq!(eval_fn(&f, &[EvalVal::Uint(0)]), EvalVal::Uint(0));
    }

    #[test]
    fn signed_min_remainder_and_division_have_distinct_traps() {
        for w in [1u8, 8, 32, 64] {
            let ty = CicTy::Int(w);
            let min = EvalVal::Int(min_signed(w));
            let neg_one = EvalVal::Int(-1);
            assert_eq!(eval_binop(CicBinOp::Div, min, neg_one, ty), EvalVal::Trap);
            assert_eq!(eval_binop(CicBinOp::Rem, min, neg_one, ty), EvalVal::Int(0));
            for op in [CicBinOp::Div, CicBinOp::Rem] {
                assert_eq!(eval_binop(op, min, EvalVal::Int(0), ty), EvalVal::Trap);
                assert_eq!(eval_binop(op, EvalVal::Uint(1), EvalVal::Uint(0), CicTy::Uint(w)),
                    EvalVal::Trap);
            }
        }
    }

    #[test]
    fn binary_corner_grid_includes_signed_division_overflow() {
        let a = alloc();
        with alloc = a {
            for w in [8u8, 32, 64] {
                let corners = corner_values_for_ty(CicTy::Int(w), &[]);
                let grid = &corners.as_slice()[..16];
                assert!(grid.contains(&EvalVal::Int(min_signed(w))));
                assert!(grid.contains(&EvalVal::Int(-1)));
            }
        }
    }

    #[test]
    fn nat_overflow_samples_do_not_spuriously_refute_unbounded_nat_theorems() {
        let a = alloc();
        // `x + u64::MAX - u64::MAX == x` overflows `u64` at `x = 1` (in Nat corners).
        let mut f_add = CicFn::new_in("nat_add_sub_max", CicTy::Bool, a);
        let x = f_add.add_param("x", CicTy::Nat);
        let px = f_add.push_expr(CicExpr::Param(x));
        let max_lit = f_add.push_expr(CicExpr::UintLit(u64::MAX));
        let plus = f_add.push_expr(CicExpr::BinOp { op: CicBinOp::Add, lhs: px, rhs: max_lit });
        let diff = f_add.push_expr(CicExpr::BinOp { op: CicBinOp::Sub, lhs: plus, rhs: max_lit });
        let eq = f_add.push_expr(CicExpr::BinOp { op: CicBinOp::Eq, lhs: diff, rhs: px });
        f_add.set_body(eq);
        f_add.set_theorem(true);
        assert_eq!(eval_fn_checked(&f_add, &[EvalVal::Uint(1)]), None);
        assert!(with alloc = a { falsify_fn(&f_add, 128, 0) }.is_none());

        // `(x << 64) >> 64 == x` overflows `u64` at `x = 1` (in Nat corners).
        let mut f_shl = CicFn::new_in("nat_shl_shr_64", CicTy::Bool, a);
        let x2 = f_shl.add_param("x", CicTy::Nat);
        let px2 = f_shl.push_expr(CicExpr::Param(x2));
        let s64 = f_shl.push_expr(CicExpr::UintLit(64));
        let shl = f_shl.push_expr(CicExpr::BinOp { op: CicBinOp::Shl, lhs: px2, rhs: s64 });
        let shr = f_shl.push_expr(CicExpr::BinOp { op: CicBinOp::Shr, lhs: shl, rhs: s64 });
        let eq2 = f_shl.push_expr(CicExpr::BinOp { op: CicBinOp::Eq, lhs: shr, rhs: px2 });
        f_shl.set_body(eq2);
        f_shl.set_theorem(true);
        assert_eq!(eval_fn_checked(&f_shl, &[EvalVal::Uint(1)]), None);
        assert!(with alloc = a { falsify_fn(&f_shl, 128, 0) }.is_none());
    }

    #[test]
    fn raw_word_shifts_use_unsigned_counts_and_sign_fill() {
        for w in [1u8, 8, 32, 64] {
            let min = EvalVal::Int(min_signed(w));
            let one = EvalVal::Uint(1);
            let sign = EvalVal::Uint(1u64 << (w - 1));
            let last = EvalVal::Uint(u64::from(w - 1));
            assert_eq!(eval_binop(CicBinOp::Shl, one, last, CicTy::Uint(w)), sign);
            assert_eq!(eval_binop(CicBinOp::Shr, sign, last, CicTy::Uint(w)), one);
            assert_eq!(eval_binop(CicBinOp::Shr, min, last, CicTy::Int(w)), EvalVal::Int(-1));
            for count in [u64::from(w), (u64::from(w) + 1).min(mask_u64(w)), mask_u64(w)] {
                let rhs = EvalVal::Uint(count);
                assert_eq!(eval_binop(CicBinOp::Shl, one, rhs, CicTy::Uint(w)), EvalVal::Uint(0));
                assert_eq!(eval_binop(CicBinOp::Shr, sign, rhs, CicTy::Uint(w)), EvalVal::Uint(0));
                assert_eq!(eval_binop(CicBinOp::Shl, min, rhs, CicTy::Int(w)), EvalVal::Int(0));
                assert_eq!(eval_binop(CicBinOp::Shr, min, rhs, CicTy::Int(w)), EvalVal::Int(-1));
            }
        }
    }

    #[test]
    fn division_by_zero_traps_and_short_circuits() {
        let a = alloc();
        let mut f = CicFn::new_in("safe_div", CicTy::Uint(32), a);
        let x = f.add_param("x", CicTy::Uint(32));
        let y = f.add_param("y", CicTy::Uint(32));
        let px = f.push_expr(CicExpr::Param(x));
        let py = f.push_expr(CicExpr::Param(y));
        let zero = f.push_expr(CicExpr::UintLit(0));
        let is_zero = f.push_expr(CicExpr::BinOp { op: CicBinOp::Eq, lhs: py, rhs: zero });
        let div = f.push_expr(CicExpr::BinOp { op: CicBinOp::Div, lhs: px, rhs: py });
        let sel = f.push_expr(CicExpr::Select { cond: is_zero, then_val: zero, else_val: div });
        f.set_body(sel);

        assert_eq!(eval_fn(&f, &[EvalVal::Uint(10), EvalVal::Uint(0)]), EvalVal::Uint(0));
        assert_eq!(eval_fn(&f, &[EvalVal::Uint(10), EvalVal::Uint(2)]), EvalVal::Uint(5));
        assert_eq!(eval_expr(&f, div, &[EvalVal::Uint(10), EvalVal::Uint(0)], None), EvalVal::Trap);
    }

    #[test]
    fn refinement_allows_replacing_ub_and_catches_bad_rewrite() {
        let a = alloc();
        let mut before_ub = CicFn::new_in("before_ub", CicTy::Uint(64), a);
        let _x = before_ub.add_param("x", CicTy::Uint(64));
        let ub = before_ub.push_expr(CicExpr::Ub);
        before_ub.set_body(ub);

        let mut after_zero = CicFn::new_in("after_zero", CicTy::Uint(64), a);
        let _x2 = after_zero.add_param("x", CicTy::Uint(64));
        let z = after_zero.push_expr(CicExpr::UintLit(0));
        after_zero.set_body(z);

        with alloc = a {
            assert!(falsify_refinement(&before_ub, &after_zero, 128, 0).is_none());
            assert!(falsify_refinement(&after_zero, &before_ub, 128, 0).is_some());
        }
    }
}
