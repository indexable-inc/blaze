//! Automatic Refinement & Arithmetic Discharger with `BlazeSemantics` Lean 4 Obligation Export.
//!
//! Automatically discharges refinement predicates over normalized linear integer expressions
//! (`c0 + sum(c_i * v_i)`) using:
//! 1. **Canonical linear normalization**: `n + 0 == 0 + n`, `(a + b) + c == a + (b + c)`,
//!    `a + b == b + a`, `a - a == 0` hold structurally.
//! 2. **Difference-logic Bellman-Ford solver**: proves arbitrary transitive bounds (`i < n && n <= len
//!    => i < len`, slice bounds `start <= end && end <= len`), detects contradictory assumptions,
//!    and extracts exact integer counterexample models.
//! 3. **Interval propagation & multi-variable linear arithmetic**: proves no-overflow properties
//!    (`a <= 1000 && b <= 1000 => a + b <= u32::MAX`) and range inclusions.
//! 4. **Power-of-two, alignment, and modular arithmetic domain**: proves `IsPow2`, `Aligned(a)`,
//!    and `ModEq` preservation across shifts/scaling/addition/sub-alignment.
//! 5. **Sound fallback to `NeedsLeanObligation`**: emits clean `BlazeSemantics`-compatible Lean 4
//!    proof obligations ONLY for nonlinear or complex properties beyond automatic discharge.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

/// Maximum distinct variable terms in a single normalized [`LinExpr`].
pub const MAX_LIN_TERMS: usize = 8;
/// Maximum predicates allocated in a single [`PredArena`].
pub const MAX_PREDS: usize = 128;
/// Maximum flattened assumptions handled in one [`discharge`] call.
pub const MAX_ASSUMPTIONS: usize = 64;
/// Maximum distinct variables tracked in the difference-logic graph (`+1` for zero node `V0`).
pub const MAX_DIFF_VARS: usize = 32;
/// Maximum nodes in the difference-logic graph (`V0` plus `MAX_DIFF_VARS`).
pub const MAX_DIFF_NODES: usize = MAX_DIFF_VARS + 1;
/// Maximum directed difference constraints (`u -> v` of weight `w` meaning `v - u <= w`).
pub const MAX_DIFF_EDGES: usize = 192;
/// Maximum variables recorded in a compact [`Counterexample`].
pub const MAX_CEX_VARS: usize = 8;
/// Maximum modular / alignment / pow2 facts tracked in one discharge query.
pub const MAX_MOD_FACTS: usize = 32;
/// Maximum recursive `Or` case splits on assumptions.
pub const MAX_CASE_SPLITS: u8 = 4;
/// Maximum variable names registered in a [`VarNames`] table.
pub const MAX_VAR_NAMES: usize = 32;
/// Fixed buffer size for rendered `BlazeSemantics` Lean 4 proof obligations.
pub const MAX_LEAN_BUF: usize = 2048;

/// Unique integer variable identifier inside refinement expressions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VarId(pub u16);

/// Handle to a [`RefPred`] stored in a [`PredArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PredId(pub u16);

/// Error returned when constructing invalid refinement expressions or exceeding fixed bounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefineError {
    /// Linear expression exceeded [`MAX_LIN_TERMS`] distinct variables.
    TooManyTerms,
    /// Predicate arena or bounded solver workspace exhausted.
    ArenaFull,
    /// Arithmetic overflow in `i128` coefficient or constant computation.
    ArithmeticOverflow,
    /// Invalid modulus or alignment (`<= 0`).
    InvalidModulus,
    /// Predicate ID does not exist in the provided [`PredArena`].
    InvalidPredId,
}

/// Canonical normalized linear integer expression `constant + sum_{i < len}(coeffs[i] * vars[i])`.
///
/// Invariants maintained by every constructor and operator:
/// - `vars[..len]` is strictly ascending by [`VarId`].
/// - `coeffs[i] != 0` for all `i < len`.
/// - Unused tail slots are `(VarId(0), 0)` so structural equality (`==`) equals algebraic identity
///   (`n + 0 == 0 + n`, `(a + b) + c == a + (b + c)`, `a + b == b + a`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinExpr {
    /// Constant term `c0`.
    pub constant: i128,
    vars: [VarId; MAX_LIN_TERMS],
    coeffs: [i128; MAX_LIN_TERMS],
    len: u8,
}

impl LinExpr {
    /// Constant zero expression `0`.
    #[inline]
    #[must_use]
    pub const fn zero() -> Self {
        Self::constant(0)
    }

    /// Constant integer expression `c`.
    #[inline]
    #[must_use]
    pub const fn constant(c: i128) -> Self {
        Self {
            constant: c,
            vars: [VarId(0); MAX_LIN_TERMS],
            coeffs: [0; MAX_LIN_TERMS],
            len: 0,
        }
    }

    /// Single variable expression `1 * v`.
    #[inline]
    #[must_use]
    pub const fn var(v: VarId) -> Self {
        Self::term(1, v)
    }

    /// Single scaled term `coeff * v` (automatically collapses to `0` if `coeff == 0`).
    #[inline]
    #[must_use]
    pub const fn term(coeff: i128, v: VarId) -> Self {
        if coeff == 0 {
            return Self::zero();
        }
        let mut vars = [VarId(0); MAX_LIN_TERMS];
        let mut coeffs = [0; MAX_LIN_TERMS];
        let [first_var, ..] = &mut vars;
        let [first_coeff, ..] = &mut coeffs;
        *first_var = v;
        *first_coeff = coeff;
        Self {
            constant: 0,
            vars,
            coeffs,
            len: 1,
        }
    }

    /// Number of non-zero variable terms.
    #[inline]
    #[must_use]
    pub fn term_count(&self) -> usize {
        usize::from(self.len)
    }

    /// Slice of canonical sorted variable IDs.
    #[inline]
    #[must_use]
    pub fn vars(&self) -> &[VarId] {
        self.vars.get(..self.term_count()).unwrap_or(&[])
    }

    /// Slice of non-zero coefficients aligned with [`Self::vars`].
    #[inline]
    #[must_use]
    pub fn coeffs(&self) -> &[i128] {
        self.coeffs.get(..self.term_count()).unwrap_or(&[])
    }

    /// Returns `Some(c)` if this expression has zero variable terms.
    #[inline]
    #[must_use]
    pub const fn as_constant(&self) -> Option<i128> {
        if self.len == 0 {
            Some(self.constant)
        } else {
            None
        }
    }

    /// Returns `Some(v)` if this expression is identically `1 * v + 0`.
    #[inline]
    #[must_use]
    pub const fn as_single_var(&self) -> Option<VarId> {
        let [coeff, ..] = self.coeffs;
        let [var, ..] = self.vars;
        if self.len == 1 && self.constant == 0 && coeff == 1 {
            Some(var)
        } else {
            None
        }
    }

    /// Normalized sum `self + other`.
    pub fn add_expr(&self, other: &Self) -> Result<Self, RefineError> {
        self.merge(other, i128::checked_add)
    }

    /// Normalized difference `self - other` (cancels equal terms before negating so
    /// `i128::MIN - i128::MIN == 0` never overflows).
    pub fn sub_expr(&self, other: &Self) -> Result<Self, RefineError> {
        self.merge(other, i128::checked_sub)
    }

    fn terms(&self) -> impl Iterator<Item = (VarId, i128)> + '_ {
        self.vars().iter().copied().zip(self.coeffs().iter().copied())
    }

    fn merge(&self, other: &Self, combine: fn(i128, i128) -> Option<i128>) -> Result<Self, RefineError> {
        let constant = combine(self.constant, other.constant).ok_or(RefineError::ArithmeticOverflow)?;
        let mut out = Self::constant(constant);
        let mut left = self.terms();
        let mut right = other.terms();
        let mut a = left.next();
        let mut b = right.next();
        loop {
            let (var, x, y) = match (a, b) {
                (None, None) => break,
                (Some((v, x)), Some((w, y))) if v == w => {
                    a = left.next();
                    b = right.next();
                    (v, x, y)
                }
                (Some((v, x)), None) => {
                    a = left.next();
                    (v, x, 0)
                }
                (Some((v, x)), Some((w, _))) if v < w => {
                    a = left.next();
                    (v, x, 0)
                }
                (None | Some(_), Some((w, y))) => {
                    b = right.next();
                    (w, 0, y)
                }
            };
            let coeff = combine(x, y).ok_or(RefineError::ArithmeticOverflow)?;
            if coeff != 0 {
                let slot = out.term_count();
                *out.vars.get_mut(slot).ok_or(RefineError::TooManyTerms)? = var;
                *out.coeffs.get_mut(slot).ok_or(RefineError::TooManyTerms)? = coeff;
                out.len += 1;
            }
        }
        Ok(out)
    }

    /// Normalized negation `-self`.
    pub fn neg_expr(&self) -> Result<Self, RefineError> {
        self.scale(-1)
    }

    /// Normalized scalar product `k * self`.
    pub fn scale(&self, k: i128) -> Result<Self, RefineError> {
        if k == 0 {
            return Ok(Self::zero());
        }
        let constant = self
            .constant
            .checked_mul(k)
            .ok_or(RefineError::ArithmeticOverflow)?;
        let mut out = *self;
        out.constant = constant;
        for coeff in &mut out.coeffs {
            *coeff = coeff.checked_mul(k).ok_or(RefineError::ArithmeticOverflow)?;
        }
        Ok(out)
    }

    /// Normalized addition of a constant `self + c`.
    pub fn add_const(&self, c: i128) -> Result<Self, RefineError> {
        let mut out = *self;
        out.constant = out
            .constant
            .checked_add(c)
            .ok_or(RefineError::ArithmeticOverflow)?;
        Ok(out)
    }

    /// Evaluates this linear expression under a concrete variable valuation.
    #[must_use]
    pub fn eval(&self, cex: &Counterexample) -> Option<i128> {
        if cex.overflowed {
            return None;
        }
        let mut acc = self.constant;
        for (var, coeff) in self.terms() {
            let prod = coeff.checked_mul(cex.get_or_zero(var))?;
            acc = acc.checked_add(prod)?;
        }
        Some(acc)
    }
}

/// Refinement predicate over [`LinExpr`] values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefPred {
    /// Constant truth (`true`).
    True,
    /// Constant falsehood (`false`).
    False,
    /// `lhs == rhs`.
    Eq(LinExpr, LinExpr),
    /// `lhs != rhs`.
    Ne(LinExpr, LinExpr),
    /// `lhs < rhs`.
    Lt(LinExpr, LinExpr),
    /// `lhs <= rhs`.
    Le(LinExpr, LinExpr),
    /// `lhs > rhs`.
    Gt(LinExpr, LinExpr),
    /// `lhs >= rhs`.
    Ge(LinExpr, LinExpr),
    /// Inclusive range check `lo <= expr && expr <= hi`.
    InRange {
        /// Subject linear expression.
        expr: LinExpr,
        /// Inclusive lower bound.
        lo: i128,
        /// Inclusive upper bound.
        hi: i128,
    },
    /// Power-of-two predicate `expr > 0 && (expr & (expr - 1)) == 0`.
    IsPow2(LinExpr),
    /// Alignment predicate `expr % align == 0` (`align > 0`).
    Aligned {
        /// Subject linear expression.
        expr: LinExpr,
        /// Alignment in bytes/elements (`> 0`).
        align: u64,
    },
    /// Congruence predicate `expr.rem_euclid(modulus) == remainder.rem_euclid(modulus)` (`modulus > 0`).
    ModEq {
        /// Subject linear expression.
        expr: LinExpr,
        /// Positive modulus.
        modulus: i128,
        /// Target remainder.
        remainder: i128,
    },
    /// Nonlinear product equality `lhs * rhs == target` (routes to Lean 4 unless constant).
    MulEq {
        /// Left factor.
        lhs: LinExpr,
        /// Right factor.
        rhs: LinExpr,
        /// Target product.
        target: LinExpr,
    },
    /// Nonlinear product upper bound `lhs * rhs <= bound` (routes to Lean 4 unless constant).
    MulLe {
        /// Left factor.
        lhs: LinExpr,
        /// Right factor.
        rhs: LinExpr,
        /// Upper bound.
        bound: LinExpr,
    },
    /// Logical conjunction `a && b`.
    And(PredId, PredId),
    /// Logical disjunction `a || b`.
    Or(PredId, PredId),
    /// Logical negation `!a`.
    Not(PredId),
    /// Logical implication `a => b`.
    Implies(PredId, PredId),
}

/// Fixed-capacity `#![no_std]` arena holding compound [`RefPred`] trees.
/// A failed allocation at capacity invalidates proof queries on the truncated arena.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PredArena {
    preds: [RefPred; MAX_PREDS],
    len: usize,
    capacity_exceeded: bool,
}

impl PredArena {
    /// Creates an empty predicate arena.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            preds: [RefPred::True; MAX_PREDS],
            len: 0,
            capacity_exceeded: false,
        }
    }

    /// Allocates a predicate in the arena and returns its [`PredId`].
    ///
    /// Enforces two structural invariants by construction:
    /// 1. Every child [`PredId`] already exists in this arena (`child < self.len`), making every
    ///    arena a strictly acyclic DAG with zero dangling references.
    /// 2. Alignment and modular divisors are strictly positive (`> 0`).
    pub fn alloc(&mut self, pred: &RefPred) -> Result<PredId, RefineError> {
        if self.len >= MAX_PREDS {
            self.capacity_exceeded = true;
            return Err(RefineError::ArenaFull);
        }
        match *pred {
            RefPred::Aligned { align: 0, .. } => return Err(RefineError::InvalidModulus),
            RefPred::ModEq { modulus, .. } if modulus <= 0 => {
                return Err(RefineError::InvalidModulus);
            }
            RefPred::And(a, b) | RefPred::Or(a, b) | RefPred::Implies(a, b) => {
                if usize::from(a.0) >= self.len || usize::from(b.0) >= self.len {
                    return Err(RefineError::InvalidPredId);
                }
            }
            RefPred::Not(a) => {
                if usize::from(a.0) >= self.len {
                    return Err(RefineError::InvalidPredId);
                }
            }
            RefPred::True
            | RefPred::False
            | RefPred::Eq(_, _)
            | RefPred::Ne(_, _)
            | RefPred::Lt(_, _)
            | RefPred::Le(_, _)
            | RefPred::Gt(_, _)
            | RefPred::Ge(_, _)
            | RefPred::InRange { .. }
            | RefPred::IsPow2(_)
            | RefPred::Aligned { .. }
            | RefPred::ModEq { .. }
            | RefPred::MulEq { .. }
            | RefPred::MulLe { .. } => {}
        }
        let id = u16::try_from(self.len).map_err(|_| RefineError::ArenaFull)?;
        *self.preds.get_mut(self.len).ok_or(RefineError::ArenaFull)? = *pred;
        self.len += 1;
        Ok(PredId(id))
    }

    /// Borrow one arena slot for a solver query. Only the verdict may outlive the goal.
    pub(crate) fn prove_temporary(
        &mut self,
        assumptions: &[PredId],
        pred: &RefPred,
        names: &VarNames,
    ) -> Result<bool, RefineError> {
        // Reject dangling assumptions before one can alias the fresh goal.
        if assumptions.iter().any(|&id| self.get(id).is_none()) {
            return Err(RefineError::InvalidPredId);
        }
        let slot = self.len;
        // A temporary query never appends to the input, even on exhaustion.
        if slot >= MAX_PREDS {
            return Err(RefineError::ArenaFull);
        }
        let goal = self.alloc(pred)?;
        let result = discharge(self, assumptions, goal, names);
        *self.preds.get_mut(slot).ok_or(RefineError::ArenaFull)? = RefPred::True;
        self.len = slot;
        match result? {
            DischargeResult::Proved(_) => Ok(true),
            // Termination may try a weaker comparison after an ordinary
            // non-proof, but must abandon the whole query on exhaustion.
            DischargeResult::NeedsLeanObligation(g) if g.reason == LeanReason::SolverCapacityFallback => {
                Err(RefineError::ArenaFull)
            }
            DischargeResult::Refuted(_) | DischargeResult::NeedsLeanObligation(_) => Ok(false),
        }
    }

    /// Looks up a predicate by [`PredId`].
    #[inline]
    #[must_use]
    pub fn get(&self, id: PredId) -> Option<&RefPred> {
        let idx = usize::from(id.0);
        if idx < self.len {
            self.preds.get(idx)
        } else {
            None
        }
    }

    /// Convenience helper: `lhs == rhs`.
    pub fn eq(&mut self, lhs: LinExpr, rhs: LinExpr) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::Eq(lhs, rhs))
    }

    /// Convenience helper: `lhs != rhs`.
    pub fn ne(&mut self, lhs: LinExpr, rhs: LinExpr) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::Ne(lhs, rhs))
    }

    /// Convenience helper: `lhs < rhs`.
    pub fn lt(&mut self, lhs: LinExpr, rhs: LinExpr) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::Lt(lhs, rhs))
    }

    /// Convenience helper: `lhs <= rhs`.
    pub fn le(&mut self, lhs: LinExpr, rhs: LinExpr) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::Le(lhs, rhs))
    }

    /// Convenience helper: `lhs > rhs`.
    pub fn gt(&mut self, lhs: LinExpr, rhs: LinExpr) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::Gt(lhs, rhs))
    }

    /// Convenience helper: `lhs >= rhs`.
    pub fn ge(&mut self, lhs: LinExpr, rhs: LinExpr) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::Ge(lhs, rhs))
    }

    /// Convenience helper: `lo <= expr && expr <= hi`.
    pub fn in_range(&mut self, expr: LinExpr, lo: i128, hi: i128) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::InRange { expr, lo, hi })
    }

    /// Convenience helper: `IsPow2(expr)`.
    pub fn is_pow2(&mut self, expr: LinExpr) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::IsPow2(expr))
    }

    /// Convenience helper: `Aligned { expr, align }`.
    pub fn aligned(&mut self, expr: LinExpr, align: u64) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::Aligned { expr, align })
    }

    /// Convenience helper: `ModEq { expr, modulus, remainder }`.
    pub fn mod_eq(
        &mut self,
        expr: LinExpr,
        modulus: i128,
        remainder: i128,
    ) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::ModEq {
            expr,
            modulus,
            remainder,
        })
    }

    /// Convenience helper: `lhs * rhs == target`.
    pub fn mul_eq(
        &mut self,
        lhs: LinExpr,
        rhs: LinExpr,
        target: LinExpr,
    ) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::MulEq { lhs, rhs, target })
    }

    /// Convenience helper: `lhs * rhs <= bound`.
    pub fn mul_le(
        &mut self,
        lhs: LinExpr,
        rhs: LinExpr,
        bound: LinExpr,
    ) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::MulLe { lhs, rhs, bound })
    }

    /// Convenience helper: `a && b`.
    pub fn and(&mut self, a: PredId, b: PredId) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::And(a, b))
    }

    /// Convenience helper: `a || b`.
    pub fn or(&mut self, a: PredId, b: PredId) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::Or(a, b))
    }

    /// Convenience helper: `!a`.
    pub fn not(&mut self, a: PredId) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::Not(a))
    }

    /// Convenience helper: `a => b`.
    pub fn implies(&mut self, a: PredId, b: PredId) -> Result<PredId, RefineError> {
        self.alloc(&RefPred::Implies(a, b))
    }
}

impl Default for PredArena {
    fn default() -> Self {
        Self::new()
    }
}

/// Optional human-readable variable name table for `BlazeSemantics` Lean 4 rendering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VarNames {
    ids: [VarId; MAX_VAR_NAMES],
    names: [&'static str; MAX_VAR_NAMES],
    len: usize,
}

impl VarNames {
    /// Creates an empty variable name table.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            ids: [VarId(0); MAX_VAR_NAMES],
            names: [""; MAX_VAR_NAMES],
            len: 0,
        }
    }

    /// Registers a valid, unique Lean identifier for `id` (ignores invalid, reserved `__*`,
    /// or already-assigned names so the `VarId -> identifier` map stays strictly injective).
    pub fn insert(&mut self, id: VarId, name: &'static str) {
        if !is_valid_lean_ident(name) {
            return;
        }
        if self.ids.iter().zip(&self.names).take(self.len).any(|(&key, &value)| key != id && value == name) {
            return;
        }
        for (&key, value) in self.ids.iter().zip(&mut self.names).take(self.len) {
            if key == id {
                *value = name;
                return;
            }
        }
        if let Some((key, value)) = self.ids.get_mut(self.len).zip(self.names.get_mut(self.len)) {
            *key = id;
            *value = name;
            self.len += 1;
        }
    }

    /// Looks up the registered name for `id`, if any.
    #[must_use]
    pub fn get(&self, id: VarId) -> Option<&'static str> {
        self.ids.iter().zip(&self.names).take(self.len)
            .find_map(|(&key, &value)| (key == id).then_some(value))
    }
}

impl Default for VarNames {
    fn default() -> Self {
        Self::new()
    }
}

/// Justification recorded when [`discharge`] automatically proves a refinement goal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofStep {
    /// Decided directly by constant evaluation (`True`, `2 < 5`, etc.).
    ConstantFold,
    /// Proved by canonical linear algebraic identity (`n + 0 == 0 + n`, `a + b == b + a`, etc.).
    LinearIdentity,
    /// Proved by unsatisfiability (ex falso) of the assumption set.
    ContradictoryAssumptions,
    /// Proved by Bellman-Ford negative cycle in the integer difference-logic graph.
    DifferenceLogic,
    /// Proved by interval propagation over linear expressions (e.g., no-overflow bounds).
    IntervalArithmetic,
    /// Proved by power-of-two preservation (`IsPow2(x) => IsPow2(2 * x)`).
    Pow2Preservation,
    /// Proved by alignment preservation (`Aligned(x, a) && Aligned(y, a) => Aligned(x + y, a)`).
    AlignmentPreservation,
    /// Proved by modular congruence arithmetic (`ModEq`).
    ModularArithmetic,
    /// Proved by decomposing conjunction, implication, disjunction, or assumption case split.
    StructuralRule,
}

/// Verified concrete integer counterexample showing `assumptions` hold while `goal` is false.
///
/// Stored in SoA layout (`vars` + `vals`) to keep [`DischargeResult`] compact.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counterexample {
    vars: [VarId; MAX_CEX_VARS],
    vals: [i128; MAX_CEX_VARS],
    len: u8,
    overflowed: bool,
}

impl Counterexample {
    /// Empty valuation (all variables default to `0`).
    #[inline]
    #[must_use]
    pub const fn empty() -> Self {
        Self {
            vars: [VarId(0); MAX_CEX_VARS],
            vals: [0; MAX_CEX_VARS],
            len: 0,
            overflowed: false,
        }
    }

    /// Sets `var = val`. Exceeding capacity invalidates this valuation for verification.
    pub fn set(&mut self, var: VarId, val: i128) {
        let n = usize::from(self.len);
        for (&key, value) in self.vars.iter().zip(&mut self.vals).take(n) {
            if key == var {
                *value = val;
                return;
            }
        }
        if let Some((key, value)) = self.vars.get_mut(n).zip(self.vals.get_mut(n)) {
            *key = var;
            *value = val;
            self.len += 1;
        } else {
            self.overflowed = true;
        }
    }

    /// Looks up the assigned value of `var`, if explicitly bound.
    #[must_use]
    pub fn get(&self, var: VarId) -> Option<i128> {
        self.vars.iter().zip(&self.vals).take(self.len())
            .find_map(|(&key, &value)| (key == var).then_some(value))
    }

    /// Looks up the assigned value of `var`, defaulting unbound variables to `0`.
    #[inline]
    #[must_use]
    pub fn get_or_zero(&self, var: VarId) -> i128 {
        self.get(var).unwrap_or(0)
    }

    /// Number of explicitly bound variables.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        usize::from(self.len)
    }

    /// True if no variables are explicitly bound.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }
}

/// Reason why a refinement goal exceeded automatic discharge and was routed to Lean 4.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeanReason {
    /// Goal or relevant assumptions involve nonlinear arithmetic (`MulEq` / `MulLe`).
    NonlinearArithmetic,
    /// Power-of-two / modular / alignment constraint could not be decided automatically.
    IncompleteModularOrPow2,
    /// Complex logical or multi-variable constraint requires external Lean 4 proof.
    RequiresExternalProof,
    /// Fixed `#![no_std]` solver capacity reached; soundly delegated to Lean 4.
    SolverCapacityFallback,
}

/// Compact metadata for a `BlazeSemantics`-compatible Lean 4 proof obligation.
///
/// Call [`LeanGoal::render_blaze_semantics`] to render the full Lean 4 source module into a
/// zero-allocation [`LeanObligationBuf`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LeanGoal {
    /// The goal predicate that requires external proof.
    pub goal_pred: PredId,
    /// Why automatic discharge delegated to Lean 4.
    pub reason: LeanReason,
    /// Number of top-level assumptions attached to the obligation.
    pub assumption_count: u8,
    /// Deterministic 64-bit FNV-1a obligation fingerprint.
    pub obligation_hash: u64,
    theorem_name: [u8; 48],
    theorem_name_len: u8,
}

impl LeanGoal {
    /// Deterministic Lean 4 identifier (e.g., `blaze_qtt_obligation_0123456789abcdef`).
    #[must_use]
    pub fn theorem_name_str(&self) -> &str {
        let Some(slice) = self.theorem_name.get(..usize::from(self.theorem_name_len)) else {
            return "blaze_qtt_obligation";
        };
        core::str::from_utf8(slice).unwrap_or("blaze_qtt_obligation")
    }

    /// Renders the original query. A mismatched arena or assumptions, too many
    /// variables, or oversized source yields an empty, truncated buffer.
    /// The fingerprint is a deterministic label, not proof of query identity.
    #[must_use]
    pub fn render_blaze_semantics(
        &self,
        arena: &PredArena,
        assumptions: &[PredId],
        names: &VarNames,
    ) -> LeanObligationBuf {
        let mut buf = LeanObligationBuf::new();
        buf.push_str("import BlazeSemantics\n\n");
        buf.push_str("namespace BlazeSemantics.QttObligations\n\n");
        buf.push_str("/-- Auto-exported proof obligation from `blaze-qtt` (");
        buf.push_str(match self.reason {
            LeanReason::NonlinearArithmetic => "nonlinear arithmetic",
            LeanReason::IncompleteModularOrPow2 => "modular/pow2 property",
            LeanReason::RequiresExternalProof => "external proof required",
            LeanReason::SolverCapacityFallback => "solver capacity fallback",
        });
        buf.push_str("). -/\n");
        // Metadata is tied to the complete original query, including assumption order.
        if arena.capacity_exceeded
            || assumptions.len() != usize::from(self.assumption_count)
            || arena.get(self.goal_pred).is_none()
            || assumptions.iter().any(|id| arena.get(*id).is_none())
        {
            buf.truncated = true;
            return buf;
        }
        let (name, _, hash) = compute_obligation_name(arena, assumptions, self.goal_pred);
        if name != self.theorem_name || hash != self.obligation_hash {
            buf.truncated = true;
            return buf;
        }
        buf.push_str("def ");
        buf.push_str(self.theorem_name_str());
        buf.push_str(" : Prop :=\n  ");

        // Collect all variables referenced by assumptions and goal in deterministic sorted order.
        let mut vars = [VarId(0); MAX_DIFF_VARS];
        let mut var_count = 0usize;
        let mut visited = [false; MAX_PREDS];
        for &a in assumptions {
            collect_pred_vars(arena, a, &mut vars, &mut var_count, &mut visited);
        }
        collect_pred_vars(arena, self.goal_pred, &mut vars, &mut var_count, &mut visited);
        let Some(vars) = vars.get_mut(..var_count) else {
            buf.truncated = true;
            return buf;
        };
        vars.sort_unstable();

        if var_count > 0 {
            buf.push_str("forall (");
            for (idx, &var) in vars.iter().enumerate() {
                if idx > 0 {
                    buf.push_byte(b' ');
                }
                push_var_name(&mut buf, var, names);
            }
            buf.push_str(" : Int), ");
        }

        for &a in assumptions {
            buf.push_byte(b'(');
            format_pred_lean(&mut buf, arena, a, names, 0);
            buf.push_str(") -> ");
        }
        buf.push_byte(b'(');
        format_pred_lean(&mut buf, arena, self.goal_pred, names, 0);
        buf.push_str(")\n\n");
        buf.push_str("end BlazeSemantics.QttObligations\n");
        buf
    }
}

/// Zero-allocation UTF-8 buffer holding rendered Lean 4 `BlazeSemantics` source text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeanObligationBuf {
    bytes: [u8; MAX_LEAN_BUF],
    len: usize,
    truncated: bool,
}

impl LeanObligationBuf {
    /// Creates an empty buffer.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            bytes: [0; MAX_LEAN_BUF],
            len: 0,
            truncated: false,
        }
    }

    /// Returns the complete module or an empty string if rendering failed.
    #[must_use]
    pub fn as_str(&self) -> &str {
        if self.truncated {
            return "";
        }
        core::str::from_utf8(self.bytes.get(..self.len).unwrap_or(&[])).unwrap_or("")
    }

    /// True if the query mismatched its metadata or exceeded variable or output capacity.
    #[inline]
    #[must_use]
    pub const fn is_truncated(&self) -> bool {
        self.truncated
    }

    fn push_byte(&mut self, b: u8) {
        if let Some(slot) = self.bytes.get_mut(self.len) {
            *slot = b;
            self.len += 1;
        } else {
            self.truncated = true;
        }
    }

    fn push_str(&mut self, s: &str) {
        if self.truncated || s.len() > MAX_LEAN_BUF - self.len {
            self.truncated = true;
            return;
        }
        for &b in s.as_bytes() {
            self.push_byte(b);
        }
    }

    fn push_u128(&mut self, mut mag: u128) {
        if mag == 0 {
            self.push_byte(b'0');
            return;
        }
        let mut digits = [0u8; 40];
        let mut count = 0usize;
        for digit in &mut digits {
            if mag == 0 {
                break;
            }
            *digit = b'0' + u8::try_from(mag % 10).unwrap_or(0);
            mag /= 10;
            count += 1;
        }
        for &digit in digits.iter().take(count).rev() {
            self.push_byte(digit);
        }
    }

    fn push_i128(&mut self, val: i128) {
        if val < 0 {
            self.push_byte(b'-');
        }
        self.push_u128(val.unsigned_abs());
    }

    fn push_u64(&mut self, val: u64) {
        self.push_u128(u128::from(val));
    }
}

impl Default for LeanObligationBuf {
    fn default() -> Self {
        Self::new()
    }
}

/// Outcome of [`discharge`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DischargeResult {
    /// Automatically proved with the recorded proof justification.
    Proved(ProofStep),
    /// Soundly refuted with a verified concrete integer counterexample.
    Refuted(Counterexample),
    /// Exceeded automatic discharge; exported as a `BlazeSemantics` Lean 4 proof obligation.
    NeedsLeanObligation(LeanGoal),
}

impl DischargeResult {
    // Prefer refutations to pending obligations, keeping the left result on ties.
    #[blaze::pure]
    fn conjunction(self, rhs: Self) -> Self {
        match (self, rhs) {
            (Self::Refuted(_), Self::Proved(_) | Self::Refuted(_) | Self::NeedsLeanObligation(_))
            | (Self::NeedsLeanObligation(_), Self::Proved(_) | Self::NeedsLeanObligation(_))
            | (Self::Proved(_), Self::Proved(_)) => self,
            (Self::Proved(_) | Self::NeedsLeanObligation(_), Self::Refuted(_))
            | (Self::Proved(_), Self::NeedsLeanObligation(_)) => rhs,
        }
    }
}

// ---------------------------------------------------------------------------
// Internal Difference-Logic Graph & Fact Store
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct DiffEdge {
    from: u8,
    to: u8,
    weight: i128,
}

impl DiffEdge {
    const EMPTY: Self = Self {
        from: 0,
        to: 0,
        weight: 0,
    };
}

#[derive(Clone, Copy, Debug)]
struct ModFact {
    expr: LinExpr,
    modulus: i128,
    remainder: i128,
}

impl ModFact {
    const EMPTY: Self = Self {
        expr: LinExpr::zero(),
        modulus: 1,
        remainder: 0,
    };
}

type Intervals = ([Option<i128>; MAX_DIFF_VARS], [Option<i128>; MAX_DIFF_VARS]);

struct SolverContext {
    vars: [VarId; MAX_DIFF_VARS],
    var_count: usize,
    edges: [DiffEdge; MAX_DIFF_EDGES],
    edge_count: usize,
    pow2_exprs: [LinExpr; MAX_MOD_FACTS],
    pow2_count: usize,
    mod_facts: [ModFact; MAX_MOD_FACTS],
    mod_count: usize,
    eq_exprs: [(VarId, LinExpr); MAX_MOD_FACTS],
    eq_count: usize,
    contradiction: bool,
    overflowed: core::cell::Cell<bool>,
}

impl SolverContext {
    const fn new() -> Self {
        Self {
            vars: [VarId(0); MAX_DIFF_VARS],
            var_count: 0,
            edges: [DiffEdge::EMPTY; MAX_DIFF_EDGES],
            edge_count: 0,
            pow2_exprs: [LinExpr::zero(); MAX_MOD_FACTS],
            pow2_count: 0,
            mod_facts: [ModFact::EMPTY; MAX_MOD_FACTS],
            mod_count: 0,
            eq_exprs: [(VarId(0), LinExpr::zero()); MAX_MOD_FACTS],
            eq_count: 0,
            contradiction: false,
            overflowed: core::cell::Cell::new(false),
        }
    }

    // Queries on a shared graph must retain arithmetic failures until the final verdict.
    fn exhausted(&self) -> bool {
        self.overflowed.get()
    }

    fn node_for_slot(&self, slot: usize) -> Option<u8> {
        match u8::try_from(slot + 1) {
            Ok(node) => Some(node),
            Err(_) => {
                self.overflowed.set(true);
                None
            }
        }
    }

    fn intern_var(&mut self, var: VarId) -> Option<u8> {
        if let Some(node) = self.find_var_node(var) {
            return Some(node);
        }
        let slot = self.var_count;
        let Some(entry) = self.vars.get_mut(slot) else {
            self.overflowed.set(true);
            return None;
        };
        *entry = var;
        self.var_count += 1;
        self.node_for_slot(slot)
    }

    fn find_var_node(&self, var: VarId) -> Option<u8> {
        self.vars.iter().take(self.var_count).position(|&v| v == var)
            .and_then(|idx| self.node_for_slot(idx))
    }

    fn add_edge(&mut self, from: u8, to: u8, weight: i128) {
        if from == to {
            if weight < 0 {
                self.contradiction = true;
            }
            return;
        }
        let Some(entry) = self.edges.get_mut(self.edge_count) else {
            self.overflowed.set(true);
            return;
        };
        *entry = DiffEdge { from, to, weight };
        self.edge_count += 1;
    }

    /// Adds a linear inequality `expr <= 0` into the difference graph whenever representable.
    fn add_lin_le_zero(&mut self, expr: &LinExpr) {
        match (expr.vars(), expr.coeffs()) {
            ([], []) => {
                if expr.constant > 0 {
                    self.contradiction = true;
                }
            }
            ([v], [c]) => {
                let Some(node) = self.intern_var(*v) else {
                    return;
                };
                let c = *c;
                let (from, to) = if c > 0 { (0, node) } else { (node, 0) };
                self.add_scaled_edge(from, to, c, expr.constant);
            }
            ([v0, v1], [c, other]) => {
                let Some(n0) = self.intern_var(*v0) else {
                    return;
                };
                let Some(n1) = self.intern_var(*v1) else {
                    return;
                };
                let c = *c;
                if other.checked_neg() == Some(c) {
                    let (from, to) = if c > 0 { (n1, n0) } else { (n0, n1) };
                    self.add_scaled_edge(from, to, c, expr.constant);
                }
            }
            _ => {
                // Register all variables so interval propagation & counterexamples track them.
                register_expr_vars(self, expr);
            }
        }
    }

    // |c| * (to - from) + k <= 0. Divide unsigned magnitudes so MIN is legal.
    fn add_scaled_edge(&mut self, from: u8, to: u8, c: i128, k: i128) {
        let divisor = c.unsigned_abs();
        if divisor == 0 {
            self.overflowed.set(true);
            return;
        }
        let weight = if k > 0 {
            // For positive k, 1 + floor((k - 1) / |c|) lies in 1..=k.
            i128::try_from(1 + (k.unsigned_abs() - 1) / divisor).map(|v| -v)
        } else {
            i128::try_from(k.unsigned_abs() / divisor)
        };
        match weight {
            Ok(bound) => self.add_edge(from, to, bound),
            Err(_) => self.overflowed.set(true),
        }
    }

    fn add_inequality(&mut self, result: Result<LinExpr, RefineError>) {
        match result {
            Ok(expr) => self.add_lin_le_zero(&expr),
            Err(_) => self.overflowed.set(true),
        }
    }

    fn record_pow2(&mut self, expr: LinExpr) {
        // Every power of two satisfies `expr >= 1`, i.e., `1 - expr <= 0`.
        self.add_inequality(LinExpr::constant(1).sub_expr(&expr));
        if let Some(c) = expr.as_constant() {
            if !is_const_pow2(c) {
                self.contradiction = true;
            }
            return;
        }
        if let Some(entry) = self.pow2_exprs.get_mut(self.pow2_count) {
            *entry = expr;
            self.pow2_count += 1;
        } else {
            self.overflowed.set(true);
        }
    }

    fn record_mod(&mut self, expr: LinExpr, modulus: i128, remainder: i128) {
        if modulus <= 0 {
            self.overflowed.set(true);
            return;
        }
        let rem = remainder.rem_euclid(modulus);
        if let Some(c) = expr.as_constant() {
            if c.rem_euclid(modulus) != rem {
                self.contradiction = true;
            }
            return;
        }
        if let Some(entry) = self.mod_facts.get_mut(self.mod_count) {
            *entry = ModFact {
                expr,
                modulus,
                remainder: rem,
            };
            self.mod_count += 1;
        } else {
            self.overflowed.set(true);
        }
    }

    fn record_equality_def(&mut self, lhs: &LinExpr, rhs: &LinExpr) {
        let definition = lhs.as_single_var().map(|v| (v, *rhs))
            .or_else(|| rhs.as_single_var().map(|v| (v, *lhs)));
        if let Some(pair) = definition {
            let Some(entry) = self.eq_exprs.get_mut(self.eq_count) else {
                self.overflowed.set(true);
                return;
            };
            *entry = pair;
            self.eq_count += 1;
        }
    }

    /// Adds a single atomic assumption into the solver state.
    fn add_atomic(&mut self, pred: &RefPred) {
        match *pred {
            RefPred::True
            | RefPred::And(_, _)
            | RefPred::Or(_, _)
            | RefPred::Not(_)
            | RefPred::Implies(_, _) => {}
            RefPred::False => {
                self.contradiction = true;
            }
            RefPred::Eq(a, b) => {
                self.record_equality_def(&a, &b);
                self.add_inequality(a.sub_expr(&b));
                self.add_inequality(b.sub_expr(&a));
            }
            RefPred::Ne(a, b) => {
                if a == b {
                    self.contradiction = true;
                }
                register_expr_vars(self, &a);
                register_expr_vars(self, &b);
            }
            RefPred::Lt(a, b) => {
                // a < b  <=>  a - b + 1 <= 0
                self.add_inequality(a.sub_expr(&b).and_then(|x| x.add_const(1)));
            }
            RefPred::Le(a, b) => {
                self.add_inequality(a.sub_expr(&b));
            }
            RefPred::Gt(a, b) => {
                // a > b  <=>  b - a + 1 <= 0
                self.add_inequality(b.sub_expr(&a).and_then(|x| x.add_const(1)));
            }
            RefPred::Ge(a, b) => {
                self.add_inequality(b.sub_expr(&a));
            }
            RefPred::InRange { expr, lo, hi } => {
                if lo > hi {
                    self.contradiction = true;
                    return;
                }
                self.add_inequality(expr.sub_expr(&LinExpr::constant(hi)));
                self.add_inequality(LinExpr::constant(lo).sub_expr(&expr));
            }
            RefPred::IsPow2(expr) => {
                register_expr_vars(self, &expr);
                self.record_pow2(expr);
            }
            RefPred::Aligned { expr, align } => {
                register_expr_vars(self, &expr);
                self.record_mod(expr, i128::from(align), 0);
            }
            RefPred::ModEq {
                expr,
                modulus,
                remainder,
            } => {
                register_expr_vars(self, &expr);
                self.record_mod(expr, modulus, remainder);
            }
            RefPred::MulEq { lhs, rhs, target } => {
                register_expr_vars(self, &lhs);
                register_expr_vars(self, &rhs);
                register_expr_vars(self, &target);
                if let (Some(a), Some(b), Some(t)) =
                    (lhs.as_constant(), rhs.as_constant(), target.as_constant())
                {
                    match a.checked_mul(b) {
                        Some(prod) => self.contradiction |= prod != t,
                        None => self.overflowed.set(true),
                    }
                }
            }
            RefPred::MulLe { lhs, rhs, bound } => {
                register_expr_vars(self, &lhs);
                register_expr_vars(self, &rhs);
                register_expr_vars(self, &bound);
                if let (Some(a), Some(b), Some(bnd)) =
                    (lhs.as_constant(), rhs.as_constant(), bound.as_constant())
                {
                    match a.checked_mul(b) {
                        Some(prod) => self.contradiction |= prod > bnd,
                        None => self.overflowed.set(true),
                    }
                }
            }
        }
    }

    /// A virtual source has a zero edge to every node for cycle detection.
    /// A real source leaves unreachable nodes absent, preserving all i128 weights.
    fn shortest_paths(&self, source: Option<u8>, reverse: bool) -> (bool, [Option<i128>; MAX_DIFF_NODES]) {
        let mut dist = [None::<i128>; MAX_DIFF_NODES];
        match source {
            None => dist.fill(Some(0i128)),
            Some(src) => {
                let Some(entry) = dist.get_mut(usize::from(src)) else {
                    self.overflowed.set(true);
                    return (false, dist);
                };
                *entry = Some(0);
            }
        }
        for _ in 0..=self.var_count {
            let mut changed = false;
            for edge in self.edges.iter().take(self.edge_count) {
                let (u, v) = if reverse { (edge.to, edge.from) } else { (edge.from, edge.to) };
                let Some(&distance) = dist.get(usize::from(u)) else {
                    self.overflowed.set(true);
                    return (false, [None; MAX_DIFF_NODES]);
                };
                if let Some(d) = distance {
                    let Some(candidate) = d.checked_add(edge.weight) else {
                        self.overflowed.set(true);
                        return (false, [None; MAX_DIFF_NODES]);
                    };
                    let Some(dst) = dist.get_mut(usize::from(v)) else {
                        self.overflowed.set(true);
                        return (false, [None; MAX_DIFF_NODES]);
                    };
                    if dst.map_or(true, |prev| candidate < prev) {
                        *dst = Some(candidate);
                        changed = true;
                    }
                }
            }
            if !changed {
                return (false, dist);
            }
        }
        (true, dist)
    }

    fn bellman_ford_check(&self) -> (bool, [i128; MAX_DIFF_NODES]) {
        let mut model = [0i128; MAX_DIFF_NODES];
        if self.exhausted() {
            return (false, model);
        }
        if self.contradiction {
            return (true, model);
        }
        let (cycle, dist) = self.shortest_paths(None, false);
        if cycle || self.exhausted() {
            return (cycle, model);
        }
        let [base, ..] = dist;
        for (&distance, slot) in dist.iter().zip(&mut model).skip(1).take(self.var_count) {
            match distance.zip(base).and_then(|(v, base)| v.checked_sub(base)) {
                Some(value) => *slot = value,
                None => {
                    self.overflowed.set(true);
                    return (false, [0; MAX_DIFF_NODES]);
                }
            }
        }
        (false, model)
    }

    /// Tests whether adding an extra `extra_le_zero <= 0` makes the difference graph unsat.
    fn is_unsat_with_le_zero(&self, extra_le_zero: &LinExpr) -> (bool, Counterexample) {
        let mut clone = self.clone_graph_only();
        clone.add_lin_le_zero(extra_le_zero);
        let (unsat, model) = clone.bellman_ford_check();
        if clone.exhausted() {
            self.overflowed.set(true);
            return (false, Counterexample::empty());
        }
        if unsat {
            return (true, Counterexample::empty());
        }
        (false, clone.model_to_cex(&model))
    }

    /// Tests whether `expr == 0` is implied by the difference-logic graph.
    fn proves_diff_zero(&self, expr: &LinExpr) -> bool {
        if expr.as_constant() == Some(0) {
            return true;
        }
        // Proved `expr == 0` iff `expr <= 0` (i.e. `expr >= 1` is unsat) AND `expr >= 0` (`expr <= -1` is unsat).
        let Ok(neg_le) = LinExpr::constant(1).sub_expr(expr) else {
            self.overflowed.set(true);
            return false;
        };
        let Ok(neg_ge) = expr.add_const(1) else {
            self.overflowed.set(true);
            return false;
        };
        self.is_unsat_with_le_zero(&neg_le).0 && self.is_unsat_with_le_zero(&neg_ge).0
    }

    fn clone_graph_only(&self) -> Self {
        Self {
            vars: self.vars,
            var_count: self.var_count,
            edges: self.edges,
            edge_count: self.edge_count,
            pow2_exprs: [LinExpr::zero(); MAX_MOD_FACTS],
            pow2_count: 0,
            mod_facts: [ModFact::EMPTY; MAX_MOD_FACTS],
            mod_count: 0,
            eq_exprs: [(VarId(0), LinExpr::zero()); MAX_MOD_FACTS],
            eq_count: 0,
            contradiction: self.contradiction,
            overflowed: self.overflowed.clone(),
        }
    }

    fn model_to_cex(&self, potential: &[i128; MAX_DIFF_NODES]) -> Counterexample {
        let mut cex = Counterexample::empty();
        for (&var, &value) in self.vars.iter().zip(potential.iter().skip(1)).take(self.var_count) {
            if value != 0 {
                cex.set(var, value);
            }
        }
        cex
    }

    /// Computes sound per-variable `[lo, hi]` intervals from shortest paths to/from `V0`
    /// plus fixed-point propagation over recorded `v == LinExpr` equalities.
    fn compute_intervals(&self) -> Intervals {
        let (_, hi_dist) = self.shortest_paths(Some(0), false);
        let (_, lo_dist) = self.shortest_paths(Some(0), true);
        let mut lo = [None; MAX_DIFF_VARS];
        let mut hi = [None; MAX_DIFF_VARS];
        let bounds = lo_dist.iter().zip(&hi_dist).skip(1);
        for ((lower, upper), (&min, &max)) in lo.iter_mut().zip(&mut hi).zip(bounds).take(self.var_count) {
            *upper = max;
            if let Some(bound) = min {
                *lower = bound.checked_neg();
                if lower.is_none() {
                    self.overflowed.set(true);
                }
            }
        }

        // Propagate bounds across recorded linear equalities `v == expr`.
        let mut round = 0usize;
        while round <= self.eq_count {
            let mut changed = false;
            for (var, expr) in self.eq_exprs.iter().take(self.eq_count) {
                if let Some(node) = self.find_var_node(*var) {
                    let slot = usize::from(node) - 1;
                    let (e_lo, e_hi) = self.eval_interval(expr, &lo, &hi);
                    let Some((lower, upper)) = lo.get_mut(slot).zip(hi.get_mut(slot)) else {
                        self.overflowed.set(true);
                        break;
                    };
                    if let Some(new_lo) = e_lo.filter(|&new_lo| lower.map_or(true, |cur| new_lo > cur)) {
                        *lower = Some(new_lo);
                        changed = true;
                    }
                    if let Some(new_hi) = e_hi.filter(|&new_hi| upper.map_or(true, |cur| new_hi < cur)) {
                        *upper = Some(new_hi);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
            if round == self.eq_count {
                self.overflowed.set(true);
            }
            round += 1;
        }

        (lo, hi)
    }

    fn combine_scaled(&self, acc: Option<i128>, coeff: i128, bound: Option<i128>) -> Option<i128> {
        let a = acc?;
        let b = bound?;
        let sum = coeff.checked_mul(b).and_then(|prod| a.checked_add(prod));
        if sum.is_none() {
            self.overflowed.set(true);
        }
        sum
    }

    fn eval_interval(
        &self,
        expr: &LinExpr,
        lo: &[Option<i128>; MAX_DIFF_VARS],
        hi: &[Option<i128>; MAX_DIFF_VARS],
    ) -> (Option<i128>, Option<i128>) {
        let mut min_acc = Some(expr.constant);
        let mut max_acc = Some(expr.constant);
        for (var, coeff) in expr.terms() {
            let (v_lo, v_hi) = match self.find_var_node(var) {
                Some(node) => {
                    let slot = usize::from(node) - 1;
                    (lo.get(slot).copied().flatten(), hi.get(slot).copied().flatten())
                }
                None => (None, None),
            };
            if coeff > 0 {
                min_acc = self.combine_scaled(min_acc, coeff, v_lo);
                max_acc = self.combine_scaled(max_acc, coeff, v_hi);
            } else {
                min_acc = self.combine_scaled(min_acc, coeff, v_hi);
                max_acc = self.combine_scaled(max_acc, coeff, v_lo);
            }
        }
        (min_acc, max_acc)
    }

    /// Resolves `expr.rem_euclid(modulus)` if every term is deterministically determined mod `modulus`.
    fn resolve_mod(
        &self,
        expr: &LinExpr,
        modulus: i128,
        intervals: &Intervals,
    ) -> Option<i128> {
        if modulus <= 0 {
            return None;
        }
        // Direct congruence via difference-logic equality to a recorded `ModFact`.
        if let Some(rem) = self.transfer_mod(expr, modulus, intervals) {
            return Some(rem);
        }

        // Term-by-term modular evaluation over `expr = c0 + sum(c_i * v_i)`.
        let mut acc = expr.constant.rem_euclid(modulus);
        for (var, coeff) in expr.terms() {
            let coeff_mod = coeff.rem_euclid(modulus);
            if coeff_mod != 0 {
                // If `g = gcd(coeff_mod, modulus)`, then `coeff_mod * var (mod modulus)` depends
                // only on `var (mod modulus / g)` (e.g., `Aligned(x, 8) => Aligned(8 * x, 64)`).
                let g = gcd_u128(coeff_mod.unsigned_abs(), modulus.unsigned_abs());
                let Ok(reduced_mod) = i128::try_from(modulus.unsigned_abs() / g) else {
                    self.overflowed.set(true);
                    return None;
                };
                let var_rem = self.resolve_var_mod(var, reduced_mod, intervals)?;
                let term_rem = mul_residue(coeff_mod, var_rem, modulus);
                acc = add_residue(acc, term_rem, modulus);
            }
        }
        Some(acc)
    }

    fn transfer_mod(&self, expr: &LinExpr, modulus: i128, intervals: &Intervals) -> Option<i128> {
        for fact in self.mod_facts.iter().take(self.mod_count) {
            if fact.modulus % modulus == 0 {
                let Ok(diff) = expr.sub_expr(&fact.expr) else {
                    self.overflowed.set(true);
                    return None;
                };
                if let Some(c) = self.proved_constant_value(&diff, intervals) {
                    return Some(add_residue(fact.remainder % modulus, c.rem_euclid(modulus), modulus));
                }
            }
        }
        None
    }

    fn resolve_var_mod(
        &self,
        var: VarId,
        modulus: i128,
        intervals: &Intervals,
    ) -> Option<i128> {
        let var_expr = LinExpr::var(var);
        // 1. Check recorded ModFacts on `var` (or any expression proved equal to `var + c`).
        if let Some(rem) = self.transfer_mod(&var_expr, modulus, intervals) {
            return Some(rem);
        }
        // 2. If `modulus` is a power of two and `IsPow2(var)` with `var >= modulus`,
        //    then `var` is divisible by `modulus` (`var % modulus == 0`).
        if is_const_pow2(modulus)
            && self.find_var_node(var)
                .and_then(|node| intervals.0.get(usize::from(node) - 1).copied().flatten())
                .is_some_and(|v_lo| v_lo >= modulus)
            && self.has_pow2_fact(&var_expr)
        {
            return Some(0);
        }
        // 3. If `var` is pinned to a single constant via intervals/equalities.
        if let Some(c) = self.proved_constant_value(&var_expr, intervals) {
            return Some(c.rem_euclid(modulus));
        }
        None
    }

    /// Shortest-path upper bound on `x_dst - x_src` in the difference graph.
    fn diff_upper_bound(&self, src: u8, dst: u8) -> Option<i128> {
        self.shortest_paths(Some(src), false).1.get(usize::from(dst)).copied().flatten()
    }

    /// Returns `Some(c)` if difference logic or interval bounds prove `expr == c`.
    fn proved_constant_value(&self, expr: &LinExpr, intervals: &Intervals) -> Option<i128> {
        if let Some(c) = expr.as_constant() {
            return Some(c);
        }
        // Handle difference expressions `k * (v0 - v1) + c0` directly via graph shortest paths
        // (e.g., `x == y + 1` proves `x - y == 1` even when `x` and `y` have unbounded intervals).
        let [c, other, ..] = expr.coeffs;
        let [v0, v1, ..] = expr.vars;
        if expr.len == 2 && other.checked_neg() == Some(c) {
            let n0 = self.find_var_node(v0)?;
            let n1 = self.find_var_node(v1)?;
            if let (Some(upper), Some(rev)) = (
                self.diff_upper_bound(n1, n0),
                self.diff_upper_bound(n0, n1),
            ) {
                if rev.checked_neg() == Some(upper) {
                    return self.combine_scaled(Some(expr.constant), c, Some(upper));
                }
            }
        }
        let (e_lo, e_hi) = self.eval_interval(expr, &intervals.0, &intervals.1);
        e_lo.filter(|&value| Some(value) == e_hi)
    }

    /// Returns true if `goal_expr` is proved to be a positive power of two.
    fn is_known_pow2(&self, goal_expr: &LinExpr) -> bool {
        if let Some(c) = goal_expr.as_constant() {
            return is_const_pow2(c);
        }
        self.has_pow2_fact(goal_expr)
            || self.proved_constant_value(goal_expr, &self.compute_intervals()).is_some_and(is_const_pow2)
    }

    fn has_pow2_fact(&self, goal_expr: &LinExpr) -> bool {
        for base in self.pow2_exprs.iter().take(self.pow2_count) {
            // Direct equality: `goal_expr == base`.
            let Ok(diff) = goal_expr.sub_expr(base) else {
                self.overflowed.set(true);
                return false;
            };
            if self.proves_diff_zero(&diff) {
                return true;
            }
            // Power-of-two scaling: `goal_expr == k * base` where `k` is a positive power of two.
            match is_pow2_multiple(goal_expr, base) {
                Ok(true) => return true,
                Ok(false) => {}
                Err(_) => {
                    // A later fact or disjunct must not mask arithmetic exhaustion.
                    self.overflowed.set(true);
                    return false;
                }
            }
        }
        false
    }
}

// Both operands are in [0, modulus). Subtract before adding to avoid overflow.
fn add_residue(a: i128, b: i128, modulus: i128) -> i128 {
    let gap = modulus - b;
    if a >= gap { a - gap } else { a + b }
}

fn mul_residue(mut a: i128, mut b: i128, modulus: i128) -> i128 {
    if let Some(product) = a.checked_mul(b) {
        return product % modulus;
    }
    let mut result = 0;
    while b > 0 {
        if b % 2 == 1 {
            result = add_residue(result, a, modulus);
        }
        b /= 2;
        a = add_residue(a, a, modulus);
    }
    result
}

fn register_expr_vars(ctx: &mut SolverContext, expr: &LinExpr) {
    for &var in expr.vars() {
        if ctx.intern_var(var).is_none() {
            return;
        }
    }
}

fn is_const_pow2(val: i128) -> bool {
    if val <= 0 {
        return false;
    }
    u128::try_from(val).is_ok_and(u128::is_power_of_two)
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    if a == 0 { 1 } else { a }
}

fn ctx_fallback_reason(ctx: &SolverContext, default_reason: LeanReason) -> LeanReason {
    if ctx.exhausted() {
        LeanReason::SolverCapacityFallback
    } else {
        default_reason
    }
}

/// Check `target == k * base` for a positive power of two `k`.
fn is_pow2_multiple(target: &LinExpr, base: &LinExpr) -> Result<bool, RefineError> {
    if target.len != base.len || base.len == 0 {
        return Ok(false);
    }
    let [c_base, ..] = base.coeffs;
    let [c_target, ..] = target.coeffs;
    if c_target.checked_rem(c_base).ok_or(RefineError::ArithmeticOverflow)? != 0 {
        return Ok(false);
    }
    let k = c_target.checked_div(c_base).ok_or(RefineError::ArithmeticOverflow)?;
    Ok(is_const_pow2(k) && base.scale(k)? == *target)
}

// ---------------------------------------------------------------------------
// Public Discharge Entry Points
// ---------------------------------------------------------------------------

/// Convenience wrapper for flat atomic assumptions and a single atomic goal without manually
/// managing a [`PredArena`].
/// Compound predicates return [`RefineError::InvalidPredId`] because their child IDs
/// belong to another arena. Use [`discharge`] with that arena instead.
/// To render a returned Lean obligation, allocate the assumptions in order in a
/// fresh arena, followed by the goal, and supply the resulting assumption IDs.
#[must_use = "refinement discharge result must be inspected"]
pub fn discharge_simple(assumptions: &[RefPred], goal: &RefPred) -> Result<DischargeResult, RefineError> {
    let mut arena = PredArena::new();
    let mut ids = [PredId(0); MAX_ASSUMPTIONS];
    if assumptions.len() > MAX_ASSUMPTIONS {
        return Err(RefineError::ArenaFull);
    }
    let mut alloc_atom = |pred: &RefPred| match pred {
        RefPred::And(_, _) | RefPred::Or(_, _) | RefPred::Not(_) | RefPred::Implies(_, _) => {
            Err(RefineError::InvalidPredId)
        }
        RefPred::True
        | RefPred::False
        | RefPred::Eq(_, _)
        | RefPred::Ne(_, _)
        | RefPred::Lt(_, _)
        | RefPred::Le(_, _)
        | RefPred::Gt(_, _)
        | RefPred::Ge(_, _)
        | RefPred::InRange { .. }
        | RefPred::IsPow2(_)
        | RefPred::Aligned { .. }
        | RefPred::ModEq { .. }
        | RefPred::MulEq { .. }
        | RefPred::MulLe { .. } => arena.alloc(pred),
    };
    let ids = ids.get_mut(..assumptions.len()).ok_or(RefineError::ArenaFull)?;
    for (slot, pred) in ids.iter_mut().zip(assumptions) {
        *slot = alloc_atom(pred)?;
    }
    let goal_id = alloc_atom(goal)?;
    let names = VarNames::new();
    discharge(&arena, ids, goal_id, &names)
}

/// Discharges `assumptions => goal` using linear normalization, difference-logic Bellman-Ford,
/// interval propagation, and modular/alignment/pow2 rules, delegating only unresolvable or
/// nonlinear properties to [`DischargeResult::NeedsLeanObligation`].
#[must_use = "refinement discharge result must be inspected"]
pub fn discharge(
    arena: &PredArena,
    assumptions: &[PredId],
    goal: PredId,
    _names: &VarNames,
) -> Result<DischargeResult, RefineError> {
    if arena.capacity_exceeded || assumptions.len() > MAX_ASSUMPTIONS {
        return Err(RefineError::ArenaFull);
    }
    if arena.get(goal).is_none() {
        return Err(RefineError::InvalidPredId);
    }
    for &a in assumptions {
        if arena.get(a).is_none() {
            return Err(RefineError::InvalidPredId);
        }
    }
    // Check reachable products before implication firing, contradiction or
    // disjunction short-circuiting can hide an unrepresentable constant.
    let mut reachable = [false; MAX_PREDS];
    *reachable.get_mut(usize::from(goal.0)).ok_or(RefineError::InvalidPredId)? = true;
    for &id in assumptions {
        *reachable.get_mut(usize::from(id.0)).ok_or(RefineError::InvalidPredId)? = true;
    }
    for (index, pred) in arena.preds.iter().take(arena.len).enumerate().rev() {
        if *reachable.get(index).ok_or(RefineError::InvalidPredId)? {
            match pred {
                RefPred::And(a, b) | RefPred::Or(a, b) | RefPred::Implies(a, b) => {
                    *reachable.get_mut(usize::from(a.0)).ok_or(RefineError::InvalidPredId)? = true;
                    *reachable.get_mut(usize::from(b.0)).ok_or(RefineError::InvalidPredId)? = true;
                }
                RefPred::Not(a) => *reachable.get_mut(usize::from(a.0)).ok_or(RefineError::InvalidPredId)? = true,
                RefPred::MulEq { lhs, rhs, .. } | RefPred::MulLe { lhs, rhs, .. } => {
                    if let (Some(a), Some(b)) = (lhs.as_constant(), rhs.as_constant()) {
                        if a.checked_mul(b).is_none() {
                            return Ok(make_lean_result(arena, assumptions, goal, LeanReason::SolverCapacityFallback));
                        }
                    }
                }
                RefPred::True | RefPred::False | RefPred::Eq(_, _) | RefPred::Ne(_, _)
                | RefPred::Lt(_, _) | RefPred::Le(_, _) | RefPred::Gt(_, _) | RefPred::Ge(_, _)
                | RefPred::InRange { .. } | RefPred::IsPow2(_) | RefPred::Aligned { .. }
                | RefPred::ModEq { .. } => {}
            }
        }
    }
    let mut flat = [PredId(0); MAX_ASSUMPTIONS];
    let mut flat_len = 0usize;
    let mut seen = [false; MAX_PREDS];
    for &a in assumptions {
        flatten_assumption(arena, a, &mut flat, &mut flat_len, &mut seen)?;
    }
    // Shared goals can expand exponentially under distinct implication contexts.
    // Bound both total visits and live recursion. Exhaustion is sticky across siblings.
    let mut fuel = MAX_PREDS * 16;
    let res = discharge_inner(arena, flat.get(..flat_len).ok_or(RefineError::ArenaFull)?, goal, assumptions, goal, 0, 0, &mut fuel);
    if fuel == 0 {
        return Ok(make_lean_result(arena, assumptions, goal, LeanReason::SolverCapacityFallback));
    }
    Ok(res)
}

fn flatten_assumption(
    arena: &PredArena,
    id: PredId,
    out: &mut [PredId; MAX_ASSUMPTIONS],
    len: &mut usize,
    seen: &mut [bool; MAX_PREDS],
) -> Result<(), RefineError> {
    let pred = arena.get(id).ok_or(RefineError::InvalidPredId)?;
    let index = usize::from(id.0);
    let marked = seen.get_mut(index).ok_or(RefineError::InvalidPredId)?;
    if *marked {
        return Ok(());
    }
    *marked = true;
    match *pred {
        RefPred::And(a, b) => {
            flatten_assumption(arena, a, out, len, seen)?;
            flatten_assumption(arena, b, out, len, seen)?;
        }
        RefPred::True => {}
        RefPred::False
        | RefPred::Eq(_, _)
        | RefPred::Ne(_, _)
        | RefPred::Lt(_, _)
        | RefPred::Le(_, _)
        | RefPred::Gt(_, _)
        | RefPred::Ge(_, _)
        | RefPred::InRange { .. }
        | RefPred::IsPow2(_)
        | RefPred::Aligned { .. }
        | RefPred::ModEq { .. }
        | RefPred::MulEq { .. }
        | RefPred::MulLe { .. }
        | RefPred::Or(_, _)
        | RefPred::Not(_)
        | RefPred::Implies(_, _) => {
            *out.get_mut(*len).ok_or(RefineError::ArenaFull)? = id;
            *len += 1;
        }
    }
    Ok(())
}

fn copy_facts(
    ids: impl Iterator<Item = PredId>,
    out: &mut [PredId; MAX_ASSUMPTIONS],
    seen: &mut [bool; MAX_PREDS],
) -> Option<usize> {
    let mut len = 0;
    for id in ids {
        *out.get_mut(len)? = id;
        *seen.get_mut(usize::from(id.0))? = true;
        len += 1;
    }
    Some(len)
}

fn discharge_inner(
    arena: &PredArena,
    assumptions: &[PredId],
    goal: PredId,
    orig_assumptions: &[PredId],
    orig_goal: PredId,
    split_depth: u8,
    depth: usize,
    fuel: &mut usize,
) -> DischargeResult {
    let capacity = || make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::SolverCapacityFallback);
    if depth >= 24 || *fuel <= 1 {
        *fuel = 0;
        return capacity();
    }
    *fuel -= 1;
    let Some(goal_pred) = arena.get(goal) else {
        *fuel = 0;
        return capacity();
    };

    // Fire each implication at most once per branch. Remove discharged rules
    // so splitting a derived disjunction cannot repeatedly reintroduce it.
    let mut facts = [PredId(0); MAX_ASSUMPTIONS];
    let mut seen = [false; MAX_PREDS];
    let Some(mut len) = copy_facts(assumptions.iter().copied(), &mut facts, &mut seen) else {
        *fuel = 0;
        return capacity();
    };
    let mut i = 0;
    let mut premise_memo = [0u8; MAX_PREDS];
    while i < len {
        let Some(active) = facts.get(..len) else {
            *fuel = 0;
            return capacity();
        };
        if let Some(&RefPred::Implies(p, q)) = active.get(i).and_then(|&id| arena.get(id)) {
            let Some(satisfied) = premise_satisfied(arena, p, active, &seen, &mut premise_memo, fuel, 0) else {
                *fuel = 0;
                return capacity();
            };
            if satisfied {
                len -= 1;
                let Some(&last) = facts.get(len) else {
                    *fuel = 0;
                    return capacity();
                };
                let Some(slot) = facts.get_mut(i) else {
                    *fuel = 0;
                    return capacity();
                };
                *slot = last;
                if flatten_assumption(arena, q, &mut facts, &mut len, &mut seen).is_err() {
                    *fuel = 0;
                    return capacity();
                }
                premise_memo.fill(0);
                i = 0;
                continue;
            }
        }
        i += 1;
    }
    let Some(assumptions) = facts.get(..len) else {
        *fuel = 0;
        return capacity();
    };

    // Split before decomposing goals. Each case may prove a different disjunct.
    {
        for (idx, &id) in assumptions.iter().enumerate() {
            if let Some(&RefPred::Or(left, right)) = arena.get(id) {
                if split_depth >= MAX_CASE_SPLITS {
                    *fuel = 0;
                    return capacity();
                }
                let mut left_assump = [PredId(0); MAX_ASSUMPTIONS];
                let mut left_seen = [false; MAX_PREDS];
                let remaining = assumptions.iter().enumerate()
                    .filter_map(|(j, &id)| (j != idx).then_some(id));
                let Some(mut left_len) = copy_facts(remaining, &mut left_assump, &mut left_seen) else {
                    *fuel = 0;
                    return capacity();
                };
                let mut right_assump = left_assump;
                let mut right_seen = left_seen;
                let mut right_len = left_len;
                if flatten_assumption(arena, left, &mut left_assump, &mut left_len, &mut left_seen).is_err() {
                    *fuel = 0;
                    return capacity();
                }
                if flatten_assumption(arena, right, &mut right_assump, &mut right_len, &mut right_seen).is_err() {
                    *fuel = 0;
                    return capacity();
                }

                let Some(left_facts) = left_assump.get(..left_len) else {
                    *fuel = 0;
                    return capacity();
                };
                let res_l = discharge_inner(
                    arena,
                    left_facts,
                    goal,
                    orig_assumptions,
                    orig_goal,
                    split_depth + 1,
                    depth + 1,
                    fuel,
                );
                let Some(right_facts) = right_assump.get(..right_len) else {
                    *fuel = 0;
                    return capacity();
                };
                let res_r = discharge_inner(
                    arena,
                    right_facts,
                    goal,
                    orig_assumptions,
                    orig_goal,
                    split_depth + 1,
                    depth + 1,
                    fuel,
                );
                return match res_l.conjunction(res_r) {
                    DischargeResult::Proved(_) => DischargeResult::Proved(ProofStep::StructuralRule),
                    DischargeResult::Refuted(cex) => {
                        if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
                            DischargeResult::Refuted(cex)
                        } else {
                            make_lean_result(
                                arena,
                                orig_assumptions,
                                orig_goal,
                                LeanReason::RequiresExternalProof,
                            )
                        }
                    }
                    DischargeResult::NeedsLeanObligation(g) => DischargeResult::NeedsLeanObligation(g),
                };
            }
        }
    }

    // Decompose compound goals before solving atomic cores.
    match *goal_pred {
        RefPred::Implies(p, q) => {
            let mut ext = [PredId(0); MAX_ASSUMPTIONS];
            let mut ext_seen = [false; MAX_PREDS];
            let Some(mut ext_len) = copy_facts(assumptions.iter().copied(), &mut ext, &mut ext_seen) else {
                *fuel = 0;
                return capacity();
            };
            if flatten_assumption(arena, p, &mut ext, &mut ext_len, &mut ext_seen).is_err() {
                *fuel = 0;
                return capacity();
            }
            let Some(extended) = ext.get(..ext_len) else {
                *fuel = 0;
                return capacity();
            };
            return discharge_inner(
                arena,
                extended,
                q,
                orig_assumptions,
                orig_goal,
                split_depth,
                depth + 1,
                fuel,
            );
        }
        RefPred::And(a, b) => {
            let res_a = discharge_inner(arena, assumptions, a, orig_assumptions, orig_goal, split_depth, depth + 1, fuel);
            let res_b = discharge_inner(arena, assumptions, b, orig_assumptions, orig_goal, split_depth, depth + 1, fuel);
            return match res_a.conjunction(res_b) {
                DischargeResult::Proved(_) => DischargeResult::Proved(ProofStep::StructuralRule),
                DischargeResult::Refuted(cex) => {
                    if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
                        DischargeResult::Refuted(cex)
                    } else {
                        make_lean_result(
                            arena,
                            orig_assumptions,
                            orig_goal,
                            LeanReason::RequiresExternalProof,
                        )
                    }
                }
                DischargeResult::NeedsLeanObligation(g) => DischargeResult::NeedsLeanObligation(g),
            };
        }
        RefPred::Or(a, b) => {
            // Visit both sides so a proved left arm cannot mask an exhausted
            // right arm. Atomic capacity failures zero the shared fuel.
            let res_a = discharge_inner(arena, assumptions, a, orig_assumptions, orig_goal, split_depth, depth + 1, fuel);
            let res_b = discharge_inner(arena, assumptions, b, orig_assumptions, orig_goal, split_depth, depth + 1, fuel);
            if *fuel == 0 {
                return capacity();
            }
            if matches!(res_a, DischargeResult::Proved(_)) || matches!(res_b, DischargeResult::Proved(_)) {
                return DischargeResult::Proved(ProofStep::StructuralRule);
            }
            for result in [res_a, res_b] {
                if let DischargeResult::Refuted(cex) = result {
                    if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
                        return DischargeResult::Refuted(cex);
                    }
                }
            }
            return make_lean_result(
                arena,
                orig_assumptions,
                orig_goal,
                LeanReason::RequiresExternalProof,
            );
        }
        RefPred::Not(inner) => {
            if let Some(inverted) = invert_atomic_pred(arena, inner) {
                let result = solve_atomic_goal(
                    arena, assumptions, &inverted, orig_assumptions, orig_goal, split_depth,
                );
                if let DischargeResult::NeedsLeanObligation(g) = result {
                    if g.reason == LeanReason::SolverCapacityFallback {
                        *fuel = 0;
                    }
                }
                return result;
            }
            return solve_negation(arena, assumptions, inner, orig_assumptions, orig_goal, fuel);
        }
        RefPred::True
        | RefPred::False
        | RefPred::Eq(_, _)
        | RefPred::Ne(_, _)
        | RefPred::Lt(_, _)
        | RefPred::Le(_, _)
        | RefPred::Gt(_, _)
        | RefPred::Ge(_, _)
        | RefPred::InRange { .. }
        | RefPred::IsPow2(_)
        | RefPred::Aligned { .. }
        | RefPred::ModEq { .. }
        | RefPred::MulEq { .. }
        | RefPred::MulLe { .. } => {}
    }

    let result = solve_atomic_goal(arena, assumptions, goal_pred, orig_assumptions, orig_goal, split_depth);
    if let DischargeResult::NeedsLeanObligation(g) = result {
        if g.reason == LeanReason::SolverCapacityFallback {
            *fuel = 0;
        }
    }
    result
}

// Keep the graph scratch space out of each recursive frame.
fn premise_satisfied(
    arena: &PredArena,
    id: PredId,
    facts: &[PredId],
    seen: &[bool; MAX_PREDS],
    memo: &mut [u8; MAX_PREDS],
    fuel: &mut usize,
    depth: u8,
) -> Option<bool> {
    if *fuel == 0 {
        return None;
    }
    *fuel -= 1;
    let idx = usize::from(id.0);
    if idx < MAX_PREDS {
        if *seen.get(idx)? {
            return Some(true);
        }
        match *memo.get(idx)? {
            1 => return Some(false),
            2 => return Some(true),
            _ => {}
        }
    }
    if depth >= 24 {
        return None;
    }
    let Some(pred) = arena.get(id) else {
        return Some(false);
    };
    let result = match *pred {
        RefPred::True => true,
        RefPred::And(a, b) => {
            if !premise_satisfied(arena, a, facts, seen, memo, fuel, depth + 1)? {
                false
            } else {
                premise_satisfied(arena, b, facts, seen, memo, fuel, depth + 1)?
            }
        }
        RefPred::False
        | RefPred::Eq(_, _)
        | RefPred::Ne(_, _)
        | RefPred::Lt(_, _)
        | RefPred::Le(_, _)
        | RefPred::Gt(_, _)
        | RefPred::Ge(_, _)
        | RefPred::InRange { .. }
        | RefPred::IsPow2(_)
        | RefPred::Aligned { .. }
        | RefPred::ModEq { .. }
        | RefPred::MulEq { .. }
        | RefPred::MulLe { .. }
        | RefPred::Or(_, _)
        | RefPred::Not(_)
        | RefPred::Implies(_, _) => facts.iter().any(|&fid| arena.get(fid) == Some(pred)),
    };
    if idx < MAX_PREDS {
        *memo.get_mut(idx)? = if result { 2 } else { 1 };
    }
    Some(result)
}

fn solve_negation(
    arena: &PredArena,
    assumptions: &[PredId],
    inner: PredId,
    orig_assumptions: &[PredId],
    orig_goal: PredId,
    fuel: &mut usize,
) -> DischargeResult {
    let capacity = || make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::SolverCapacityFallback);
    // General negation: check if `assumptions && inner` is contradictory.
    let mut ext = [PredId(0); MAX_ASSUMPTIONS];
    let mut ext_seen = [false; MAX_PREDS];
    let Some(mut ext_len) = copy_facts(assumptions.iter().copied(), &mut ext, &mut ext_seen) else {
        *fuel = 0;
        return capacity();
    };
    if flatten_assumption(arena, inner, &mut ext, &mut ext_len, &mut ext_seen).is_err() {
        *fuel = 0;
        return capacity();
    }
    let Some(extended) = ext.get(..ext_len) else {
        *fuel = 0;
        return capacity();
    };
    let ctx = build_solver_context(arena, extended);
    let (unsat, model) = ctx.bellman_ford_check();
    if ctx.exhausted() {
        *fuel = 0;
        return capacity();
    }
    if unsat {
        return DischargeResult::Proved(ProofStep::DifferenceLogic);
    }
    let cex = ctx.model_to_cex(&model);
    if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
        return DischargeResult::Refuted(cex);
    }
    make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::RequiresExternalProof)
}

fn invert_atomic_pred(arena: &PredArena, id: PredId) -> Option<RefPred> {
    let pred = *arena.get(id)?;
    match pred {
        RefPred::True => Some(RefPred::False),
        RefPred::False => Some(RefPred::True),
        RefPred::Eq(a, b) => Some(RefPred::Ne(a, b)),
        RefPred::Ne(a, b) => Some(RefPred::Eq(a, b)),
        RefPred::Lt(a, b) => Some(RefPred::Ge(a, b)),
        RefPred::Le(a, b) => Some(RefPred::Gt(a, b)),
        RefPred::Gt(a, b) => Some(RefPred::Le(a, b)),
        RefPred::Ge(a, b) => Some(RefPred::Lt(a, b)),
        RefPred::Not(inner) => arena.get(inner).copied(),
        RefPred::InRange { .. }
        | RefPred::IsPow2(_)
        | RefPred::Aligned { .. }
        | RefPred::ModEq { .. }
        | RefPred::MulEq { .. }
        | RefPred::MulLe { .. }
        | RefPred::And(_, _)
        | RefPred::Or(_, _)
        | RefPred::Implies(_, _) => None,
    }
}

fn build_solver_context(arena: &PredArena, assumptions: &[PredId]) -> SolverContext {
    let mut ctx = SolverContext::new();
    for &id in assumptions {
        let Some(&pred) = arena.get(id) else {
            ctx.overflowed.set(true);
            return ctx;
        };
        match pred {
            RefPred::Not(inner) => {
                if let Some(inv) = invert_atomic_pred(arena, inner) {
                    ctx.add_atomic(&inv);
                }
            }
            RefPred::True
            | RefPred::False
            | RefPred::Eq(_, _)
            | RefPred::Ne(_, _)
            | RefPred::Lt(_, _)
            | RefPred::Le(_, _)
            | RefPred::Gt(_, _)
            | RefPred::Ge(_, _)
            | RefPred::InRange { .. }
            | RefPred::IsPow2(_)
            | RefPred::Aligned { .. }
            | RefPred::ModEq { .. }
            | RefPred::MulEq { .. }
            | RefPred::MulLe { .. }
            | RefPred::And(_, _)
            | RefPred::Or(_, _)
            | RefPred::Implies(_, _) => {
                ctx.add_atomic(&pred);
            }
        }
    }
    // A disequality rules out equality on either known non-strict bound.
    // Probe only after all ordinary edges have been installed.
    for &id in assumptions {
        let mut pred = arena.get(id).copied();
        if let Some(RefPred::Not(inner)) = pred {
            pred = invert_atomic_pred(arena, inner);
        }
        if let Some(RefPred::Ne(a, b)) = pred {
            let Ok(diff) = a.sub_expr(&b) else {
                ctx.overflowed.set(true);
                return ctx;
            };
            let (Ok(lt), Ok(gt)) = (diff.add_const(1), LinExpr::constant(1).sub_expr(&diff)) else {
                ctx.overflowed.set(true);
                return ctx;
            };
            let le = ctx.is_unsat_with_le_zero(&gt).0;
            let ge = ctx.is_unsat_with_le_zero(&lt).0;
            if le && ge {
                ctx.contradiction = true;
            } else if le {
                ctx.add_lin_le_zero(&lt);
            } else if ge {
                ctx.add_lin_le_zero(&gt);
            }
        }
    }
    ctx
}

fn solve_atomic_goal(
    arena: &PredArena,
    assumptions: &[PredId],
    goal: &RefPred,
    orig_assumptions: &[PredId],
    orig_goal: PredId,
    _split_depth: u8,
) -> DischargeResult {
    let mut ctx = build_solver_context(arena, assumptions);
    let result = solve_in_context(&mut ctx, goal, arena, orig_assumptions, orig_goal);
    if ctx.exhausted() {
        return make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::SolverCapacityFallback);
    }
    if let DischargeResult::NeedsLeanObligation(g) = result {
        if g.reason != LeanReason::SolverCapacityFallback
            && assumptions.iter().any(|&id| arena.get(id) == Some(goal))
        {
            return DischargeResult::Proved(ProofStep::StructuralRule);
        }
    }
    result
}

// Keep all early returns behind the same capacity and arithmetic guard.
fn solve_in_context(
    ctx: &mut SolverContext,
    goal: &RefPred,
    arena: &PredArena,
    orig_assumptions: &[PredId],
    orig_goal: PredId,
) -> DischargeResult {
    // Check if the assumptions themselves are already contradictory.
    let (assump_unsat, base_model) = ctx.bellman_ford_check();
    if assump_unsat {
        return DischargeResult::Proved(ProofStep::ContradictoryAssumptions);
    }

    match *goal {
        RefPred::True => DischargeResult::Proved(ProofStep::ConstantFold),
        RefPred::False => {
            let cex = ctx.model_to_cex(&base_model);
            if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
                DischargeResult::Refuted(cex)
            } else {
                make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::RequiresExternalProof)
            }
        }
        RefPred::Eq(a, b) => {
            let Ok(diff) = a.sub_expr(&b) else {
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::SolverCapacityFallback,
                );
            };
            if diff.as_constant() == Some(0) {
                return DischargeResult::Proved(ProofStep::LinearIdentity);
            }
            if diff.as_constant().is_some() {
                let cex = ctx.model_to_cex(&base_model);
                if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
                    return DischargeResult::Refuted(cex);
                }
            }
            register_expr_vars(ctx, &diff);
            // Prove `diff <= 0` AND `diff >= 0`.
            let Ok(neg_le) = LinExpr::constant(1).sub_expr(&diff) else {
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::SolverCapacityFallback,
                );
            };
            let Ok(neg_ge) = diff.add_const(1) else {
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::SolverCapacityFallback,
                );
            };
            let (le_ok, cex1) = ctx.is_unsat_with_le_zero(&neg_le);
            let (ge_ok, cex2) = ctx.is_unsat_with_le_zero(&neg_ge);
            if le_ok && ge_ok {
                return DischargeResult::Proved(ProofStep::DifferenceLogic);
            }
            let (lo, hi) = ctx.compute_intervals();
            let (d_lo, d_hi) = ctx.eval_interval(&diff, &lo, &hi);
            if d_lo == Some(0) && d_hi == Some(0) {
                return DischargeResult::Proved(ProofStep::IntervalArithmetic);
            }
            if !le_ok && verify_counterexample(arena, orig_assumptions, orig_goal, &cex1) {
                return DischargeResult::Refuted(cex1);
            }
            if !ge_ok && verify_counterexample(arena, orig_assumptions, orig_goal, &cex2) {
                return DischargeResult::Refuted(cex2);
            }
            try_extremal_refute_or_lean(ctx, &diff, &lo, &hi, arena, orig_assumptions, orig_goal)
        }
        RefPred::Ne(a, b) => {
            let Ok(diff) = a.sub_expr(&b) else {
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::SolverCapacityFallback,
                );
            };
            if let Some(c) = diff.as_constant() {
                if c != 0 {
                    return DischargeResult::Proved(ProofStep::LinearIdentity);
                }
                let cex = ctx.model_to_cex(&base_model);
                if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
                    return DischargeResult::Refuted(cex);
                }
            }
            register_expr_vars(ctx, &diff);
            // Add `diff == 0` (both `diff <= 0` and `-diff <= 0`) and test for unsat.
            let mut eq_ctx = ctx.clone_graph_only();
            eq_ctx.add_lin_le_zero(&diff);
            let Ok(neg_diff) = diff.neg_expr() else {
                return make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::SolverCapacityFallback);
            };
            eq_ctx.add_lin_le_zero(&neg_diff);
            let (unsat, model) = eq_ctx.bellman_ford_check();
            if eq_ctx.exhausted() {
                return make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::SolverCapacityFallback);
            }
            if unsat {
                return DischargeResult::Proved(ProofStep::DifferenceLogic);
            }
            let (lo, hi) = ctx.compute_intervals();
            let (d_lo, d_hi) = ctx.eval_interval(&diff, &lo, &hi);
            if d_lo.is_some_and(|v| v > 0) || d_hi.is_some_and(|v| v < 0) {
                return DischargeResult::Proved(ProofStep::IntervalArithmetic);
            }
            let cex = eq_ctx.model_to_cex(&model);
            if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
                return DischargeResult::Refuted(cex);
            }
            make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::RequiresExternalProof)
        }
        RefPred::Le(a, b) => {
            let Ok(diff) = a.sub_expr(&b) else {
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::SolverCapacityFallback,
                );
            };
            solve_le_zero_goal(ctx, &diff, arena, orig_assumptions, orig_goal)
        }
        RefPred::Lt(a, b) => {
            let Ok(diff) = a.sub_expr(&b).and_then(|d| d.add_const(1)) else {
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::SolverCapacityFallback,
                );
            };
            solve_le_zero_goal(ctx, &diff, arena, orig_assumptions, orig_goal)
        }
        RefPred::Ge(a, b) => {
            let Ok(diff) = b.sub_expr(&a) else {
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::SolverCapacityFallback,
                );
            };
            solve_le_zero_goal(ctx, &diff, arena, orig_assumptions, orig_goal)
        }
        RefPred::Gt(a, b) => {
            let Ok(diff) = b.sub_expr(&a).and_then(|d| d.add_const(1)) else {
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::SolverCapacityFallback,
                );
            };
            solve_le_zero_goal(ctx, &diff, arena, orig_assumptions, orig_goal)
        }
        RefPred::InRange { expr, lo, hi } => {
            if lo > hi {
                let cex = ctx.model_to_cex(&base_model);
                if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
                    return DischargeResult::Refuted(cex);
                }
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::RequiresExternalProof,
                );
            }
            let Ok(le_hi) = expr.sub_expr(&LinExpr::constant(hi)) else {
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::SolverCapacityFallback,
                );
            };
            let Ok(ge_lo) = LinExpr::constant(lo).sub_expr(&expr) else {
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::SolverCapacityFallback,
                );
            };
            let r1 = solve_le_zero_goal(ctx, &le_hi, arena, orig_assumptions, orig_goal);
            let r2 = solve_le_zero_goal(ctx, &ge_lo, arena, orig_assumptions, orig_goal);
            r1.conjunction(r2)
        }
        RefPred::IsPow2(expr) => {
            register_expr_vars(ctx, &expr);
            if let Some(c) = expr.as_constant() {
                if is_const_pow2(c) {
                    return DischargeResult::Proved(ProofStep::ConstantFold);
                }
                let cex = ctx.model_to_cex(&base_model);
                if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
                    return DischargeResult::Refuted(cex);
                }
            }
            if ctx.is_known_pow2(&expr) {
                return DischargeResult::Proved(ProofStep::Pow2Preservation);
            }
            let cex = ctx.model_to_cex(&base_model);
            if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
                return DischargeResult::Refuted(cex);
            }
            make_lean_result(
                arena,
                orig_assumptions,
                orig_goal,
                LeanReason::IncompleteModularOrPow2,
            )
        }
        RefPred::Aligned { expr, align } => {
            if align == 0 {
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::IncompleteModularOrPow2,
                );
            }
            solve_mod_goal(
                ctx,
                &expr,
                i128::from(align),
                0,
                ProofStep::AlignmentPreservation,
                &base_model,
                arena,
                orig_assumptions,
                orig_goal,
            )
        }
        RefPred::ModEq {
            expr,
            modulus,
            remainder,
        } => {
            if modulus <= 0 {
                return make_lean_result(
                    arena,
                    orig_assumptions,
                    orig_goal,
                    LeanReason::IncompleteModularOrPow2,
                );
            }
            solve_mod_goal(
                ctx,
                &expr,
                modulus,
                remainder.rem_euclid(modulus),
                ProofStep::ModularArithmetic,
                &base_model,
                arena,
                orig_assumptions,
                orig_goal,
            )
        }
        RefPred::MulEq { lhs, rhs, target } => {
            if let (Some(a), Some(b), Some(t)) =
                (lhs.as_constant(), rhs.as_constant(), target.as_constant())
            {
                let Some(prod) = a.checked_mul(b) else {
                    return make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::SolverCapacityFallback);
                };
                if prod == t {
                    return DischargeResult::Proved(ProofStep::ConstantFold);
                }
                let cex = ctx.model_to_cex(&base_model);
                if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
                    return DischargeResult::Refuted(cex);
                }
            }
            // Nonlinear goal -> delegate cleanly to Lean 4 (`BlazeSemantics`).
            make_lean_result(
                arena,
                orig_assumptions,
                orig_goal,
                LeanReason::NonlinearArithmetic,
            )
        }
        RefPred::MulLe { lhs, rhs, bound } => {
            if let (Some(a), Some(b), Some(bnd)) =
                (lhs.as_constant(), rhs.as_constant(), bound.as_constant())
            {
                let Some(prod) = a.checked_mul(b) else {
                    return make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::SolverCapacityFallback);
                };
                if prod <= bnd {
                    return DischargeResult::Proved(ProofStep::ConstantFold);
                }
                let cex = ctx.model_to_cex(&base_model);
                if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
                    return DischargeResult::Refuted(cex);
                }
            }
            make_lean_result(
                arena,
                orig_assumptions,
                orig_goal,
                LeanReason::NonlinearArithmetic,
            )
        }
        RefPred::And(_, _) | RefPred::Or(_, _) | RefPred::Not(_) | RefPred::Implies(_, _) => {
            make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::RequiresExternalProof)
        }
    }
}

fn solve_le_zero_goal(
    ctx: &mut SolverContext,
    diff: &LinExpr,
    arena: &PredArena,
    orig_assumptions: &[PredId],
    orig_goal: PredId,
) -> DischargeResult {
    if let Some(c) = diff.as_constant() {
        if c <= 0 {
            return DischargeResult::Proved(ProofStep::ConstantFold);
        }
        let (_, base_model) = ctx.bellman_ford_check();
        let cex = ctx.model_to_cex(&base_model);
        if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
            return DischargeResult::Refuted(cex);
        }
        return make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::RequiresExternalProof);
    }

    register_expr_vars(ctx, diff);

    // 1. Difference-logic refutation of negated goal `diff >= 1` (`1 - diff <= 0`).
    let Ok(neg_goal_le) = LinExpr::constant(1).sub_expr(diff) else {
        // A refutation of the other range bound must not hide exhaustion.
        ctx.overflowed.set(true);
        return make_lean_result(arena, orig_assumptions, orig_goal, LeanReason::SolverCapacityFallback);
    };
    let (unsat, cex) = ctx.is_unsat_with_le_zero(&neg_goal_le);
    if unsat {
        return DischargeResult::Proved(ProofStep::DifferenceLogic);
    }
    if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
        return DischargeResult::Refuted(cex);
    }

    // 2. Interval propagation over multi-variable linear expressions (e.g. `a + b <= u32::MAX`).
    let (lo, hi) = ctx.compute_intervals();
    let (_, max_diff) = ctx.eval_interval(diff, &lo, &hi);
    if max_diff.is_some_and(|m| m <= 0) {
        return DischargeResult::Proved(ProofStep::IntervalArithmetic);
    }

    // 3. Try maximizing `diff` at feasible interval corners for a verified counterexample.
    try_extremal_refute_or_lean(ctx, diff, &lo, &hi, arena, orig_assumptions, orig_goal)
}

fn try_extremal_refute_or_lean(
    ctx: &SolverContext,
    diff: &LinExpr,
    lo: &[Option<i128>; MAX_DIFF_VARS],
    hi: &[Option<i128>; MAX_DIFF_VARS],
    arena: &PredArena,
    orig_assumptions: &[PredId],
    orig_goal: PredId,
) -> DischargeResult {
    let (_, base_model) = ctx.bellman_ford_check();
    let base_cex = ctx.model_to_cex(&base_model);
    if verify_counterexample(arena, orig_assumptions, orig_goal, &base_cex) {
        return DischargeResult::Refuted(base_cex);
    }

    // Candidate maximizing `diff`: pick `hi[v]` when coeff > 0, `lo[v]` when coeff < 0.
    let mut corner = base_cex;
    for (v, coeff) in diff.terms() {
        if let Some(node) = ctx.find_var_node(v) {
            let slot = usize::from(node) - 1;
            let chosen = if coeff > 0 {
                hi.get(slot).copied().flatten().unwrap_or_else(|| base_cex.get_or_zero(v).saturating_add(1_000_000))
            } else {
                lo.get(slot).copied().flatten().unwrap_or_else(|| base_cex.get_or_zero(v).saturating_sub(1_000_000))
            };
            corner.set(v, chosen);
        }
    }
    if verify_counterexample(arena, orig_assumptions, orig_goal, &corner) {
        return DischargeResult::Refuted(corner);
    }

    make_lean_result(
        arena,
        orig_assumptions,
        orig_goal,
        ctx_fallback_reason(ctx, LeanReason::RequiresExternalProof),
    )
}

fn solve_mod_goal(
    ctx: &mut SolverContext,
    expr: &LinExpr,
    modulus: i128,
    target_rem: i128,
    proved_step: ProofStep,
    base_model: &[i128; MAX_DIFF_NODES],
    arena: &PredArena,
    orig_assumptions: &[PredId],
    orig_goal: PredId,
) -> DischargeResult {
    register_expr_vars(ctx, expr);
    if let Some(c) = expr.as_constant() {
        if c.rem_euclid(modulus) == target_rem {
            return DischargeResult::Proved(ProofStep::ConstantFold);
        }
        let cex = ctx.model_to_cex(base_model);
        if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
            return DischargeResult::Refuted(cex);
        }
    }

    let intervals = ctx.compute_intervals();
    if ctx.resolve_mod(expr, modulus, &intervals) == Some(target_rem) {
        return DischargeResult::Proved(proved_step);
    }

    let cex = ctx.model_to_cex(base_model);
    if verify_counterexample(arena, orig_assumptions, orig_goal, &cex) {
        return DischargeResult::Refuted(cex);
    }

    // Try snapping each variable with a modular constraint to a satisfying residue >= base value.
    if ctx.mod_count > 0 {
        let mut snapped = cex;
        for fact in ctx.mod_facts.iter().take(ctx.mod_count) {
            // record_mod stores positive moduli and canonical residues.
            if let Some(v) = fact.expr.as_single_var() {
                let cur = snapped.get_or_zero(v);
                let cur_rem = cur.rem_euclid(fact.modulus);
                let delta = (fact.remainder - cur_rem).rem_euclid(fact.modulus);
                snapped.set(v, cur.saturating_add(delta));
            }
        }
        if verify_counterexample(arena, orig_assumptions, orig_goal, &snapped) {
            return DischargeResult::Refuted(snapped);
        }
    }

    // Try shifting a single unconstrained variable by +1 to find a concrete misalignment witness.
    if let Some(&v0) = expr.vars().first() {
        let mut shifted = cex;
        shifted.set(v0, shifted.get_or_zero(v0).saturating_add(1));
        if verify_counterexample(arena, orig_assumptions, orig_goal, &shifted) {
            return DischargeResult::Refuted(shifted);
        }
    }

    make_lean_result(
        arena,
        orig_assumptions,
        orig_goal,
        ctx_fallback_reason(ctx, LeanReason::IncompleteModularOrPow2),
    )
}

// ---------------------------------------------------------------------------
// Counterexample Verification (Soundness Guard)
// ---------------------------------------------------------------------------

/// Verifies that `cex` satisfies every assumption and falsifies `goal`.
#[must_use]
pub fn verify_counterexample(
    arena: &PredArena,
    assumptions: &[PredId],
    goal: PredId,
    cex: &Counterexample,
) -> bool {
    if arena.capacity_exceeded || cex.overflowed || assumptions.len() > MAX_ASSUMPTIONS {
        return false;
    }
    // Arena allocation is topological. Evaluate every node at most once, retaining
    // unknown for overflow without invalidating unrelated predicates.
    let mut values = [None; MAX_PREDS];
    for (index, pred) in arena.preds.iter().take(arena.len).enumerate() {
        let result = eval_pred(pred, cex, &values);
        let Some(slot) = values.get_mut(index) else {
            return false;
        };
        *slot = result;
    }
    for &a in assumptions {
        if values.get(usize::from(a.0)) != Some(&Some(true)) {
            return false;
        }
    }
    values.get(usize::from(goal.0)) == Some(&Some(false))
}

fn eval_pred(pred: &RefPred, cex: &Counterexample, values: &[Option<bool>; MAX_PREDS]) -> Option<bool> {
    match *pred {
        RefPred::True => Some(true),
        RefPred::False => Some(false),
        RefPred::Eq(a, b) => Some(a.eval(cex)? == b.eval(cex)?),
        RefPred::Ne(a, b) => Some(a.eval(cex)? != b.eval(cex)?),
        RefPred::Lt(a, b) => Some(a.eval(cex)? < b.eval(cex)?),
        RefPred::Le(a, b) => Some(a.eval(cex)? <= b.eval(cex)?),
        RefPred::Gt(a, b) => Some(a.eval(cex)? > b.eval(cex)?),
        RefPred::Ge(a, b) => Some(a.eval(cex)? >= b.eval(cex)?),
        RefPred::InRange { expr, lo, hi } => {
            let v = expr.eval(cex)?;
            Some((lo..=hi).contains(&v))
        }
        RefPred::IsPow2(expr) => Some(is_const_pow2(expr.eval(cex)?)),
        RefPred::Aligned { expr, align } => {
            if align == 0 {
                return None;
            }
            Some(expr.eval(cex)?.rem_euclid(i128::from(align)) == 0)
        }
        RefPred::ModEq {
            expr,
            modulus,
            remainder,
        } => {
            if modulus <= 0 {
                return None;
            }
            Some(expr.eval(cex)?.rem_euclid(modulus) == remainder.rem_euclid(modulus))
        }
        RefPred::MulEq { lhs, rhs, target } => {
            let prod = lhs.eval(cex)?.checked_mul(rhs.eval(cex)?)?;
            Some(prod == target.eval(cex)?)
        }
        RefPred::MulLe { lhs, rhs, bound } => {
            let prod = lhs.eval(cex)?.checked_mul(rhs.eval(cex)?)?;
            Some(prod <= bound.eval(cex)?)
        }
        RefPred::And(a, b) => Some(values.get(usize::from(a.0)).copied().flatten()? & values.get(usize::from(b.0)).copied().flatten()?),
        RefPred::Or(a, b) => Some(values.get(usize::from(a.0)).copied().flatten()? | values.get(usize::from(b.0)).copied().flatten()?),
        RefPred::Not(a) => Some(!values.get(usize::from(a.0)).copied().flatten()?),
        RefPred::Implies(a, b) => {
            let pa = values.get(usize::from(a.0)).copied().flatten()?;
            let pb = values.get(usize::from(b.0)).copied().flatten()?;
            Some(!pa || pb)
        }
    }
}

// ---------------------------------------------------------------------------
// Lean 4 Obligation Metadata & Formatting
// ---------------------------------------------------------------------------

fn compute_obligation_name(
    arena: &PredArena,
    assumptions: &[PredId],
    goal: PredId,
) -> ([u8; 48], u8, u64) {
    // The arena is topologically ordered. Hash each node once, independently
    // of its index and whether its children are shared or duplicated.
    let mut hashes = [0u64; MAX_PREDS];
    for (index, pred) in arena.preds.iter().take(arena.len).enumerate() {
        let digest = hash_pred(pred, &hashes);
        if let Some(slot) = hashes.get_mut(index) {
            *slot = digest;
        }
    }
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for &a in assumptions {
        hash = mix_child(hash, a, &hashes);
    }
    hash = mix_child(hash, goal, &hashes);

    let mut name_buf = [0u8; 48];
    let prefix = b"blaze_qtt_obligation_";
    let mut pos = 0usize;
    let hex = hash.to_be_bytes().into_iter().flat_map(|b| [b >> 4, b & 15])
        .map(|digit| if digit < 10 { b'0' + digit } else { b'a' + (digit - 10) });
    for (slot, byte) in name_buf.iter_mut().zip(prefix.iter().copied().chain(hex)) {
        *slot = byte;
        pos += 1;
    }
    let theorem_name_len = u8::try_from(pos).unwrap_or(48);
    (name_buf, theorem_name_len, hash)
}

fn make_lean_result(
    arena: &PredArena,
    assumptions: &[PredId],
    goal: PredId,
    reason: LeanReason,
) -> DischargeResult {
    let (name_buf, theorem_name_len, hash) = compute_obligation_name(arena, assumptions, goal);
    let assumption_count = u8::try_from(assumptions.len()).unwrap_or(u8::MAX);

    DischargeResult::NeedsLeanObligation(LeanGoal {
        goal_pred: goal,
        reason,
        assumption_count,
        obligation_hash: hash,
        theorem_name: name_buf,
        theorem_name_len,
    })
}

fn fnv_mix(mut h: u64, byte: u8) -> u64 {
    h ^= u64::from(byte);
    h.wrapping_mul(0x0000_0100_0000_01b3)
}

fn fnv_mix_i128(mut h: u64, val: i128) -> u64 {
    for b in val.to_le_bytes() {
        h = fnv_mix(h, b);
    }
    h
}

fn hash_lin(mut h: u64, expr: &LinExpr) -> u64 {
    h = fnv_mix_i128(fnv_mix(h, expr.len), expr.constant);
    for (var, coeff) in expr.terms() {
        for b in var.0.to_le_bytes() {
            h = fnv_mix(h, b);
        }
        h = fnv_mix_i128(h, coeff);
    }
    h
}

fn mix_child(mut h: u64, id: PredId, hashes: &[u64; MAX_PREDS]) -> u64 {
    for byte in hashes.get(usize::from(id.0)).copied().unwrap_or_default().to_le_bytes() {
        h = fnv_mix(h, byte);
    }
    h
}

fn hash_pred(pred: &RefPred, hashes: &[u64; MAX_PREDS]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    match *pred {
        RefPred::True => fnv_mix(h, 1),
        RefPred::False => fnv_mix(h, 2),
        RefPred::Eq(a, b) => hash_lin(hash_lin(fnv_mix(h, 3), &a), &b),
        RefPred::Ne(a, b) => hash_lin(hash_lin(fnv_mix(h, 4), &a), &b),
        RefPred::Lt(a, b) => hash_lin(hash_lin(fnv_mix(h, 5), &a), &b),
        RefPred::Le(a, b) => hash_lin(hash_lin(fnv_mix(h, 6), &a), &b),
        RefPred::Gt(a, b) => hash_lin(hash_lin(fnv_mix(h, 7), &a), &b),
        RefPred::Ge(a, b) => hash_lin(hash_lin(fnv_mix(h, 8), &a), &b),
        RefPred::InRange { expr, lo, hi } => {
            h = fnv_mix(h, 9);
            h = hash_lin(h, &expr);
            h = fnv_mix_i128(h, lo);
            fnv_mix_i128(h, hi)
        }
        RefPred::IsPow2(e) => hash_lin(fnv_mix(h, 10), &e),
        RefPred::Aligned { expr, align } => {
            h = hash_lin(fnv_mix(h, 11), &expr);
            fnv_mix_i128(h, i128::from(align))
        }
        RefPred::ModEq {
            expr,
            modulus,
            remainder,
        } => {
            h = hash_lin(fnv_mix(h, 12), &expr);
            h = fnv_mix_i128(h, modulus);
            fnv_mix_i128(h, remainder)
        }
        RefPred::MulEq { lhs, rhs, target } => {
            h = hash_lin(fnv_mix(h, 13), &lhs);
            h = hash_lin(h, &rhs);
            hash_lin(h, &target)
        }
        RefPred::MulLe { lhs, rhs, bound } => {
            h = hash_lin(fnv_mix(h, 14), &lhs);
            h = hash_lin(h, &rhs);
            hash_lin(h, &bound)
        }
        RefPred::And(a, b) => mix_child(mix_child(fnv_mix(h, 15), a, hashes), b, hashes),
        RefPred::Or(a, b) => mix_child(mix_child(fnv_mix(h, 16), a, hashes), b, hashes),
        RefPred::Not(a) => mix_child(fnv_mix(h, 17), a, hashes),
        RefPred::Implies(a, b) => mix_child(mix_child(fnv_mix(h, 18), a, hashes), b, hashes),
    }
}

fn insert_unique_var(vars: &mut [VarId; MAX_DIFF_VARS], count: &mut usize, var: VarId) {
    if *count > vars.len() {
        return;
    }
    if vars.iter().take(*count).any(|&id| id == var) {
        return;
    }
    if let Some(slot) = vars.get_mut(*count) {
        *slot = var;
    }
    // One past capacity signals that a binder would be missing.
    *count += 1;
}

fn collect_lin_vars(expr: &LinExpr, vars: &mut [VarId; MAX_DIFF_VARS], count: &mut usize) {
    for &var in expr.vars() {
        insert_unique_var(vars, count, var);
    }
}

fn collect_pred_vars(
    arena: &PredArena,
    id: PredId,
    vars: &mut [VarId; MAX_DIFF_VARS],
    count: &mut usize,
    visited: &mut [bool; MAX_PREDS],
) {
    let index = usize::from(id.0);
    let Some((marked, pred)) = visited.get_mut(index).zip(arena.get(id)) else {
        *count = MAX_DIFF_VARS + 1;
        return;
    };
    if *marked {
        return;
    }
    *marked = true;
    match pred {
        RefPred::True | RefPred::False => {}
        RefPred::Eq(a, b)
        | RefPred::Ne(a, b)
        | RefPred::Lt(a, b)
        | RefPred::Le(a, b)
        | RefPred::Gt(a, b)
        | RefPred::Ge(a, b) => {
            collect_lin_vars(a, vars, count);
            collect_lin_vars(b, vars, count);
        }
        RefPred::InRange { expr, .. }
        | RefPred::IsPow2(expr)
        | RefPred::Aligned { expr, .. }
        | RefPred::ModEq { expr, .. } => {
            collect_lin_vars(expr, vars, count);
        }
        RefPred::MulEq { lhs, rhs, target } => {
            collect_lin_vars(lhs, vars, count);
            collect_lin_vars(rhs, vars, count);
            collect_lin_vars(target, vars, count);
        }
        RefPred::MulLe { lhs, rhs, bound } => {
            collect_lin_vars(lhs, vars, count);
            collect_lin_vars(rhs, vars, count);
            collect_lin_vars(bound, vars, count);
        }
        RefPred::And(a, b) | RefPred::Or(a, b) | RefPred::Implies(a, b) => {
            collect_pred_vars(arena, *a, vars, count, visited);
            collect_pred_vars(arena, *b, vars, count, visited);
        }
        RefPred::Not(a) => {
            collect_pred_vars(arena, *a, vars, count, visited);
        }
    }
}

fn is_valid_lean_ident(s: &str) -> bool {
    let bytes = s.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if bytes.starts_with(b"__") {
        return false;
    }
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    for &b in bytes {
        if !(b.is_ascii_alphanumeric() || b == b'_') {
            return false;
        }
    }
    true
}

fn push_var_name(buf: &mut LeanObligationBuf, var: VarId, names: &VarNames) {
    // A numeric prefix keeps keywords, constants and generated binders disjoint.
    buf.push_str("__v");
    buf.push_u64(u64::from(var.0));
    if let Some(name) = names.get(var) {
        buf.push_byte(b'_');
        buf.push_str(name);
    }
}

fn format_lin_lean(buf: &mut LeanObligationBuf, expr: &LinExpr, names: &VarNames) {
    let n = usize::from(expr.len);
    if n == 0 {
        buf.push_byte(b'(');
        buf.push_i128(expr.constant);
        buf.push_str(" : Int)");
        return;
    }
    let mut first = true;
    for (var, coeff) in expr.terms() {
        if !first {
            if coeff >= 0 {
                buf.push_str(" + ");
            } else {
                buf.push_str(" - ");
            }
        } else if coeff < 0 {
            buf.push_byte(b'-');
        }
        let abs_c = coeff.unsigned_abs();
        if abs_c != 1 {
            buf.push_u128(abs_c);
            buf.push_str(" * ");
        }
        push_var_name(buf, var, names);
        first = false;
    }
    if expr.constant != 0 {
        if expr.constant > 0 {
            buf.push_str(" + ");
            buf.push_u128(expr.constant.unsigned_abs());
        } else {
            buf.push_str(" - ");
            buf.push_u128(expr.constant.unsigned_abs());
        }
    }
}

fn format_pred_lean(
    buf: &mut LeanObligationBuf,
    arena: &PredArena,
    id: PredId,
    names: &VarNames,
    depth: usize,
) {
    if buf.truncated || depth >= MAX_PREDS {
        buf.truncated = true;
        return;
    }
    let Some(pred) = arena.get(id) else {
        buf.truncated = true;
        return;
    };
    match pred {
        RefPred::True => buf.push_str("True"),
        RefPred::False => buf.push_str("False"),
        RefPred::Eq(a, b) => format_cmp_lean(buf, a, " = ", b, names),
        RefPred::Ne(a, b) => {
            buf.push_str("Not (");
            format_cmp_lean(buf, a, " = ", b, names);
            buf.push_byte(b')');
        }
        RefPred::Lt(a, b) => format_cmp_lean(buf, a, " < ", b, names),
        RefPred::Le(a, b) => format_cmp_lean(buf, a, " <= ", b, names),
        RefPred::Gt(a, b) => format_cmp_lean(buf, a, " > ", b, names),
        RefPred::Ge(a, b) => format_cmp_lean(buf, a, " >= ", b, names),
        RefPred::InRange { expr, lo, hi } => {
            buf.push_i128(*lo);
            buf.push_str(" <= ");
            format_lin_lean(buf, expr, names);
            buf.push_str(" ∧ ");
            format_lin_lean(buf, expr, names);
            buf.push_str(" <= ");
            buf.push_i128(*hi);
        }
        RefPred::IsPow2(expr) => {
            buf.push_str("∃ (__pow2_k : Nat), ");
            format_lin_lean(buf, expr, names);
            buf.push_str(" = Int.ofNat (2 ^ __pow2_k)");
        }
        RefPred::Aligned { expr, align } => {
            if *align == 0 {
                buf.truncated = true;
                return;
            }
            buf.push_byte(b'(');
            format_lin_lean(buf, expr, names);
            buf.push_str(") % ");
            buf.push_u64(*align);
            buf.push_str(" = 0");
        }
        RefPred::ModEq {
            expr,
            modulus,
            remainder,
        } => {
            if *modulus <= 0 {
                buf.truncated = true;
                return;
            }
            buf.push_byte(b'(');
            format_lin_lean(buf, expr, names);
            buf.push_str(") % ");
            buf.push_i128(*modulus);
            buf.push_str(" = ");
            buf.push_i128(remainder.rem_euclid(*modulus));
        }
        RefPred::MulEq { lhs, rhs, target } => {
            buf.push_byte(b'(');
            format_lin_lean(buf, lhs, names);
            buf.push_str(") * (");
            format_lin_lean(buf, rhs, names);
            buf.push_str(") = ");
            format_lin_lean(buf, target, names);
        }
        RefPred::MulLe { lhs, rhs, bound } => {
            buf.push_byte(b'(');
            format_lin_lean(buf, lhs, names);
            buf.push_str(") * (");
            format_lin_lean(buf, rhs, names);
            buf.push_str(") <= ");
            format_lin_lean(buf, bound, names);
        }
        RefPred::And(a, b) => {
            buf.push_byte(b'(');
            format_pred_lean(buf, arena, *a, names, depth + 1);
            buf.push_str(") ∧ (");
            format_pred_lean(buf, arena, *b, names, depth + 1);
            buf.push_byte(b')');
        }
        RefPred::Or(a, b) => {
            buf.push_byte(b'(');
            format_pred_lean(buf, arena, *a, names, depth + 1);
            buf.push_str(") ∨ (");
            format_pred_lean(buf, arena, *b, names, depth + 1);
            buf.push_byte(b')');
        }
        RefPred::Not(a) => {
            buf.push_str("Not (");
            format_pred_lean(buf, arena, *a, names, depth + 1);
            buf.push_byte(b')');
        }
        RefPred::Implies(a, b) => {
            buf.push_byte(b'(');
            format_pred_lean(buf, arena, *a, names, depth + 1);
            buf.push_str(") -> (");
            format_pred_lean(buf, arena, *b, names, depth + 1);
            buf.push_byte(b')');
        }
    }
}

fn format_cmp_lean(
    buf: &mut LeanObligationBuf,
    a: &LinExpr,
    op: &str,
    b: &LinExpr,
    names: &VarNames,
) {
    format_lin_lean(buf, a, names);
    buf.push_str(op);
    format_lin_lean(buf, b, names);
}
