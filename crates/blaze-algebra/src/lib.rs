//! `blaze-algebra` (`bstd::algebra`): zero-dependency, `#![no_std]`, `#![blaze::sans_io]`
//! symbolic algebra, memoized DAG symbolic differentiation, bounded e-graph equality saturation,
//! symbolic equation solving, and `const fn` compile-time expression graphs.
//!
//! - [`ExprGraph`]: hash-consed expression DAG over an explicit caller-supplied `Allocator`,
//!   sharing identical subexpressions so derivatives stay O(|V|) instead of blowing up.
//! - [`Sym`]: ergonomic tracing handle implementing `+`, `-`, `*`, `/` and `.sin()`, `.cos()`,
//!   `.exp()`, `.ln()`, `.sqrt()`, `.pow(...)` directly onto an [`ExprGraph`].
//! - [`diff`]: memoized DAG symbolic differentiation (`diff`, `nth_diff`, `grad`, `hessian`,
//!   `taylor`) verified against an independent forward-mode [`Dual`] oracle.
//! - [`egraph`]: bounded equality-saturation simplifier (identities, constant folding, factoring,
//!   `sin²(x) + cos²(x) = 1`, `ln(exp(x)) = x`) with cost-model DAG extraction.
//! - [`solve`]: symbolic equation solver (`solve_for`: structural isolation + exact linear &
//!   quadratic symbolic roots).
//! - [`comptime`]: fixed-capacity `const fn` [`ConstGraph`] for compile-time symbolic
//!   differentiation and simplification today with zero heap allocation.
//! - [`emit`]: precedence-aware infix formatter and CSE SSA Rust function code emitter.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes, core_float_math)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

#[cfg(test)]
extern crate std;

pub mod comptime;
pub mod diff;
pub mod egraph;
pub mod emit;
pub mod interval;
pub mod poly;
pub mod rules;
pub mod solve;

#[cfg(test)]
mod tests;

use core::alloc::Allocator;
use core::cell::RefCell;
use core::fmt;
use core::ops::{Add, Div, Mul, Neg, Sub};

use blaze_hash::{FixedState, Map, MapOpts, OrderSet, OrderSetOpts};
use blaze_own::{Erased, LinearGuard, String as OwnString, Vec as OwnVec, cap, replace_linear};

pub use comptime::{ConstExpr, ConstGraph};
pub use diff::{
    AlgebraPlant, Dual, active_vars, diff, eval_dual, grad, grad_reverse, grad_reverse_with_plant,
    hessian, hvp, jacobian, jvp, nth_diff, taylor,
};
pub use egraph::{
    CostModel, EGraph, PatNode, RewriteMode, RewriteRule, SimplifyOpts, SimplifyStats, expr_cost,
    expr_cost_with, simplify, simplify_with, simplify_with_rules,
};
pub use emit::{emit_rust_fn, emit_rust_multi_fn, format_expr};
pub use interval::{Interval, eval_interval, eval_intervals, prune_branches};
pub use poly::{
    Monomial, Poly, PolyError, PolyPlant, Rat, expr_to_poly, poly_to_expr, simplify_poly_expr,
};
pub use rules::{
    AlgebraicRule, DERIV_RULES, DerivRule, STANDARD_REWRITE_RULES, export_lean_theorems,
    standard_rewrite_rules,
};
pub use solve::{
    NewtonOpts, NewtonResult, Solution, eval_newton, newton_step, solve_for, solve_linear_system,
};

/// Typed variable index inside an [`ExprGraph`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct VarId(pub u32);

impl fmt::Debug for VarId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Var#{}", self.0)
    }
}

/// Typed expression node index inside an [`ExprGraph`] (hash-consed DAG handle).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(transparent)]
pub struct ExprId(pub u32);

impl fmt::Debug for ExprId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Expr#{}", self.0)
    }
}

/// Typed error returned by `blaze-algebra` operations (`errors-name-the-thing`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AlgebraError {
    /// Referenced a [`VarId`] outside the provided evaluation environment.
    UnknownVar { var: VarId, env_len: usize },
    /// Referenced an [`ExprId`] outside this graph's node arena.
    InvalidExpr { expr: ExprId, node_count: usize },
    /// Fixed-capacity `ConstGraph` exceeded its node budget (`bounded-progress`).
    ConstCapacityExceeded { capacity: usize },
    /// A graph operation reached its work, output, or allocation limit.
    SaturationBoundHit { limit: usize },
}

impl fmt::Display for AlgebraError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::UnknownVar { var, env_len } => {
                write!(f, "variable {var:?} out of bounds for environment of length {env_len}")
            }
            Self::InvalidExpr { expr, node_count } => {
                write!(f, "expression {expr:?} out of bounds for graph of {node_count} nodes")
            }
            Self::ConstCapacityExceeded { capacity } => {
                write!(f, "ConstGraph exceeded fixed node capacity {capacity}")
            }
            Self::SaturationBoundHit { limit } => {
                write!(f, "algebra operation reached bound {limit}")
            }
        }
    }
}

impl core::error::Error for AlgebraError {}

/// Preserve IEEE-754 bits, including both zeros, and map all NaNs to one quiet NaN.
#[inline]
pub const fn canonical_f64_bits(v: f64) -> u64 {
    canonical_f64(v).to_bits()
}

// A folded constant and a computed root must have identical observable bits.
// No DAG operation inspects NaN payloads, so normalize only at the boundary.
#[inline]
const fn canonical_f64(v: f64) -> f64 {
    if v.is_nan() { f64::NAN } else { v }
}

/// Lossless `u32 -> usize` index conversion (saturating to `usize::MAX` on 16-bit targets).
#[inline]
pub(crate) const fn u32_to_usize(v: u32) -> usize {
    let [a, b, c, d] = v.to_le_bytes();
    #[cfg(target_pointer_width = "16")]
    return if c == 0 && d == 0 { usize::from_le_bytes([a, b]) } else { usize::MAX };
    #[cfg(target_pointer_width = "32")]
    return usize::from_le_bytes([a, b, c, d]);
    #[cfg(target_pointer_width = "64")]
    return usize::from_le_bytes([a, b, c, d, 0, 0, 0, 0]);
}

/// All arenas reserve u32::MAX for failed insertions. Const graphs cannot use TryFrom.
#[inline]
pub(crate) const fn usize_to_u32(v: usize) -> u32 {
    #[cfg(target_pointer_width = "16")]
    {
        let [a, b] = v.to_le_bytes();
        u32::from_le_bytes([a, b, 0, 0])
    }
    #[cfg(not(target_pointer_width = "16"))]
    {
        if v >= u32_to_usize(u32::MAX) {
            return u32::MAX;
        }
        let [a, b, c, d, ..] = v.to_le_bytes();
        u32::from_le_bytes([a, b, c, d])
    }
}

const INITIAL_CAPACITY: usize = 4096;

/// One operation node in a hash-consed [`ExprGraph`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Op {
    /// Constant `f64` stored using [`canonical_f64_bits`].
    Const(u64),
    /// Named symbolic variable.
    Var(VarId),
    Neg(ExprId),
    Add(ExprId, ExprId),
    Sub(ExprId, ExprId),
    Mul(ExprId, ExprId),
    Div(ExprId, ExprId),
    Pow(ExprId, ExprId),
    Sin(ExprId),
    Cos(ExprId),
    Tan(ExprId),
    Exp(ExprId),
    Ln(ExprId),
    Sqrt(ExprId),
    Tanh(ExprId),
    Abs(ExprId),
    /// Piecewise branch: `if cond > 0.0 { then_val } else { else_val }`.
    /// Enables differentiable `relu`, `max`, `min`, `clamp`, and piecewise CAD/physics fields.
    Select(ExprId, ExprId, ExprId),
    /// Fused multiply-add: `a.mul_add(b, c)` (`a * b + c` in one IEEE-754 rounding step).
    Fma(ExprId, ExprId, ExprId),
}

impl Op {
    #[inline]
    pub const fn const_f64(v: f64) -> Self {
        Self::Const(canonical_f64_bits(v))
    }

    #[inline]
    pub const fn as_const(self) -> Option<f64> {
        match self {
            Self::Const(bits) => Some(f64::from_bits(bits)),
            Self::Var(_) | Self::Neg(_) | Self::Add(..) | Self::Sub(..) | Self::Mul(..)
            | Self::Div(..) | Self::Pow(..) | Self::Sin(_) | Self::Cos(_) | Self::Tan(_)
            | Self::Exp(_) | Self::Ln(_) | Self::Sqrt(_) | Self::Tanh(_) | Self::Abs(_)
            | Self::Select(..) | Self::Fma(..) => None,
        }
    }

    // Check before normalization so even an identity cannot hide a failed child insertion.
    const fn validate_children(self, node_count: usize) -> Result<(), AlgebraError> {
        let expr = match self {
            Self::Const(_) | Self::Var(_) => return Ok(()),
            Self::Neg(a) | Self::Sin(a) | Self::Cos(a) | Self::Tan(a) | Self::Exp(a)
            | Self::Ln(a) | Self::Sqrt(a) | Self::Tanh(a) | Self::Abs(a) => a,
            Self::Add(a, b) | Self::Sub(a, b) | Self::Mul(a, b) | Self::Div(a, b)
            | Self::Pow(a, b) => if a.0 > b.0 { a } else { b },
            Self::Select(a, b, c) | Self::Fma(a, b, c) => {
                let larger = if a.0 > b.0 { a } else { b };
                if larger.0 > c.0 { larger } else { c }
            }
        };
        if u32_to_usize(expr.0) >= node_count {
            return Err(AlgebraError::InvalidExpr { expr, node_count });
        }
        Ok(())
    }
}

/// Deterministic `tanh` built purely from `blaze_math::exp` (overflow-safe for all finite inputs).
#[inline]
pub fn det_tanh(x: f64) -> f64 {
    if x.is_nan() {
        return f64::NAN;
    }
    // Below 2^-28 the cubic correction rounds away. Subtracting exp(-2|x|)
    // from one here can instead lose the entire value, including the sign of zero.
    if blaze_math::abs(x) < 1.0 / 268_435_456.0 {
        return x;
    }
    if x >= 20.0 {
        return 1.0;
    }
    if x <= -20.0 {
        return -1.0;
    }
    let e2 = blaze_math::exp(-2.0 * blaze_math::abs(x));
    let mag = (1.0 - e2) / (1.0 + e2);
    if x < 0.0 { -mag } else { mag }
}

// Shared subexpressions can expand exponentially when printed or differentiated
// repeatedly. Allow one million units of extra work, scaling to sixteen times
// the input prefix for larger graphs. Charge before expanding each repeat.
fn expansion_budget(n: usize) -> impl FnMut(usize) -> Result<(), AlgebraError> {
    let limit = n.saturating_mul(16).max(u32_to_usize(1 << 20));
    let mut remaining = limit;
    move |cost| {
        remaining = remaining.checked_sub(cost)
            .ok_or(AlgebraError::SaturationBoundHit { limit })?;
        Ok(())
    }
}

/// Keep a copy of the allocation grant in the cleanup closure on every exit.
fn scratch<T, A: Allocator + Copy>(alloc: A) -> LinearGuard<cap::Vec<T>, impl FnOnce(cap::Vec<T>)> {
    LinearGuard::new(cap::Vec::new(), move |v| v.drop_with_fn(&alloc, drop))
}

fn table_limit<T>(len: usize) -> Result<usize, AlgebraError> {
    let limit = usize::from_ne_bytes(isize::MAX.to_ne_bytes()) / core::mem::size_of::<T>().max(1);
    if len > limit {
        return Err(AlgebraError::SaturationBoundHit { limit });
    }
    Ok(limit)
}

fn filled_table<T: Copy, A: Allocator + Copy>(
    len: usize,
    value: T,
    alloc: A,
) -> Result<LinearGuard<cap::Vec<T>, impl FnOnce(cap::Vec<T>)>, AlgebraError> {
    let limit = table_limit::<T>(len)?;
    let mut table = scratch(alloc);
    let storage = Erased::new(alloc);
    with alloc = storage.handle() {
        let Ok(()) = table.try_reserve_exact(len.min(INITIAL_CAPACITY)) else {
            return Err(AlgebraError::SaturationBoundHit { limit });
        };
        for _ in 0..len {
            let Ok(()) = table.try_push(value) else {
                return Err(AlgebraError::SaturationBoundHit { limit });
            };
        }
    }
    Ok(table)
}

/// Public result tables carry the caller's allocator beyond the sweep.
fn output_table<T: Copy, A: Allocator + Copy>(
    len: usize,
    value: T,
    alloc: A,
) -> Result<OwnVec<T, A>, AlgebraError> {
    let limit = table_limit::<T>(len)?;
    let Ok(mut table) = OwnVec::try_with_capacity_in(len.min(INITIAL_CAPACITY), alloc) else {
        return Err(AlgebraError::SaturationBoundHit { limit });
    };
    for _ in 0..len {
        let Ok(()) = table.try_push(value) else {
            return Err(AlgebraError::SaturationBoundHit { limit });
        };
    }
    Ok(table)
}

/// Hash-consed symbolic expression DAG backed by an explicit caller-provided allocator `A`.
pub struct ExprGraph<A: Allocator + Copy> {
    nodes: cap::Vec<Op>,
    intern_map: Map<Op, ExprId, FixedState, A>,
    var_names: OrderSet<OwnString<A>, FixedState, A>,
    alloc: A,
}

impl<A: Allocator + Copy> Drop for ExprGraph<A> {
    fn drop(&mut self) {
        replace_linear(&mut self.nodes, cap::Vec::new()).drop_with_fn(&self.alloc, drop);
    }
}

impl<A: Allocator + Copy> ExprGraph<A> {
    /// Construct an empty expression graph using allocator `alloc`.
    pub fn new_in(alloc: A) -> Self {
        Self {
            nodes: cap::Vec::new(),
            intern_map: Map::new(MapOpts {
                hasher: FixedState,
                alloc: alloc,
                capacity: None,
            }),
            var_names: OrderSet::new(OrderSetOpts { hasher: FixedState, alloc, capacity: None }),
            alloc,
        }
    }

    #[inline]
    pub fn alloc(&self) -> A {
        self.alloc
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[inline]
    pub fn node(&self, id: ExprId) -> Result<Op, AlgebraError> {
        self.nodes
            .get(u32_to_usize(id.0))
            .copied()
            .ok_or(AlgebraError::InvalidExpr { expr: id, node_count: self.nodes.len() })
    }

    // Interning validates every operand before insertion. Only this prefix can
    // be reached, even if a sweep appends nodes or substitutes a newer value.
    fn root_len(&self, root: ExprId) -> Result<usize, AlgebraError> {
        self.node(root)?;
        Ok(u32_to_usize(root.0) + 1)
    }

    #[inline]
    pub fn var_name(&self, var: VarId) -> Option<&str> {
        self.var_names.get_index(u32_to_usize(var.0)).map(|s| s.as_str())
    }

    #[inline]
    pub fn var_count(&self) -> usize {
        self.var_names.len()
    }

    /// Declare or look up a named variable (idempotent by name).
    pub fn var(&mut self, name: &str) -> (VarId, ExprId) {
        let vid = match self.var_names.get_index_of(name) {
            Some(idx) => VarId(usize_to_u32(idx)),
            None => {
                let next = VarId(usize_to_u32(self.var_names.len()));
                if next.0 == u32::MAX {
                    return (next, ExprId(u32::MAX));
                }
                self.var_names.insert(OwnString::from_str_in(name, self.alloc));
                next
            }
        };
        let eid = self.intern(Op::Var(vid));
        (vid, eid)
    }

    /// Intern an [`Op`] into the hash-consed DAG in O(1) amortized time with immediate algebraic
    /// normalization (constant folding, identity elimination, and canonical commutative ordering).
    /// Invalid operands or exhausted IDs yield `ExprId(u32::MAX)`, rejected by [`Self::node`].
    pub fn intern(&mut self, op: Op) -> ExprId {
        if op.validate_children(self.nodes.len()).is_err() {
            return ExprId(u32::MAX);
        }
        let normalized = self.normalize_op(op);
        if let Some(&existing) = self.intern_map.get(&normalized) {
            return existing;
        }
        let id = ExprId(usize_to_u32(self.nodes.len()));
        if id.0 == u32::MAX {
            return id;
        }
        let storage = Erased::new(self.alloc);
        with alloc = storage.handle() { self.nodes.push(normalized); }
        self.intern_map.insert(normalized, id);
        id
    }

    #[inline]
    pub fn lit(&mut self, v: f64) -> ExprId {
        self.intern(Op::const_f64(v))
    }

    #[inline]
    pub fn neg(&mut self, a: ExprId) -> ExprId {
        self.intern(Op::Neg(a))
    }

    #[inline]
    pub fn add(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.intern(Op::Add(a, b))
    }

    #[inline]
    pub fn sub(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.intern(Op::Sub(a, b))
    }

    #[inline]
    pub fn mul(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.intern(Op::Mul(a, b))
    }

    #[inline]
    pub fn div(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.intern(Op::Div(a, b))
    }

    #[inline]
    pub fn pow(&mut self, a: ExprId, b: ExprId) -> ExprId {
        self.intern(Op::Pow(a, b))
    }

    #[inline]
    pub fn sin(&mut self, a: ExprId) -> ExprId {
        self.intern(Op::Sin(a))
    }

    #[inline]
    pub fn cos(&mut self, a: ExprId) -> ExprId {
        self.intern(Op::Cos(a))
    }

    #[inline]
    pub fn tan(&mut self, a: ExprId) -> ExprId {
        self.intern(Op::Tan(a))
    }

    #[inline]
    pub fn exp(&mut self, a: ExprId) -> ExprId {
        self.intern(Op::Exp(a))
    }

    #[inline]
    pub fn ln(&mut self, a: ExprId) -> ExprId {
        self.intern(Op::Ln(a))
    }

    #[inline]
    pub fn sqrt(&mut self, a: ExprId) -> ExprId {
        self.intern(Op::Sqrt(a))
    }

    #[inline]
    pub fn tanh(&mut self, a: ExprId) -> ExprId {
        self.intern(Op::Tanh(a))
    }

    #[inline]
    pub fn abs(&mut self, a: ExprId) -> ExprId {
        self.intern(Op::Abs(a))
    }

    /// Piecewise branch: `if cond > 0.0 { then_val } else { else_val }`.
    #[inline]
    pub fn select(&mut self, cond: ExprId, then_val: ExprId, else_val: ExprId) -> ExprId {
        self.intern(Op::Select(cond, then_val, else_val))
    }

    /// Fused multiply-add: `a.mul_add(b, c)` (`a * b + c`).
    #[inline]
    pub fn fma(&mut self, a: ExprId, b: ExprId, c: ExprId) -> ExprId {
        self.intern(Op::Fma(a, b, c))
    }

    /// Rectified linear unit `max(0, x) = select(x, x, 0)`.
    #[inline]
    pub fn relu(&mut self, x: ExprId) -> ExprId {
        let z = self.lit(0.0);
        self.select(x, x, z)
    }

    /// Differentiable piecewise maximum `select(a - b, a, b)`.
    #[inline]
    pub fn max_expr(&mut self, a: ExprId, b: ExprId) -> ExprId {
        let c = self.sub(a, b);
        self.select(c, a, b)
    }

    /// Differentiable piecewise minimum `select(b - a, a, b)`.
    #[inline]
    pub fn min_expr(&mut self, a: ExprId, b: ExprId) -> ExprId {
        let c = self.sub(b, a);
        self.select(c, a, b)
    }

    /// Differentiable piecewise clamp `min(max(x, lo), hi)`.
    #[inline]
    pub fn clamp_expr(&mut self, x: ExprId, lo: ExprId, hi: ExprId) -> ExprId {
        let ge = self.max_expr(x, lo);
        self.min_expr(ge, hi)
    }

    fn const_of(&self, id: ExprId) -> Option<f64> {
        self.nodes.get(u32_to_usize(id.0)).and_then(|op| op.as_const())
    }

    fn normalize_op(&self, op: Op) -> Op {
        match op {
            Op::Const(bits) => Op::const_f64(f64::from_bits(bits)),
            Op::Var(_) => op,
            Op::Neg(a) => {
                if let Some(c) = self.const_of(a) {
                    return Op::const_f64(-c);
                }
                if let Some(&Op::Neg(inner)) = self.nodes.get(u32_to_usize(a.0)) {
                    if let Some(&inner_op) = self.nodes.get(u32_to_usize(inner.0)) {
                        return inner_op;
                    }
                }
                Op::Neg(a)
            }
            Op::Add(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_of(a), self.const_of(b)) {
                    return Op::const_f64(ca + cb);
                }
                // Adding +0 changes -0. Leave real-only identities to the e-graph.
                if a <= b { Op::Add(a, b) } else { Op::Add(b, a) }
            }
            Op::Sub(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_of(a), self.const_of(b)) {
                    return Op::const_f64(ca - cb);
                }
                if let Some(&aop) = (self.const_of(b).map(f64::to_bits) == Some(0))
                    .then(|| self.nodes.get(u32_to_usize(a.0)))
                    .flatten()
                {
                    return aop;
                }
                Op::Sub(a, b)
            }
            Op::Mul(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_of(a), self.const_of(b)) {
                    return Op::const_f64(ca * cb);
                }
                if self.const_of(a) == Some(1.0) {
                    if let Some(&bop) = self.nodes.get(u32_to_usize(b.0)) {
                        return bop;
                    }
                }
                if self.const_of(b) == Some(1.0) {
                    if let Some(&aop) = self.nodes.get(u32_to_usize(a.0)) {
                        return aop;
                    }
                }
                if a <= b { Op::Mul(a, b) } else { Op::Mul(b, a) }
            }
            Op::Div(a, b) => {
                if let (Some(ca), Some(cb)) = (self.const_of(a), self.const_of(b)) {
                    return Op::const_f64(ca / cb);
                }
                if self.const_of(b) == Some(1.0) {
                    if let Some(&aop) = self.nodes.get(u32_to_usize(a.0)) {
                        return aop;
                    }
                }
                Op::Div(a, b)
            }
            Op::Pow(a, b) => {
                if self.const_of(b) == Some(0.0) {
                    return Op::const_f64(1.0);
                }
                if self.const_of(b) == Some(1.0) {
                    if let Some(&aop) = self.nodes.get(u32_to_usize(a.0)) {
                        return aop;
                    }
                }
                if let (Some(ca), Some(cb)) = (self.const_of(a), self.const_of(b)) {
                    return Op::const_f64(blaze_math::pow(ca, cb));
                }
                Op::Pow(a, b)
            }
            Op::Sin(a) => {
                if let Some(c) = self.const_of(a) {
                    return Op::const_f64(blaze_math::sin(c));
                }
                Op::Sin(a)
            }
            Op::Cos(a) => {
                if let Some(c) = self.const_of(a) {
                    return Op::const_f64(blaze_math::cos(c));
                }
                Op::Cos(a)
            }
            Op::Tan(a) => {
                if let Some(c) = self.const_of(a) {
                    return Op::const_f64(blaze_math::tan(c));
                }
                Op::Tan(a)
            }
            Op::Exp(a) => {
                if let Some(c) = self.const_of(a) {
                    return Op::const_f64(blaze_math::exp(c));
                }
                Op::Exp(a)
            }
            Op::Ln(a) => {
                if let Some(c) = self.const_of(a) {
                    return Op::const_f64(blaze_math::ln(c));
                }
                Op::Ln(a)
            }
            Op::Sqrt(a) => {
                if let Some(c) = self.const_of(a) {
                    return Op::const_f64(blaze_math::sqrt(c));
                }
                Op::Sqrt(a)
            }
            Op::Tanh(a) => {
                if let Some(c) = self.const_of(a) {
                    return Op::const_f64(det_tanh(c));
                }
                Op::Tanh(a)
            }
            Op::Abs(a) => {
                if let Some(c) = self.const_of(a) {
                    return Op::const_f64(blaze_math::abs(c));
                }
                Op::Abs(a)
            }
            Op::Select(c, t, e) => {
                if t == e {
                    if let Some(&top) = self.nodes.get(u32_to_usize(t.0)) {
                        return top;
                    }
                }
                if let Some(cv) = self.const_of(c) {
                    let chosen = if cv > 0.0 { t } else { e };
                    if let Some(&cop) = self.nodes.get(u32_to_usize(chosen.0)) {
                        return cop;
                    }
                }
                Op::Select(c, t, e)
            }
            Op::Fma(a, b, c) => {
                if let (Some(av), Some(bv), Some(cv)) =
                    (self.const_of(a), self.const_of(b), self.const_of(c))
                {
                    return Op::const_f64(blaze_math::mul_add(av, bv, cv));
                }
                Op::Fma(a, b, c)
            }
        }
    }

    /// Evaluate `root` deterministically using `blaze-math` with memoization over the DAG.
    /// Results use the same NaN and signed-zero policy as [`canonical_f64_bits`].
    pub fn eval(&self, root: ExprId, env: &[f64]) -> Result<f64, AlgebraError> {
        let n = self.root_len(root)?;
        let mut cache = filled_table(n, None::<f64>, self.alloc)?;
        let get_v = |cache: &[Option<f64>], e: ExprId| -> f64 {
            cache.get(u32_to_usize(e.0)).copied().flatten().unwrap_or(f64::NAN)
        };
        // State: 0 = visit, 1 = evaluate op (or select condition), 2 = finalize select branch.
        let storage = Erased::new(self.alloc);
        let mut stack = scratch::<(ExprId, u8), _>(self.alloc);
        with alloc = storage.handle() { stack.push((root, 0)); }
        while let Some((id, state)) = stack.pop() {
            let idx = u32_to_usize(id.0);
            if cache.get(idx).copied().flatten().is_some() {
                continue;
            }
            let op = self.node(id)?;
            if state == 0 {
                match op {
                    Op::Const(bits) => {
                        if let Some(slot) = cache.get_mut(idx) {
                            *slot = Some(f64::from_bits(bits));
                        }
                    }
                    Op::Var(v) => {
                        let val = *env
                            .get(u32_to_usize(v.0))
                            .ok_or(AlgebraError::UnknownVar { var: v, env_len: env.len() })?;
                        if let Some(slot) = cache.get_mut(idx) {
                            *slot = Some(val);
                        }
                    }
                    Op::Neg(a)
                    | Op::Sin(a)
                    | Op::Cos(a)
                    | Op::Tan(a)
                    | Op::Exp(a)
                    | Op::Ln(a)
                    | Op::Sqrt(a)
                    | Op::Tanh(a)
                    | Op::Abs(a) => {
                        with alloc = storage.handle() { stack.extend_from_slice(&[(id, 1), (a, 0)]); }
                    }
                    Op::Add(a, b)
                    | Op::Sub(a, b)
                    | Op::Mul(a, b)
                    | Op::Div(a, b)
                    | Op::Pow(a, b) => {
                        with alloc = storage.handle() { stack.extend_from_slice(&[(id, 1), (b, 0), (a, 0)]); }
                    }
                    Op::Select(c, _, _) => {
                        with alloc = storage.handle() { stack.extend_from_slice(&[(id, 1), (c, 0)]); }
                    }
                    Op::Fma(a, b, c) => {
                        with alloc = storage.handle() { stack.extend_from_slice(&[(id, 1), (c, 0), (b, 0), (a, 0)]); }
                    }
                }
                continue;
            }
            if state == 1 {
                if let Op::Select(c, t, e) = op {
                    let branch = if get_v(&cache, c) > 0.0 { t } else { e };
                    if let Some(hit) = cache.get(u32_to_usize(branch.0)).copied().flatten() {
                        if let Some(slot) = cache.get_mut(idx) {
                            *slot = Some(hit);
                        }
                    } else {
                        with alloc = storage.handle() { stack.extend_from_slice(&[(id, 2), (branch, 0)]); }
                    }
                    continue;
                }
            }
            let val = match op {
                Op::Const(bits) => f64::from_bits(bits),
                Op::Var(v) => *env
                    .get(u32_to_usize(v.0))
                    .ok_or(AlgebraError::UnknownVar { var: v, env_len: env.len() })?,
                Op::Neg(a) => -get_v(&cache, a),
                Op::Add(a, b) => get_v(&cache, a) + get_v(&cache, b),
                Op::Sub(a, b) => get_v(&cache, a) - get_v(&cache, b),
                Op::Mul(a, b) => get_v(&cache, a) * get_v(&cache, b),
                Op::Div(a, b) => get_v(&cache, a) / get_v(&cache, b),
                Op::Pow(a, b) => blaze_math::pow(get_v(&cache, a), get_v(&cache, b)),
                Op::Sin(a) => blaze_math::sin(get_v(&cache, a)),
                Op::Cos(a) => blaze_math::cos(get_v(&cache, a)),
                Op::Tan(a) => blaze_math::tan(get_v(&cache, a)),
                Op::Exp(a) => blaze_math::exp(get_v(&cache, a)),
                Op::Ln(a) => blaze_math::ln(get_v(&cache, a)),
                Op::Sqrt(a) => blaze_math::sqrt(get_v(&cache, a)),
                Op::Tanh(a) => det_tanh(get_v(&cache, a)),
                Op::Abs(a) => blaze_math::abs(get_v(&cache, a)),
                Op::Select(c, t, e) => {
                    let branch = if get_v(&cache, c) > 0.0 { t } else { e };
                    get_v(&cache, branch)
                }
                Op::Fma(a, b, c) => blaze_math::mul_add(
                    get_v(&cache, a),
                    get_v(&cache, b),
                    get_v(&cache, c),
                ),
            };
            if let Some(slot) = cache.get_mut(idx) {
                *slot = Some(val);
            }
        }
        cache
            .get(u32_to_usize(root.0))
            .copied()
            .flatten()
            .map(canonical_f64)
            .ok_or(AlgebraError::InvalidExpr { expr: root, node_count: n })
    }

    /// Substitute `var := replacement` across `root`, returning a new interned [`ExprId`].
    pub fn substitute(&mut self, root: ExprId, var: VarId, replacement: ExprId) -> Result<ExprId, AlgebraError> {
        self.node(replacement)?;
        let n = self.root_len(root)?;
        let mut cache = filled_table(n, None::<ExprId>, self.alloc)?;
        let get_s = |cache: &[Option<ExprId>], e: ExprId| -> ExprId {
            cache.get(u32_to_usize(e.0)).copied().flatten().unwrap_or(e)
        };
        let storage = Erased::new(self.alloc);
        let mut stack = scratch::<(ExprId, bool), _>(self.alloc);
        with alloc = storage.handle() { stack.push((root, false)); }
        while let Some((id, ready)) = stack.pop() {
            let idx = u32_to_usize(id.0);
            if cache.get(idx).copied().flatten().is_some() {
                continue;
            }
            let op = self.node(id)?;
            if !ready {
                match op {
                    Op::Const(_) => {
                        if let Some(slot) = cache.get_mut(idx) {
                            *slot = Some(id);
                        }
                    }
                    Op::Var(v) => {
                        let out = if v == var { replacement } else { id };
                        if let Some(slot) = cache.get_mut(idx) {
                            *slot = Some(out);
                        }
                    }
                    Op::Neg(a)
                    | Op::Sin(a)
                    | Op::Cos(a)
                    | Op::Tan(a)
                    | Op::Exp(a)
                    | Op::Ln(a)
                    | Op::Sqrt(a)
                    | Op::Tanh(a)
                    | Op::Abs(a) => {
                        with alloc = storage.handle() { stack.extend_from_slice(&[(id, true), (a, false)]); }
                    }
                    Op::Add(a, b)
                    | Op::Sub(a, b)
                    | Op::Mul(a, b)
                    | Op::Div(a, b)
                    | Op::Pow(a, b) => {
                        with alloc = storage.handle() { stack.extend_from_slice(&[(id, true), (b, false), (a, false)]); }
                    }
                    Op::Select(a, b, c) | Op::Fma(a, b, c) => {
                        with alloc = storage.handle() { stack.extend_from_slice(&[(id, true), (c, false), (b, false), (a, false)]); }
                    }
                }
                continue;
            }
            let out = match op {
                Op::Const(_) => id,
                Op::Var(v) => if v == var { replacement } else { id },
                Op::Neg(a) => {
                    let sa = get_s(&cache, a);
                    self.neg(sa)
                }
                Op::Add(a, b) => {
                    let sa = get_s(&cache, a);
                    let sb = get_s(&cache, b);
                    self.add(sa, sb)
                }
                Op::Sub(a, b) => {
                    let sa = get_s(&cache, a);
                    let sb = get_s(&cache, b);
                    self.sub(sa, sb)
                }
                Op::Mul(a, b) => {
                    let sa = get_s(&cache, a);
                    let sb = get_s(&cache, b);
                    self.mul(sa, sb)
                }
                Op::Div(a, b) => {
                    let sa = get_s(&cache, a);
                    let sb = get_s(&cache, b);
                    self.div(sa, sb)
                }
                Op::Pow(a, b) => {
                    let sa = get_s(&cache, a);
                    let sb = get_s(&cache, b);
                    self.pow(sa, sb)
                }
                Op::Sin(a) => {
                    let sa = get_s(&cache, a);
                    self.sin(sa)
                }
                Op::Cos(a) => {
                    let sa = get_s(&cache, a);
                    self.cos(sa)
                }
                Op::Tan(a) => {
                    let sa = get_s(&cache, a);
                    self.tan(sa)
                }
                Op::Exp(a) => {
                    let sa = get_s(&cache, a);
                    self.exp(sa)
                }
                Op::Ln(a) => {
                    let sa = get_s(&cache, a);
                    self.ln(sa)
                }
                Op::Sqrt(a) => {
                    let sa = get_s(&cache, a);
                    self.sqrt(sa)
                }
                Op::Tanh(a) => {
                    let sa = get_s(&cache, a);
                    self.tanh(sa)
                }
                Op::Abs(a) => {
                    let sa = get_s(&cache, a);
                    self.abs(sa)
                }
                Op::Select(c, t, e) => {
                    let sc = get_s(&cache, c);
                    let st = get_s(&cache, t);
                    let se = get_s(&cache, e);
                    self.select(sc, st, se)
                }
                Op::Fma(a, b, c) => {
                    let sa = get_s(&cache, a);
                    let sb = get_s(&cache, b);
                    let sc = get_s(&cache, c);
                    self.fma(sa, sb, sc)
                }
            };
            if let Some(slot) = cache.get_mut(idx) {
                *slot = Some(out);
            }
        }
        cache
            .get(u32_to_usize(root.0))
            .copied()
            .flatten()
            .ok_or(AlgebraError::InvalidExpr { expr: root, node_count: n })
    }

    /// True if `var` occurs anywhere inside the DAG rooted at `root`.
    pub fn contains_var(&self, root: ExprId, var: VarId) -> bool {
        let Ok(n) = self.root_len(root) else { return false };
        let mut seen = scratch(self.alloc);
        let storage = Erased::new(self.alloc);
        with alloc = storage.handle() {
            seen.reserve_exact(n.min(INITIAL_CAPACITY));
            for _ in 0..n {
                seen.push(false);
            }
        }
        let mut stack = scratch::<ExprId, _>(self.alloc);
        with alloc = storage.handle() { stack.push(root); }
        while let Some(cur) = stack.pop() {
            let idx = u32_to_usize(cur.0);
            if seen.get(idx).copied().unwrap_or(true) {
                continue;
            }
            if let Some(s) = seen.get_mut(idx) {
                *s = true;
            }
            let Ok(op) = self.node(cur) else { continue };
            match op {
                Op::Var(v) if v == var => return true,
                Op::Const(_) | Op::Var(_) => {}
                Op::Neg(a)
                | Op::Sin(a)
                | Op::Cos(a)
                | Op::Tan(a)
                | Op::Exp(a)
                | Op::Ln(a)
                | Op::Sqrt(a)
                | Op::Tanh(a)
                | Op::Abs(a) => with alloc = storage.handle() { stack.push(a); },
                Op::Add(a, b) | Op::Sub(a, b) | Op::Mul(a, b) | Op::Div(a, b) | Op::Pow(a, b) => {
                    with alloc = storage.handle() { stack.extend_from_slice(&[a, b]); }
                }
                Op::Select(c, t, e) | Op::Fma(c, t, e) => {
                    with alloc = storage.handle() { stack.extend_from_slice(&[c, t, e]); }
                }
            }
        }
        false
    }
}

/// Scoped ergonomic formula builder using Rust's `+`, `-`, `*`, `/` operators over an [`ExprGraph`].
///
/// ```ignore
/// let s = SymScope::new_in(alloc);
/// let (_, x) = s.var("x");
/// let (_, y) = s.var("y");
/// let energy = (x * y).sin() / (s.lit(1.0) + x * x);
/// ```
pub struct SymScope<A: Allocator + Copy> {
    graph: RefCell<ExprGraph<A>>,
}

impl<A: Allocator + Copy> SymScope<A> {
    pub fn new_in(alloc: A) -> Self {
        Self { graph: RefCell::new(ExprGraph::new_in(alloc)) }
    }

    // Reentry from a caller-supplied allocator cannot borrow the same graph twice.
    // Return the same invalid handle used for other failed insertions.
    fn record(&self, op: impl FnOnce(&mut ExprGraph<A>) -> ExprId) -> Sym<'_, A> {
        let id = match self.graph.try_borrow_mut() {
            Ok(mut graph) => op(&mut graph),
            Err(_) => ExprId(u32::MAX),
        };
        Sym { scope: self, id }
    }

    pub fn var(&self, name: &str) -> (VarId, Sym<'_, A>) {
        let (vid, eid) = match self.graph.try_borrow_mut() {
            Ok(mut graph) => graph.var(name),
            Err(_) => (VarId(u32::MAX), ExprId(u32::MAX)),
        };
        (vid, Sym { scope: self, id: eid })
    }

    pub fn lit(&self, v: f64) -> Sym<'_, A> {
        self.record(|g| g.lit(v))
    }

    pub fn into_graph(self) -> ExprGraph<A> {
        self.graph.into_inner()
    }
}

/// Copyable symbolic expression handle tied to a [`SymScope`].
/// Combining different scopes yields an invalid expression, even for matching node numbers.
pub struct Sym<'g, A: Allocator + Copy> {
    scope: &'g SymScope<A>,
    id: ExprId,
}

impl<'g, A: Allocator + Copy> Clone for Sym<'g, A> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<'g, A: Allocator + Copy> Copy for Sym<'g, A> {}

impl<'g, A: Allocator + Copy> Sym<'g, A> {
    fn operand(self, other: Self) -> ExprId {
        if core::ptr::eq(self.scope, other.scope) { other.id } else { ExprId(u32::MAX) }
    }

    #[inline]
    pub const fn id(self) -> ExprId {
        self.id
    }

    pub fn sin(self) -> Self {
        self.scope.record(|g| g.sin(self.id))
    }

    pub fn cos(self) -> Self {
        self.scope.record(|g| g.cos(self.id))
    }

    pub fn tan(self) -> Self {
        self.scope.record(|g| g.tan(self.id))
    }

    pub fn exp(self) -> Self {
        self.scope.record(|g| g.exp(self.id))
    }

    pub fn ln(self) -> Self {
        self.scope.record(|g| g.ln(self.id))
    }

    pub fn sqrt(self) -> Self {
        self.scope.record(|g| g.sqrt(self.id))
    }

    pub fn tanh(self) -> Self {
        self.scope.record(|g| g.tanh(self.id))
    }

    pub fn abs(self) -> Self {
        self.scope.record(|g| g.abs(self.id))
    }

    pub fn pow(self, exp: Self) -> Self {
        self.scope.record(|g| g.pow(self.id, self.operand(exp)))
    }

    pub fn powf(self, exp: f64) -> Self {
        self.scope.record(|g| {
            let e = g.lit(exp);
            g.pow(self.id, e)
        })
    }

    pub fn select(self, then_val: Self, else_val: Self) -> Self {
        self.scope.record(|g| g.select(self.id, self.operand(then_val), self.operand(else_val)))
    }

    pub fn relu(self) -> Self {
        self.scope.record(|g| g.relu(self.id))
    }

    pub fn max(self, other: Self) -> Self {
        self.scope.record(|g| g.max_expr(self.id, self.operand(other)))
    }

    pub fn min(self, other: Self) -> Self {
        self.scope.record(|g| g.min_expr(self.id, self.operand(other)))
    }

    pub fn clamp(self, lo: Self, hi: Self) -> Self {
        self.scope.record(|g| g.clamp_expr(self.id, self.operand(lo), self.operand(hi)))
    }

    pub fn mul_add(self, b: Self, c: Self) -> Self {
        self.scope.record(|g| g.fma(self.id, self.operand(b), self.operand(c)))
    }
}

impl<'g, A: Allocator + Copy> Neg for Sym<'g, A> {
    type Output = Self;
    fn neg(self) -> Self {
        self.scope.record(|g| g.neg(self.id))
    }
}

impl<'g, A: Allocator + Copy> Add for Sym<'g, A> {
    type Output = Self;
    fn add(self, rhs: Self) -> Self {
        self.scope.record(|g| g.add(self.id, self.operand(rhs)))
    }
}

impl<'g, A: Allocator + Copy> Sub for Sym<'g, A> {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self.scope.record(|g| g.sub(self.id, self.operand(rhs)))
    }
}

impl<'g, A: Allocator + Copy> Mul for Sym<'g, A> {
    type Output = Self;
    fn mul(self, rhs: Self) -> Self {
        self.scope.record(|g| g.mul(self.id, self.operand(rhs)))
    }
}

impl<'g, A: Allocator + Copy> Div for Sym<'g, A> {
    type Output = Self;
    fn div(self, rhs: Self) -> Self {
        self.scope.record(|g| g.div(self.id, self.operand(rhs)))
    }
}
