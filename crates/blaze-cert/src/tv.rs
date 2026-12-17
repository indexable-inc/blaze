//! Opt-In Alive2-Style `AIR` Translation Validation (`tv`).
//!
//! Checks `AIR_before ⊑ AIR_after` using strictly **deterministic resource budgets** (`fuel: u64`
//! and SMT-LIB2 `(set-option :rlimit <N>)` — ZERO wall-clock timeouts!):
//!
//! 1. **Exact Alive2 Refinement Semantics ([`AirOutcome`] / [`air_refines`]):**
//!    - `Ub` in `before` may refine to ANY outcome in `after` (`Ok`, `Trap`, or `Ub`).
//!    - `Trap` in `before` MUST remain `Trap` in `after`.
//!    - `Ok(v)` in `before` MUST produce the exact same `Ok(v)` in `after`.
//! 2. **Multi-Stage Deterministic Verification ([`validate_air_refinement`]):**
//!    - Full-width edge-case concrete refinement vectors (`0`, `1`, `2`, `INT_MIN`, `INT_MAX`,
//!      `-1`, `-2`, alternating bit patterns),
//!    - Exhaustive checking within the per-arity input limits in `exhaustive_input_width`
//!      (reduced-width mismatches must reproduce at full width),
//!    - Deterministic SplitMix64 seeded concrete vectors (fixed seed, zero ambient randomness),
//!    - Deterministic SMT-LIB2 `QF_BV` refinement-negation emitter ([`emit_smtlib2_qf_bv`]) with
//!      `(set-option :rlimit <N>)`.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO, zero external crates.

use core::fmt;

use crate::bv_lrat::{width_mask as mask_width, sign_extend_u64 as to_signed};
use crate::opt_gate::splitmix64;
use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::guarded::format_into;

/// Maximum number of scalar parameters supported per validated AIR function.
pub const MAX_AIR_PARAMS: usize = 8;
/// Maximum number of DAG nodes supported per validated AIR function.
pub const MAX_AIR_NODES: usize = 256;
/// Default number of deterministic SplitMix64 concrete refinement vectors per check.
pub const DEFAULT_SEEDED_VECTORS: u64 = 256;
/// Default fuel-to-SMT `:rlimit` multiplier (strictly deterministic, zero wall-clock timeouts).
pub const DEFAULT_RLIMIT_PER_FUEL: u64 = 16;

const SPLITMIX_SEED: u64 = 0x517C_C1B7_2722_0A95;

/// Dense topological node index inside an [`AirFunc`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AirNodeId(pub u16);

/// Exact Alive2 execution outcome for scalar bitvector AIR evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AirOutcome {
    /// Well-defined value (masked to the function's bit width).
    Ok(u64),
    /// Deterministic runtime trap (e.g. divide by zero, `INT_MIN / -1`, explicit `Trap`).
    Trap,
    /// Undefined behavior / poison consumed at sink (may be refined to anything).
    Ub,
}

/// Exact Alive2 refinement relation `before ⊑ after`.
///
/// Mirrors `BlazeLir.TypeBorrowCert.AirRefines` in `lean/BlazeLir/TypeBorrowCert.lean`.
#[inline]
pub const fn air_refines(before: AirOutcome, after: AirOutcome) -> bool {
    match before {
        AirOutcome::Ub => true,
        AirOutcome::Trap => matches!(after, AirOutcome::Trap),
        AirOutcome::Ok(v) => matches!(after, AirOutcome::Ok(w) if v == w),
    }
}

/// Scalar bitvector AIR DAG operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AirOp {
    /// Function parameter `0..param_count`.
    Param(u8),
    /// Constant bitvector (masked to function width).
    Const(u64),
    /// Wrapping two's-complement addition.
    Add(AirNodeId, AirNodeId),
    /// Wrapping two's-complement subtraction.
    Sub(AirNodeId, AirNodeId),
    /// Wrapping two's-complement multiplication.
    Mul(AirNodeId, AirNodeId),
    /// Unsigned no-wrap addition (`Ub` on unsigned overflow).
    AddNuw(AirNodeId, AirNodeId),
    /// Signed no-wrap addition (`Ub` on signed overflow).
    AddNsw(AirNodeId, AirNodeId),
    /// Bitwise AND / OR / XOR / NOT / two's-complement NEG.
    BitAnd(AirNodeId, AirNodeId),
    BitOr(AirNodeId, AirNodeId),
    BitXor(AirNodeId, AirNodeId),
    Not(AirNodeId),
    Neg(AirNodeId),
    /// Shift left (`Ub` if shift amount `>= width`). All three AIR shifts here model
    /// Alive2 poison. A masked LIR shift needs its count reduced modulo width first.
    Shl(AirNodeId, AirNodeId),
    /// Logical right shift (`Ub` if shift amount `>= width`).
    LShr(AirNodeId, AirNodeId),
    /// Arithmetic (signed) right shift (`Ub` if shift amount `>= width`).
    AShr(AirNodeId, AirNodeId),
    /// Unsigned division (`Trap` if divisor == 0).
    UDiv(AirNodeId, AirNodeId),
    /// Signed division truncating toward zero (`Trap` if divisor == 0 or `INT_MIN / -1`).
    SDiv(AirNodeId, AirNodeId),
    /// Unsigned remainder (`Trap` if divisor == 0).
    URem(AirNodeId, AirNodeId),
    /// Signed remainder (`Trap` only if divisor == 0, `INT_MIN % -1` is zero).
    SRem(AirNodeId, AirNodeId),
    /// Comparisons producing `1` (true) or `0` (false).
    Eq(AirNodeId, AirNodeId),
    Ult(AirNodeId, AirNodeId),
    Slt(AirNodeId, AirNodeId),
    /// Conditional select: evaluates `cond`; if non-zero evaluates `then_v`, else `else_v`.
    Select { cond: AirNodeId, then_v: AirNodeId, else_v: AirNodeId },
    /// `Op::Assume`: if `cond != 0` returns `val`, else `Ub`.
    Assume { cond: AirNodeId, val: AirNodeId },
    /// Deterministic runtime trap.
    Trap,
    /// Undefined behavior / unreachable.
    Ub,
}

/// Topological scalar bitvector AIR function DAG.
#[derive(Debug)]
#[blaze::linear]
pub struct AirFunc {
    pub width: u8,
    pub param_count: u8,
    pub nodes: Vec<AirOp>,
    pub root: AirNodeId,
}

impl DropWith<Alloc<'_>> for AirFunc {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.nodes.drop_with(alloc);
    }
}

/// Ergonomic builder for constructing topological [`AirFunc`] DAGs.
#[blaze::linear]
pub struct AirFuncBuilder {
    width: u8,
    param_count: u8,
    nodes: Vec<AirOp>,
}

impl DropWith<Alloc<'_>> for AirFuncBuilder {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.nodes.drop_with(alloc);
    }
}

impl AirFuncBuilder {
    pub fn new(width: u8, param_count: u8) -> Self {
        Self { width, param_count, nodes: Vec::new() }
    }

    pub fn push(&mut self, op: AirOp) -> AirNodeId using alloc: Alloc<'_> {
        // Retain the first excess node so validation rejects the whole function.
        if self.nodes.len() > MAX_AIR_NODES {
            return AirNodeId(u16::MAX);
        }
        let id = AirNodeId(u16::try_from(self.nodes.len()).unwrap_or(u16::MAX));
        self.nodes.push(op);
        id
    }

    #[blaze::consumes]
    pub fn finish(self, root: AirNodeId) -> AirFunc {
        AirFunc { width: self.width, param_count: self.param_count, nodes: self.nodes, root }
    }
}

/// Exact concrete counterexample witnessing a violation of `AIR_before ⊑ AIR_after`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AirCounterexample {
    pub inputs: [u64; MAX_AIR_PARAMS],
    pub param_count: u8,
    pub width: u8,
    pub before_outcome: AirOutcome,
    pub after_outcome: AirOutcome,
}

impl AirCounterexample {
    /// Active input parameter values (`0..param_count`).
    pub fn active_inputs(&self) -> &[u64] {
        self.inputs.get(..usize::from(self.param_count)).unwrap_or(&self.inputs)
    }
}

/// Structural / well-formedness failure on an input [`AirFunc`] pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AirMalformedError {
    UnsupportedWidth { width: u8 },
    WidthMismatch { before: u8, after: u8 },
    ParamCountMismatch { before: u8, after: u8 },
    TooManyParams { count: u8, max: usize },
    EmptyFunction,
    TooManyNodes { count: usize, max: usize },
    InvalidRoot { root: AirNodeId, node_count: usize },
    InvalidParamIndex { node: AirNodeId, param: u8, param_count: u8 },
    NonTopologicalRef { node: AirNodeId, target: AirNodeId },
}

/// Outcome of deterministic Alive2-style [`validate_air_refinement`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AirTvResult {
    /// All edge-case, exhaustive reduced-width, and seeded concrete refinement checks passed
    /// within the deterministic fuel budget.
    ///
    /// When `exact_exhaustive` is `true`, 100% of the full `width` input domain was exhaustively
    /// verified; when `false`, bounded concrete + reduced-width verification passed and full-width
    /// formal discharge should be dispatched via [`emit_smtlib2_qf_bv`] with `:rlimit`.
    Verified {
        width: u8,
        exhaustive_width: u8,
        exact_exhaustive: bool,
        vectors_checked: u64,
        fuel_used: u64,
        rlimit: u64,
    },
    /// Found an exact concrete counterexample where `before ⊑ after` is violated!
    Counterexample(AirCounterexample),
    /// Deterministic fuel budget exhausted before completing all checks (no wall-clock timeout).
    BudgetExhausted {
        fuel_used: u64,
        fuel_limit: u64,
        vectors_checked: u64,
    },
    /// Input AIR functions were structurally malformed or incompatible.
    Malformed(AirMalformedError),
}

impl fmt::Display for AirTvResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Verified {
                width,
                exhaustive_width,
                exact_exhaustive,
                vectors_checked,
                fuel_used,
                rlimit,
            } => write!(
                f,
                "AIR TV verified ({width}-bit, exhaustive {exhaustive_width}-bit, exact={exact_exhaustive}, {vectors_checked} vectors, fuel={fuel_used}, rlimit={rlimit})"
            ),
            Self::Counterexample(ce) => write!(
                f,
                "AIR TV counterexample ({}-bit): before={:?}, after={:?}, inputs={:?}",
                ce.width,
                ce.before_outcome,
                ce.after_outcome,
                ce.active_inputs()
            ),
            Self::BudgetExhausted { fuel_used, fuel_limit, vectors_checked } => write!(
                f,
                "AIR TV fuel budget exhausted ({fuel_used}/{fuel_limit} after {vectors_checked} vectors)"
            ),
            Self::Malformed(e) => write!(f, "AIR TV malformed input: {e:?}"),
        }
    }
}

#[inline]
const fn sign_bit(width: u8) -> u64 {
    1u64 << (width - 1)
}

#[inline]
const fn sign_extend_from_to(val: u64, from_w: u8, to_w: u8) -> u64 {
    u64::from_ne_bytes(to_signed(val, from_w).to_ne_bytes()) & mask_width(to_w)
}

fn validate_func(func: &AirFunc) -> Result<(), AirMalformedError> {
    if func.width == 0 || func.width > 64 {
        return Err(AirMalformedError::UnsupportedWidth { width: func.width });
    }
    if usize::from(func.param_count) > MAX_AIR_PARAMS {
        return Err(AirMalformedError::TooManyParams {
            count: func.param_count,
            max: MAX_AIR_PARAMS,
        });
    }
    if func.nodes.is_empty() {
        return Err(AirMalformedError::EmptyFunction);
    }
    if func.nodes.len() > MAX_AIR_NODES {
        return Err(AirMalformedError::TooManyNodes {
            count: func.nodes.len(),
            max: MAX_AIR_NODES,
        });
    }
    if usize::from(func.root.0) >= func.nodes.len() {
        return Err(AirMalformedError::InvalidRoot {
            root: func.root,
            node_count: func.nodes.len(),
        });
    }
    for (idx, &op) in func.nodes.iter().enumerate() {
        let node_id = AirNodeId(u16::try_from(idx).map_err(|_| AirMalformedError::TooManyNodes {
            count: func.nodes.len(),
            max: MAX_AIR_NODES,
        })?);
        let check_ref = |target: AirNodeId| -> Result<(), AirMalformedError> {
            if usize::from(target.0) >= idx {
                return Err(AirMalformedError::NonTopologicalRef { node: node_id, target });
            }
            Ok(())
        };
        match op {
            AirOp::Param(p) => {
                if p >= func.param_count {
                    return Err(AirMalformedError::InvalidParamIndex {
                        node: node_id,
                        param: p,
                        param_count: func.param_count,
                    });
                }
            }
            AirOp::Const(_) | AirOp::Trap | AirOp::Ub => {}
            AirOp::Not(a) | AirOp::Neg(a) => check_ref(a)?,
            AirOp::Add(a, b)
            | AirOp::Sub(a, b)
            | AirOp::Mul(a, b)
            | AirOp::AddNuw(a, b)
            | AirOp::AddNsw(a, b)
            | AirOp::BitAnd(a, b)
            | AirOp::BitOr(a, b)
            | AirOp::BitXor(a, b)
            | AirOp::Shl(a, b)
            | AirOp::LShr(a, b)
            | AirOp::AShr(a, b)
            | AirOp::UDiv(a, b)
            | AirOp::SDiv(a, b)
            | AirOp::URem(a, b)
            | AirOp::SRem(a, b)
            | AirOp::Eq(a, b)
            | AirOp::Ult(a, b)
            | AirOp::Slt(a, b) => {
                check_ref(a)?;
                check_ref(b)?;
            }
            AirOp::Select { cond, then_v, else_v } => {
                check_ref(cond)?;
                check_ref(then_v)?;
                check_ref(else_v)?;
            }
            AirOp::Assume { cond, val } => {
                check_ref(cond)?;
                check_ref(val)?;
            }
        }
    }
    Ok(())
}

fn validate_pair(before: &AirFunc, after: &AirFunc) -> Result<(), AirMalformedError> {
    validate_func(before)?;
    validate_func(after)?;
    if before.width != after.width {
        return Err(AirMalformedError::WidthMismatch { before: before.width, after: after.width });
    }
    if before.param_count != after.param_count {
        return Err(AirMalformedError::ParamCountMismatch {
            before: before.param_count,
            after: after.param_count,
        });
    }
    Ok(())
}

/// Evaluate a validated [`AirFunc`] at bit-width `width` under deterministic `fuel`.
///
/// Uses lazy demand evaluation on `Select` / `Assume` so untaken branches never cause spurious
/// traps or UB!
fn eval_air_at_width(
    func: &AirFunc,
    width: u8,
    inputs: &[u64; MAX_AIR_PARAMS],
    fuel_used: &mut u64,
    fuel_limit: u64,
) -> Option<AirOutcome> {
    let mut cache: [Option<AirOutcome>; MAX_AIR_NODES] = [None; MAX_AIR_NODES];
    eval_node(func, func.root, width, inputs, &mut cache, fuel_used, fuel_limit)
}

fn eval_node(
    func: &AirFunc,
    node: AirNodeId,
    width: u8,
    inputs: &[u64; MAX_AIR_PARAMS],
    cache: &mut [Option<AirOutcome>; MAX_AIR_NODES],
    fuel_used: &mut u64,
    fuel_limit: u64,
) -> Option<AirOutcome> {
    if *fuel_used >= fuel_limit {
        return None;
    }
    *fuel_used += 1;
    let idx = usize::from(node.0);
    if let Some(cached) = *cache.get(idx)? {
        return Some(cached);
    }

    let mask = mask_width(width);
    let op = *func.nodes.as_slice().get(idx)?;

    let outcome = match op {
        AirOp::Param(p) => AirOutcome::Ok(*inputs.get(usize::from(p))? & mask),
        AirOp::Const(c) => AirOutcome::Ok(c & mask),
        AirOp::Trap => AirOutcome::Trap,
        AirOp::Ub => AirOutcome::Ub,
        AirOp::Not(a) => match eval_node(func, a, width, inputs, cache, fuel_used, fuel_limit)? {
            AirOutcome::Ok(v) => AirOutcome::Ok((!v) & mask),
            other @ (AirOutcome::Trap | AirOutcome::Ub) => other,
        },
        AirOp::Neg(a) => match eval_node(func, a, width, inputs, cache, fuel_used, fuel_limit)? {
            AirOutcome::Ok(v) => AirOutcome::Ok(v.wrapping_neg() & mask),
            other @ (AirOutcome::Trap | AirOutcome::Ub) => other,
        },
        AirOp::Select { cond, then_v, else_v } => {
            match eval_node(func, cond, width, inputs, cache, fuel_used, fuel_limit)? {
                AirOutcome::Ok(c) => {
                    let chosen = if c != 0 { then_v } else { else_v };
                    eval_node(func, chosen, width, inputs, cache, fuel_used, fuel_limit)?
                }
                other @ (AirOutcome::Trap | AirOutcome::Ub) => other,
            }
        }
        AirOp::Assume { cond, val } => {
            match eval_node(func, cond, width, inputs, cache, fuel_used, fuel_limit)? {
                AirOutcome::Ok(c) => {
                    if c == 0 {
                        AirOutcome::Ub
                    } else {
                        eval_node(func, val, width, inputs, cache, fuel_used, fuel_limit)?
                    }
                }
                other @ (AirOutcome::Trap | AirOutcome::Ub) => other,
            }
        }
        AirOp::Add(a, b)
        | AirOp::Sub(a, b)
        | AirOp::Mul(a, b)
        | AirOp::AddNuw(a, b)
        | AirOp::AddNsw(a, b)
        | AirOp::BitAnd(a, b)
        | AirOp::BitOr(a, b)
        | AirOp::BitXor(a, b)
        | AirOp::Shl(a, b)
        | AirOp::LShr(a, b)
        | AirOp::AShr(a, b)
        | AirOp::UDiv(a, b)
        | AirOp::SDiv(a, b)
        | AirOp::URem(a, b)
        | AirOp::SRem(a, b)
        | AirOp::Eq(a, b)
        | AirOp::Ult(a, b)
        | AirOp::Slt(a, b) => {
            let lhs = match eval_node(func, a, width, inputs, cache, fuel_used, fuel_limit)? {
                AirOutcome::Ok(v) => v,
                other @ (AirOutcome::Trap | AirOutcome::Ub) => {
                    *cache.get_mut(idx)? = Some(other);
                    return Some(other);
                }
            };
            let rhs = match eval_node(func, b, width, inputs, cache, fuel_used, fuel_limit)? {
                AirOutcome::Ok(v) => v,
                other @ (AirOutcome::Trap | AirOutcome::Ub) => {
                    *cache.get_mut(idx)? = Some(other);
                    return Some(other);
                }
            };
            eval_binop(op, lhs, rhs, width, mask)?
        }
    };

    *cache.get_mut(idx)? = Some(outcome);
    Some(outcome)
}

fn eval_binop(op: AirOp, lhs: u64, rhs: u64, width: u8, mask: u64) -> Option<AirOutcome> {
    let a = lhs & mask;
    let b = rhs & mask;
    Some(match op {
        AirOp::Add(_, _) => AirOutcome::Ok(a.wrapping_add(b) & mask),
        AirOp::Sub(_, _) => AirOutcome::Ok(a.wrapping_sub(b) & mask),
        AirOp::Mul(_, _) => AirOutcome::Ok(a.wrapping_mul(b) & mask),
        AirOp::AddNuw(_, _) => {
            let sum = u128::from(a) + u128::from(b);
            let limit = 1u128 << width;
            if sum >= limit { AirOutcome::Ub } else { AirOutcome::Ok(a.wrapping_add(b) & mask) }
        }
        AirOp::AddNsw(_, _) => {
            let sa = i128::from(to_signed(a, width));
            let sb = i128::from(to_signed(b, width));
            let sum = sa + sb;
            let min_s = -(1i128 << (width - 1));
            let max_s = (1i128 << (width - 1)) - 1;
            if sum < min_s || sum > max_s {
                AirOutcome::Ub
            } else {
                AirOutcome::Ok(a.wrapping_add(b) & mask)
            }
        }
        AirOp::BitAnd(_, _) => AirOutcome::Ok((a & b) & mask),
        AirOp::BitOr(_, _) => AirOutcome::Ok((a | b) & mask),
        AirOp::BitXor(_, _) => AirOutcome::Ok((a ^ b) & mask),
        AirOp::Shl(_, _) => {
            if b >= u64::from(width) {
                AirOutcome::Ub
            } else {
                let Ok(sh) = u32::try_from(b) else { return None };
                AirOutcome::Ok(a.wrapping_shl(sh) & mask)
            }
        }
        AirOp::LShr(_, _) => {
            if b >= u64::from(width) {
                AirOutcome::Ub
            } else {
                let Ok(sh) = u32::try_from(b) else { return None };
                AirOutcome::Ok(a.wrapping_shr(sh) & mask)
            }
        }
        AirOp::AShr(_, _) => {
            if b >= u64::from(width) {
                AirOutcome::Ub
            } else {
                let Ok(sh) = u32::try_from(b) else { return None };
                AirOutcome::Ok(u64::from_ne_bytes(to_signed(a, width).wrapping_shr(sh).to_ne_bytes()) & mask)
            }
        }
        AirOp::UDiv(_, _) => {
            if b == 0 { AirOutcome::Trap } else { AirOutcome::Ok((a / b) & mask) }
        }
        AirOp::URem(_, _) => {
            if b == 0 { AirOutcome::Trap } else { AirOutcome::Ok((a % b) & mask) }
        }
        AirOp::SDiv(_, _) => {
            let sa = to_signed(a, width);
            let sb = to_signed(b, width);
            let min_s = if width == 64 { i64::MIN } else { -(1i64 << (width - 1)) };
            if sb == 0 || (sa == min_s && sb == -1) {
                AirOutcome::Trap
            } else {
                AirOutcome::Ok(u64::from_ne_bytes(sa.wrapping_div(sb).to_ne_bytes()) & mask)
            }
        }
        AirOp::SRem(_, _) => {
            if b == 0 {
                AirOutcome::Trap
            } else {
                let rem = to_signed(a, width).wrapping_rem(to_signed(b, width));
                AirOutcome::Ok(u64::from_ne_bytes(rem.to_ne_bytes()) & mask)
            }
        }
        AirOp::Eq(_, _) => AirOutcome::Ok(u64::from(a == b) & mask),
        AirOp::Ult(_, _) => AirOutcome::Ok(u64::from(a < b) & mask),
        AirOp::Slt(_, _) => AirOutcome::Ok(u64::from(to_signed(a, width) < to_signed(b, width)) & mask),
        AirOp::Param(_) | AirOp::Const(_) | AirOp::Not(_) | AirOp::Neg(_)
        | AirOp::Select { .. } | AirOp::Assume { .. } | AirOp::Trap | AirOp::Ub => return None,
    })
}

fn edge_values_for_width(width: u8) -> ([u64; 12], usize) {
    let mask = mask_width(width);
    let sbit = sign_bit(width);
    let candidates = [
        0u64,
        1u64,
        2u64,
        3u64,
        u64::from(width.saturating_sub(1)),
        u64::from(width),
        sbit,
        sbit.wrapping_sub(1),
        mask,
        mask.wrapping_sub(1),
        0x5555_5555_5555_5555u64 & mask,
        0xAAAA_AAAA_AAAA_AAAAu64 & mask,
    ];
    let mut out = [0u64; 12];
    let mut len = 0usize;
    for raw in candidates {
        let v = raw & mask;
        if !out.iter().take(len).any(|&prior| prior == v) {
            let Some(slot) = out.get_mut(len) else { break };
            *slot = v;
            len += 1;
        }
    }
    (out, len)
}

fn exhaustive_input_width(before: &AirFunc) -> u8 {
    match before.param_count {
        0 => before.width,
        1 => before.width.min(6), // <= 64 combinations
        2 => before.width.min(4), // <= 256 combinations
        3 => before.width.min(3), // <= 512 combinations
        4 => before.width.min(2), // <= 256 combinations
        5..=8 if before.width == 1 => 1, // <= 256 combinations
        5..=u8::MAX => 0,
    }
}

fn choose_reduced_exhaustive_width(before: &AirFunc, after: &AirFunc) -> u8 {
    let target = exhaustive_input_width(before);
    if target == 0 || target == before.width {
        return target;
    }
    // Only reduce width when all constants in both functions fit cleanly in `target` bits and
    // every shift count is known to stay in range at the reduced width. A computed
    // count may change both its value and whether the shift is defined.
    let target_mask = mask_width(target);
    for func in [before, after] {
        let full_mask = mask_width(func.width);
        for &op in func.nodes.iter() {
            match op {
                AirOp::Const(c) => {
                    let full = c & full_mask;
                    let fits_u = (full & !target_mask) == 0;
                    let fits_s = sign_extend_from_to(full, target, func.width) == full;
                    if !fits_u && !fits_s {
                        return 0;
                    }
                }
                AirOp::Shl(_, rhs) | AirOp::LShr(_, rhs) | AirOp::AShr(_, rhs) => {
                    let Some(&AirOp::Const(sh)) = func.nodes.as_slice().get(usize::from(rhs.0)) else {
                        return 0;
                    };
                    if (sh & full_mask) >= u64::from(target) {
                        return 0;
                    }
                }
                AirOp::Param(_) | AirOp::Not(_) | AirOp::Neg(_) | AirOp::Trap | AirOp::Ub
                | AirOp::Select { .. } | AirOp::Assume { .. }
                | AirOp::Add(..) | AirOp::Sub(..) | AirOp::Mul(..)
                | AirOp::AddNuw(..) | AirOp::AddNsw(..)
                | AirOp::BitAnd(..) | AirOp::BitOr(..) | AirOp::BitXor(..)
                | AirOp::UDiv(..) | AirOp::SDiv(..) | AirOp::URem(..) | AirOp::SRem(..)
                | AirOp::Eq(..) | AirOp::Ult(..) | AirOp::Slt(..) => {}
            }
        }
    }
    target
}

/// Validate Alive2-style refinement `before ⊑ after` under a strictly deterministic `fuel` budget.
///
/// Zero wall-clock timeouts, zero ambient randomness, zero heap allocations.
pub fn validate_air_refinement(
    before: &AirFunc,
    after: &AirFunc,
    fuel: u64,
) -> AirTvResult {
    if let Err(e) = validate_pair(before, after) {
        return AirTvResult::Malformed(e);
    }

    let width = before.width;
    let params = before.param_count;
    let rlimit = fuel.saturating_mul(DEFAULT_RLIMIT_PER_FUEL);
    let mut fuel_used: u64 = 0;
    let mut vectors_checked: u64 = 0;

    if fuel == 0 {
        return AirTvResult::BudgetExhausted { fuel_used: 0, fuel_limit: 0, vectors_checked: 0 };
    }

    // A reduced-width mismatch is only a candidate until rechecked at full width.
    let mut check = |bits: u8, inputs: &[u64; MAX_AIR_PARAMS]| {
        let outcomes = eval_air_at_width(before, bits, inputs, &mut fuel_used, fuel).and_then(|b| {
            eval_air_at_width(after, bits, inputs, &mut fuel_used, fuel).map(|a| (b, a))
        });
        let Some((before_outcome, after_outcome)) = outcomes else {
            return Some(AirTvResult::BudgetExhausted { fuel_used, fuel_limit: fuel, vectors_checked });
        };
        vectors_checked += 1;
        if air_refines(before_outcome, after_outcome) {
            return None;
        }
        Some(AirTvResult::Counterexample(AirCounterexample {
            inputs: *inputs,
            param_count: params,
            width: bits,
            before_outcome,
            after_outcome,
        }))
    };

    // Stage 1: Full-width edge-case concrete refinement vectors.
    let (edges, edge_len) = edge_values_for_width(width);
    match params {
        0 => {
            if let Some(result) = check(width, &[0; MAX_AIR_PARAMS]) {
                return result;
            }
            return AirTvResult::Verified {
                width,
                exhaustive_width: width,
                exact_exhaustive: true,
                vectors_checked,
                fuel_used,
                rlimit,
            };
        }
        1 => {
            for &e0 in edges.iter().take(edge_len) {
                let mut inputs = [0u64; MAX_AIR_PARAMS];
                inputs[0] = e0;
                if let Some(result) = check(width, &inputs) {
                    return result;
                }
            }
        }
        2 => {
            for &e0 in edges.iter().take(edge_len) {
                for &e1 in edges.iter().take(edge_len) {
                    let mut inputs = [0u64; MAX_AIR_PARAMS];
                    inputs[0] = e0;
                    inputs[1] = e1;
                    if let Some(result) = check(width, &inputs) {
                        return result;
                    }
                }
            }
        }
        3..=u8::MAX => {
            // Diagonal + single-parameter edge sweeps for 3..=8 parameters.
            for &e in edges.iter().take(edge_len) {
                let mut inputs = [0; MAX_AIR_PARAMS];
                for slot in inputs.iter_mut().take(usize::from(params)) {
                    *slot = e;
                }
                if let Some(result) = check(width, &inputs) {
                    return result;
                }
                if e != 0 {
                    for p in 0..usize::from(params) {
                        let mut single = [0; MAX_AIR_PARAMS];
                        let Some(slot) = single.get_mut(p) else { break };
                        *slot = e;
                        if let Some(result) = check(width, &single) {
                            return result;
                        }
                    }
                }
            }
        }
    }

    // Stage 2: When arithmetic cannot be narrowed, still check the small input
    // grid at full width. This is sampling only, so exhaustive_width stays zero.
    let exh_w = choose_reduced_exhaustive_width(before, after);
    let (input_w, eval_w) = if exh_w == 0 {
        (exhaustive_input_width(before), width)
    } else {
        (exh_w, exh_w)
    };
    if input_w > 0 {
        let domain: u64 = 1u64 << input_w;
        let mut total: u64 = 1;
        let mut p = 0u8;
        while p < params {
            total = total.saturating_mul(domain);
            p += 1;
        }
        let mut code: u64 = 0;
        while code < total {
            let mut tmp = code;
            let mut rw_inputs = [0u64; MAX_AIR_PARAMS];
            for slot in rw_inputs.iter_mut().take(usize::from(params)) {
                *slot = tmp & (domain - 1);
                tmp >>= input_w;
            }
            if let Some(result) = check(eval_w, &rw_inputs) {
                if eval_w == width || !matches!(result, AirTvResult::Counterexample(_)) {
                    return result;
                }
                // Lift the candidate both zero-extended and sign-extended.
                let mut sext_inputs = [0u64; MAX_AIR_PARAMS];
                for (slot, &value) in sext_inputs.iter_mut().zip(&rw_inputs).take(usize::from(params)) {
                    *slot = sign_extend_from_to(value, input_w, width);
                }
                for cand in [rw_inputs, sext_inputs] {
                    if let Some(result) = check(width, &cand) {
                        return result;
                    }
                }
            }
            code += 1;
        }
    }

    // If Stage 2 already checked 100% of the full-width domain exhaustively, skip random sampling.
    if exh_w != width {
        // Stage 3: Deterministic SplitMix64 concrete refinement vectors at full `width`.
        let mask = mask_width(width);
        let mut rng = SPLITMIX_SEED ^ u64::from(width) ^ (u64::from(params) << 8);
        let mut i = 0u64;
        while i < DEFAULT_SEEDED_VECTORS {
            let mut inputs = [0u64; MAX_AIR_PARAMS];
            for slot in inputs.iter_mut().take(usize::from(params)) {
                *slot = splitmix64(&mut rng) & mask;
            }
            if let Some(result) = check(width, &inputs) {
                return result;
            }
            i += 1;
        }
    }

    AirTvResult::Verified {
        width,
        exhaustive_width: exh_w,
        exact_exhaustive: exh_w == width,
        vectors_checked,
        fuel_used,
        rlimit,
    }
}

/// Emit a deterministic, self-contained SMT-LIB2 `QF_BV` refinement-check query with
/// `(set-option :rlimit <rlimit>)` (ZERO wall-clock timeouts!).
///
/// The emitted query is `unsat` iff `before ⊑ after` holds for ALL bitvector inputs of width `W`.
pub fn emit_smtlib2_qf_bv(
    before: &AirFunc,
    after: &AirFunc,
    rlimit: u64,
) -> Result<String, AirMalformedError> using alloc: Alloc<'_> {
    validate_pair(before, after)?;

    let w = before.width;
    let mut buffer = LinearGuard::new(String::with_capacity(1024), |s| s.drop_with(alloc));
    let out = &mut *buffer;
    out.push_str("; Blaze Opt-In AIR Translation Validation (Alive2 QF_BV)\n");
    out.push_str("(set-logic QF_BV)\n");
    format_into(out, format_args!("(set-option :rlimit {rlimit})\n"));
    for p in 0..before.param_count {
        format_into(out, format_args!("(declare-const p{p} (_ BitVec {w}))\n"));
    }

    emit_func_smt(out, "b", before);
    emit_func_smt(out, "a", after);

    let br = before.root.0;
    let ar = after.root.0;
    format_into(out, format_args!(
        "(assert (and (not b{br}_ub) (or a{ar}_ub (not (= b{br}_trap a{ar}_trap)) (and (not b{br}_trap) (not (= b{br}_val a{ar}_val))))))\n"
    ));
    out.push_str("(check-sat)\n");
    Ok(LinearGuard::dismiss(buffer))
}

fn emit_func_smt(out: &mut String, prefix: &str, func: &AirFunc) using alloc: Alloc<'_> {
    enum Bin {
        Plain,
        UnsignedAdd,
        SignedAdd,
        Shift,
        UnsignedDiv,
        SignedDiv,
        Comparison,
    }

    let w = func.width;
    let mask = mask_width(w);
    let sbit = sign_bit(w);
    let all_ones = mask;

    for (idx, &op) in func.nodes.iter().enumerate() {
        let (a, b, smt_op, kind) = match op {
            AirOp::Param(p) => {
                format_into(out, format_args!("(define-fun {prefix}{idx}_ub () Bool false)\n"));
                format_into(out, format_args!("(define-fun {prefix}{idx}_trap () Bool false)\n"));
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) p{p})\n"
                ));
                continue;
            }
            AirOp::Const(c) => {
                let cv = c & mask;
                format_into(out, format_args!("(define-fun {prefix}{idx}_ub () Bool false)\n"));
                format_into(out, format_args!("(define-fun {prefix}{idx}_trap () Bool false)\n"));
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (_ bv{cv} {w}))\n"
                ));
                continue;
            }
            AirOp::Trap => {
                format_into(out, format_args!("(define-fun {prefix}{idx}_ub () Bool false)\n"));
                format_into(out, format_args!("(define-fun {prefix}{idx}_trap () Bool true)\n"));
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (_ bv0 {w}))\n"
                ));
                continue;
            }
            AirOp::Ub => {
                format_into(out, format_args!("(define-fun {prefix}{idx}_ub () Bool true)\n"));
                format_into(out, format_args!("(define-fun {prefix}{idx}_trap () Bool false)\n"));
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (_ bv0 {w}))\n"
                ));
                continue;
            }
            AirOp::Not(a) => {
                let a = a.0;
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_ub () Bool {prefix}{a}_ub)\n"
                ));
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_trap () Bool {prefix}{a}_trap)\n"
                ));
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (bvnot {prefix}{a}_val))\n"
                ));
                continue;
            }
            AirOp::Neg(a) => {
                let a = a.0;
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_ub () Bool {prefix}{a}_ub)\n"
                ));
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_trap () Bool {prefix}{a}_trap)\n"
                ));
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (bvneg {prefix}{a}_val))\n"
                ));
                continue;
            }
            AirOp::Select { cond, then_v, else_v } => {
                let c = cond.0;
                let t = then_v.0;
                let e = else_v.0;
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_ub () Bool (or {prefix}{c}_ub (and (not {prefix}{c}_trap) (ite (not (= {prefix}{c}_val (_ bv0 {w}))) {prefix}{t}_ub {prefix}{e}_ub))))\n"
                ));
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_trap () Bool (or (and (not {prefix}{c}_ub) {prefix}{c}_trap) (and (not {prefix}{c}_ub) (not {prefix}{c}_trap) (ite (not (= {prefix}{c}_val (_ bv0 {w}))) {prefix}{t}_trap {prefix}{e}_trap))))\n"
                ));
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (ite (not (= {prefix}{c}_val (_ bv0 {w}))) {prefix}{t}_val {prefix}{e}_val))\n"
                ));
                continue;
            }
            AirOp::Assume { cond, val } => {
                let c = cond.0;
                let v = val.0;
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_ub () Bool (or {prefix}{c}_ub (and (not {prefix}{c}_trap) (or (= {prefix}{c}_val (_ bv0 {w})) {prefix}{v}_ub))))\n"
                ));
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_trap () Bool (or (and (not {prefix}{c}_ub) {prefix}{c}_trap) (and (not {prefix}{c}_ub) (not {prefix}{c}_trap) (not (= {prefix}{c}_val (_ bv0 {w}))) {prefix}{v}_trap)))\n"
                ));
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) {prefix}{v}_val)\n"
                ));
                continue;
            }
            AirOp::Add(a, b) => (a, b, "bvadd", Bin::Plain),
            AirOp::Sub(a, b) => (a, b, "bvsub", Bin::Plain),
            AirOp::Mul(a, b) => (a, b, "bvmul", Bin::Plain),
            AirOp::BitAnd(a, b) => (a, b, "bvand", Bin::Plain),
            AirOp::BitOr(a, b) => (a, b, "bvor", Bin::Plain),
            AirOp::BitXor(a, b) => (a, b, "bvxor", Bin::Plain),
            AirOp::AddNuw(a, b) => (a, b, "bvadd", Bin::UnsignedAdd),
            AirOp::AddNsw(a, b) => (a, b, "bvadd", Bin::SignedAdd),
            AirOp::Shl(a, b) => (a, b, "bvshl", Bin::Shift),
            AirOp::LShr(a, b) => (a, b, "bvlshr", Bin::Shift),
            AirOp::AShr(a, b) => (a, b, "bvashr", Bin::Shift),
            AirOp::UDiv(a, b) => (a, b, "bvudiv", Bin::UnsignedDiv),
            AirOp::URem(a, b) => (a, b, "bvurem", Bin::UnsignedDiv),
            AirOp::SDiv(a, b) => (a, b, "bvsdiv", Bin::SignedDiv),
            // bvsrem uses unsigned magnitudes, so even at width 1, MIN % -1 is zero.
            AirOp::SRem(a, b) => (a, b, "bvsrem", Bin::UnsignedDiv),
            AirOp::Eq(a, b) => (a, b, "=", Bin::Comparison),
            AirOp::Ult(a, b) => (a, b, "bvult", Bin::Comparison),
            AirOp::Slt(a, b) => (a, b, "bvslt", Bin::Comparison),
        };
        let (a, b) = (a.0, b.0);
        match kind {
            Bin::Plain | Bin::Comparison => {}
            Bin::UnsignedAdd => format_into(out, format_args!(
                "(define-fun {prefix}{idx}_ovf () Bool (= ((_ extract {w} {w}) (bvadd ((_ zero_extend 1) {prefix}{a}_val) ((_ zero_extend 1) {prefix}{b}_val))) #b1))\n"
            )),
            Bin::SignedAdd => {
                let wm1 = w - 1;
                format_into(out, format_args!(
                    "(define-fun {prefix}{idx}_ovf () Bool (let ((s (bvadd ((_ sign_extend 1) {prefix}{a}_val) ((_ sign_extend 1) {prefix}{b}_val)))) (not (= ((_ extract {w} {w}) s) ((_ extract {wm1} {wm1}) s)))))\n"
                ));
            }
            // Extend tiny widths so the shift limit itself cannot truncate.
            Bin::Shift => format_into(out, format_args!(
                "(define-fun {prefix}{idx}_ovf () Bool (bvuge ((_ zero_extend 8) {prefix}{b}_val) (_ bv{w} {})))\n", u16::from(w) + 8
            )),
            Bin::UnsignedDiv => format_into(out, format_args!(
                "(define-fun {prefix}{idx}_trp () Bool (= {prefix}{b}_val (_ bv0 {w})))\n"
            )),
            Bin::SignedDiv => format_into(out, format_args!(
                "(define-fun {prefix}{idx}_trp () Bool (or (= {prefix}{b}_val (_ bv0 {w})) (and (= {prefix}{a}_val (_ bv{sbit} {w})) (= {prefix}{b}_val (_ bv{all_ones} {w})))))\n"
            )),
        }
        let overflow = matches!(kind, Bin::UnsignedAdd | Bin::SignedAdd | Bin::Shift);
        let trap = matches!(kind, Bin::UnsignedDiv | Bin::SignedDiv);
        emit_strict_bin_guards(out, prefix, idx, a, b, overflow, trap);
        if matches!(kind, Bin::Comparison) {
            format_into(out, format_args!(
                "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (ite ({smt_op} {prefix}{a}_val {prefix}{b}_val) (_ bv1 {w}) (_ bv0 {w})))\n"
            ));
        } else {
            format_into(out, format_args!(
                "(define-fun {prefix}{idx}_val () (_ BitVec {w}) ({smt_op} {prefix}{a}_val {prefix}{b}_val))\n"
            ));
        }
    }
}

fn emit_strict_bin_guards(
    out: &mut String,
    prefix: &str,
    idx: usize,
    a: u16,
    b: u16,
    overflow: bool,
    trap: bool,
) using alloc: Alloc<'_> {
    format_into(out, format_args!(
        "(define-fun {prefix}{idx}_ub () Bool (or {prefix}{a}_ub (and (not {prefix}{a}_trap) {prefix}{b}_ub)"
    ));
    if overflow {
        format_into(out, format_args!(
            " (and (not {prefix}{a}_trap) (not {prefix}{b}_trap) {prefix}{idx}_ovf)"
        ));
    }
    out.push_str("))\n");

    format_into(out, format_args!(
        "(define-fun {prefix}{idx}_trap () Bool (or (and (not {prefix}{a}_ub) {prefix}{a}_trap) (and (not {prefix}{a}_ub) (not {prefix}{a}_trap) (not {prefix}{b}_ub) {prefix}{b}_trap)"
    ));
    if trap {
        format_into(out, format_args!(
            " (and (not {prefix}{a}_ub) (not {prefix}{a}_trap) (not {prefix}{b}_ub) (not {prefix}{b}_trap) {prefix}{idx}_trp)"
        ));
    }
    out.push_str("))\n");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn signed_min_overflow_traps_only_for_division() {
        let alloc = test_alloc();
        with alloc = alloc {
            for w in [1u8, 8, 32, 64] {
                let min = sign_bit(w);
                let neg_one = mask_width(w);
                let mut b = LinearGuard::new(AirFuncBuilder::new(w, 1), |b| b.drop_with(alloc));
                let x = b.push(AirOp::Param(0));
                let minus_one = b.push(AirOp::Const(neg_one));
                let rem = b.push(AirOp::SRem(x, minus_one));
                let div = b.push(AirOp::SDiv(x, minus_one));
                let mut before = LinearGuard::new(LinearGuard::dismiss(b).finish(rem), |f| f.drop_with(alloc));
                assert_eq!(eval_binop(AirOp::SDiv(x, minus_one), min, neg_one, w, neg_one), Some(AirOutcome::Trap));

                let mut a = LinearGuard::new(AirFuncBuilder::new(w, 1), |a| a.drop_with(alloc));
                let zero = a.push(AirOp::Const(0));
                let trap = a.push(AirOp::Trap);
                let mut after = LinearGuard::new(LinearGuard::dismiss(a).finish(zero), |f| f.drop_with(alloc));
                assert!(matches!(
                    validate_air_refinement(&before, &after, 10_000),
                    AirTvResult::Verified { .. }
                ));

                let query = LinearGuard::new(
                    emit_smtlib2_qf_bv(&before, &after, 10_000).expect("emit signed operations"),
                    |s| s.drop_with(alloc),
                );
                let rem_guard = crate::guarded::format_scratch(alloc, format_args!(
                    "(define-fun b2_trp () Bool (= b1_val (_ bv0 {w})))"
                ));
                let div_guard = crate::guarded::format_scratch(alloc, format_args!(
                    "(define-fun b3_trp () Bool (or (= b1_val (_ bv0 {w})) (and (= b0_val (_ bv{min} {w})) (= b1_val (_ bv{neg_one} {w})))))"
                ));
                assert!(query.as_str().contains(rem_guard.as_str()));
                assert!(query.as_str().contains(div_guard.as_str()));
                assert!(query.as_str().contains("(bvsrem b0_val b1_val)"));
                assert!(query.as_str().contains("(bvsdiv b0_val b1_val)"));

                before.nodes[0] = AirOp::Const(min);
                before.param_count = 0;
                after.param_count = 0;
                after.root = trap;
                assert!(matches!(
                    validate_air_refinement(&before, &after, 10),
                    AirTvResult::Counterexample(AirCounterexample {
                        before_outcome: AirOutcome::Ok(0), after_outcome: AirOutcome::Trap, ..
                    })
                ));
                before.root = div;
                assert!(matches!(
                    validate_air_refinement(&before, &after, 10),
                    AirTvResult::Verified { exact_exhaustive: true, .. }
                ));
                for op in [AirOp::UDiv(x, x), AirOp::URem(x, x), AirOp::SDiv(x, x), AirOp::SRem(x, x)] {
                    assert_eq!(eval_binop(op, min, 0, w, neg_one), Some(AirOutcome::Trap));
                }
            }
        }
    }

    #[test]
    fn air_shift_boundaries_use_the_width_masked_operand() {
        let x = AirNodeId(0);
        for w in [1u8, 8, 32, 64] {
            let mask = mask_width(w);
            let min = sign_bit(w);
            let limit = u64::from(w);
            for (op, lhs, last) in [
                (AirOp::Shl(x, x), 1, min),
                (AirOp::LShr(x, x), min, 1),
                (AirOp::AShr(x, x), min, mask),
            ] {
                assert_eq!(eval_binop(op, lhs, limit - 1, w, mask), Some(AirOutcome::Ok(last)));
                assert_eq!(eval_binop(op, lhs, limit, w, mask), Some(AirOutcome::Ub));
                // At width 1, the raw count 2 truncates to zero.
                let above = if w == 1 { AirOutcome::Ok(lhs) } else { AirOutcome::Ub };
                assert_eq!(eval_binop(op, lhs, limit + 1, w, mask), Some(above));
            }
        }
    }

    #[test]
    fn reduced_shifts_require_a_known_in_range_count_after_masking() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut b = LinearGuard::new(AirFuncBuilder::new(8, 1), |b| b.drop_with(alloc));
            let x = b.push(AirOp::Param(0));
            let rhs = b.push(AirOp::Const(0x105));
            let sh = b.push(AirOp::Shl(x, rhs));
            let mut f = LinearGuard::new(LinearGuard::dismiss(b).finish(sh), |f| f.drop_with(alloc));
            for op in [AirOp::Shl(x, rhs), AirOp::LShr(x, rhs), AirOp::AShr(x, rhs)] {
                f.nodes[2] = op;
                f.nodes[1] = AirOp::Const(0x105);
                assert_eq!(choose_reduced_exhaustive_width(&f, &f), 6);
                f.nodes[1] = AirOp::Const(0x106);
                assert_eq!(choose_reduced_exhaustive_width(&f, &f), 0);
                f.nodes[1] = AirOp::Param(0);
                assert_eq!(choose_reduced_exhaustive_width(&f, &f), 0);
            }
            f.width = 1;
            f.param_count = 8;
            let query = LinearGuard::new(
                emit_smtlib2_qf_bv(&f, &f, 10_000).expect("emit one-bit right shift"),
                |s| s.drop_with(alloc),
            );
            assert!(query.as_str().contains("(bvuge ((_ zero_extend 8) b1_val) (_ bv1 9))"));
            assert!(query.as_str().contains("(bvashr b0_val b1_val)"));
            assert!(matches!(
                validate_air_refinement(&f, &f, 10_000),
                AirTvResult::Verified { exhaustive_width: 1, exact_exhaustive: true, .. }
            ));
        }
    }

    #[test]
    fn dynamic_shift_grid_keeps_full_width_outcomes() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut b = LinearGuard::new(AirFuncBuilder::new(8, 1), |b| b.drop_with(alloc));
            let x = b.push(AirOp::Param(0));
            let six = b.push(AirOp::Const(6));
            let cond = b.push(AirOp::Eq(x, six));
            let shift = b.push(AirOp::Shl(x, x));
            let zero = b.push(AirOp::Const(0));
            let sel = b.push(AirOp::Select { cond, then_v: shift, else_v: zero });
            let before = LinearGuard::new(LinearGuard::dismiss(b).finish(sel), |f| f.drop_with(alloc));
            let mut a = LinearGuard::new(AirFuncBuilder::new(8, 1), |a| a.drop_with(alloc));
            let z = a.push(AirOp::Const(0));
            let after = LinearGuard::new(LinearGuard::dismiss(a).finish(z), |f| f.drop_with(alloc));
            // Six is outside the edge set. At six bits this shift is UB, hiding the mismatch.
            let AirTvResult::Counterexample(ce) = validate_air_refinement(&before, &after, 200) else {
                panic!("expected full-width witness");
            };
            assert_eq!(ce.active_inputs(), &[6]);
            assert_eq!(ce.width, 8);
            assert_eq!(ce.before_outcome, AirOutcome::Ok(128));
        }
    }

    #[test]
    fn full_width_edges_vary_one_parameter_at_a_time() {
        let alloc = test_alloc();
        with alloc = alloc {
            let mut b = LinearGuard::new(AirFuncBuilder::new(64, 3), |b| b.drop_with(alloc));
            let x = b.push(AirOp::Param(0));
            let before = LinearGuard::new(LinearGuard::dismiss(b).finish(x), |f| f.drop_with(alloc));
            let mut a = LinearGuard::new(AirFuncBuilder::new(64, 3), |a| a.drop_with(alloc));
            let y = a.push(AirOp::Param(1));
            let after = LinearGuard::new(LinearGuard::dismiss(a).finish(y), |f| f.drop_with(alloc));
            let AirTvResult::Counterexample(ce) = validate_air_refinement(&before, &after, 6) else {
                panic!("expected off-diagonal witness");
            };
            assert_eq!(ce.active_inputs(), &[1, 0, 0]);
        }
    }

    #[test]
    fn valid_algebraic_optimizations_pass_tv() {
        let alloc = test_alloc();
        with alloc = alloc {
            // 1. `x + 0 -> x` (64-bit)
            let mut b1 = LinearGuard::new(AirFuncBuilder::new(64, 1), |b| b.drop_with(alloc));
            let x = b1.push(AirOp::Param(0));
            let zero = b1.push(AirOp::Const(0));
            let add0 = b1.push(AirOp::Add(x, zero));
            let before1 = LinearGuard::new(LinearGuard::dismiss(b1).finish(add0), |f| f.drop_with(alloc));

            let mut a1 = LinearGuard::new(AirFuncBuilder::new(64, 1), |b| b.drop_with(alloc));
            let x_after = a1.push(AirOp::Param(0));
            let after1 = LinearGuard::new(LinearGuard::dismiss(a1).finish(x_after), |f| f.drop_with(alloc));

            let res1 = validate_air_refinement(&before1, &after1, 100_000);
            assert!(
                matches!(res1, AirTvResult::Verified { width: 64, vectors_checked, .. } if vectors_checked > 0),
                "x + 0 -> x must verify, got {res1:?}"
            );

            // 2. `x * 2 -> x << 1` (64-bit)
            let mut b2 = LinearGuard::new(AirFuncBuilder::new(64, 1), |b| b.drop_with(alloc));
            let x2 = b2.push(AirOp::Param(0));
            let two = b2.push(AirOp::Const(2));
            let mul2 = b2.push(AirOp::Mul(x2, two));
            let before2 = LinearGuard::new(LinearGuard::dismiss(b2).finish(mul2), |f| f.drop_with(alloc));

            let mut a2 = LinearGuard::new(AirFuncBuilder::new(64, 1), |b| b.drop_with(alloc));
            let x2a = a2.push(AirOp::Param(0));
            let one = a2.push(AirOp::Const(1));
            let shl1 = a2.push(AirOp::Shl(x2a, one));
            let after2 = LinearGuard::new(LinearGuard::dismiss(a2).finish(shl1), |f| f.drop_with(alloc));

            let res2 = validate_air_refinement(&before2, &after2, 100_000);
            assert!(
                matches!(res2, AirTvResult::Verified { width: 64, exhaustive_width: 6, .. }),
                "x * 2 -> x << 1 must verify with reduced-width exhaustive check, got {res2:?}"
            );

            // 3. UB refinement: `add_nuw(x, 1) -> add(x, 1)` is VALID (UB refines to Ok(0) on wrap).
            let mut b3 = LinearGuard::new(AirFuncBuilder::new(8, 1), |b| b.drop_with(alloc));
            let x3 = b3.push(AirOp::Param(0));
            let c1 = b3.push(AirOp::Const(1));
            let nuw = b3.push(AirOp::AddNuw(x3, c1));
            let before3 = LinearGuard::new(LinearGuard::dismiss(b3).finish(nuw), |f| f.drop_with(alloc));

            let mut a3 = LinearGuard::new(AirFuncBuilder::new(8, 1), |b| b.drop_with(alloc));
            let x3a = a3.push(AirOp::Param(0));
            let c1a = a3.push(AirOp::Const(1));
            let plain = a3.push(AirOp::Add(x3a, c1a));
            let after3 = LinearGuard::new(LinearGuard::dismiss(a3).finish(plain), |f| f.drop_with(alloc));

            let res3 = validate_air_refinement(&before3, &after3, 100_000);
            assert!(
                matches!(res3, AirTvResult::Verified { width: 8, .. }),
                "dropping nuw (UB -> Ok) must refine validly, got {res3:?}"
            );
        }
    }

    #[test]
    fn unsound_signed_div2_to_ashr1_rejected_with_concrete_counterexample() {
        let alloc = test_alloc();
        with alloc = alloc {
            // `x / 2` (signed) -> `x >> 1` (arithmetic right shift): UNSOUND for negative odd `x`!
            let mut b = LinearGuard::new(AirFuncBuilder::new(32, 1), |b| b.drop_with(alloc));
            let x = b.push(AirOp::Param(0));
            let two = b.push(AirOp::Const(2));
            let sdiv = b.push(AirOp::SDiv(x, two));
            let before = LinearGuard::new(LinearGuard::dismiss(b).finish(sdiv), |f| f.drop_with(alloc));

            let mut a = LinearGuard::new(AirFuncBuilder::new(32, 1), |b| b.drop_with(alloc));
            let xa = a.push(AirOp::Param(0));
            let one = a.push(AirOp::Const(1));
            let ashr = a.push(AirOp::AShr(xa, one));
            let after = LinearGuard::new(LinearGuard::dismiss(a).finish(ashr), |f| f.drop_with(alloc));

            match validate_air_refinement(&before, &after, 100_000) {
                AirTvResult::Counterexample(ce) => {
                    assert_eq!(ce.width, 32);
                    assert_eq!(ce.param_count, 1);
                    assert_ne!(ce.before_outcome, ce.after_outcome);
                    // Witness must be a negative odd integer (e.g. -1 = 0xFFFF_FFFF):
                    // -1 / 2 == 0, whereas -1 >> 1 == -1.
                    assert_eq!(ce.inputs[0], 0xFFFF_FFFF);
                    assert_eq!(ce.before_outcome, AirOutcome::Ok(0));
                    assert_eq!(ce.after_outcome, AirOutcome::Ok(0xFFFF_FFFF));
                }
                other => panic!("expected concrete counterexample for signed x/2 -> x>>1, got {other:?}"),
            }
        }
    }

    #[test]
    fn unsound_trap_introduction_where_before_returned_ok_rejected() {
        let alloc = test_alloc();
        with alloc = alloc {
            // `before`: returns `x` (`Ok(0)` when `x == 0`).
            let mut b = LinearGuard::new(AirFuncBuilder::new(32, 1), |b| b.drop_with(alloc));
            let x = b.push(AirOp::Param(0));
            let before = LinearGuard::new(LinearGuard::dismiss(b).finish(x), |f| f.drop_with(alloc));

            // `after`: traps when `x == 0`, otherwise returns `x`.
            let mut a = LinearGuard::new(AirFuncBuilder::new(32, 1), |b| b.drop_with(alloc));
            let xa = a.push(AirOp::Param(0));
            let zero = a.push(AirOp::Const(0));
            let is_zero = a.push(AirOp::Eq(xa, zero));
            let trap = a.push(AirOp::Trap);
            let sel = a.push(AirOp::Select { cond: is_zero, then_v: trap, else_v: xa });
            let after = LinearGuard::new(LinearGuard::dismiss(a).finish(sel), |f| f.drop_with(alloc));

            match validate_air_refinement(&before, &after, 100_000) {
                AirTvResult::Counterexample(ce) => {
                    assert_eq!(ce.inputs[0], 0);
                    assert_eq!(ce.before_outcome, AirOutcome::Ok(0));
                    assert_eq!(ce.after_outcome, AirOutcome::Trap);
                }
                other => panic!("expected counterexample for trap introduction, got {other:?}"),
            }
        }
    }

    #[test]
    fn deterministic_fuel_budget_and_smtlib2_rlimit_emitter() {
        let counting = blaze_own::testing::Counting::new(test_alloc());
        let erased = blaze_own::Erased::new(&counting);
        let alloc = erased.handle();
        with alloc = alloc {
            let mut b = LinearGuard::new(AirFuncBuilder::new(32, 1), |b| b.drop_with(alloc));
            let x = b.push(AirOp::Param(0));
            let two = b.push(AirOp::Const(2));
            let mul = b.push(AirOp::Mul(x, two));
            let before = LinearGuard::new(LinearGuard::dismiss(b).finish(mul), |f| f.drop_with(alloc));

            let mut a = LinearGuard::new(AirFuncBuilder::new(32, 1), |b| b.drop_with(alloc));
            let xa = a.push(AirOp::Param(0));
            let one = a.push(AirOp::Const(1));
            let shl = a.push(AirOp::Shl(xa, one));
            let after = LinearGuard::new(LinearGuard::dismiss(a).finish(shl), |f| f.drop_with(alloc));

            // Tiny fuel budget deterministically exhausts without any wall-clock timer.
            assert!(matches!(
                validate_air_refinement(&before, &after, 2),
                AirTvResult::BudgetExhausted { fuel_limit: 2, .. }
            ));

            // Deterministic SMT-LIB2 QF_BV query emission includes `:rlimit` and Alive2 negation.
            let smt1 = LinearGuard::new(
                emit_smtlib2_qf_bv(&before, &after, 50_000).expect("emit smt 1"),
                |s| s.drop_with(alloc),
            );
            let smt2 = LinearGuard::new(
                emit_smtlib2_qf_bv(&before, &after, 50_000).expect("emit smt 2"),
                |s| s.drop_with(alloc),
            );
            assert_eq!(smt1.as_str(), smt2.as_str());
            assert!(smt1.as_str().contains("(set-logic QF_BV)"));
            assert!(smt1.as_str().contains("(set-option :rlimit 50000)"));
            assert!(smt1.as_str().contains("bvmul"));
            assert!(smt1.as_str().contains("bvshl"));
            assert!(smt1.as_str().contains("(check-sat)"));
        }
        counting.assert_empty();
    }
}
