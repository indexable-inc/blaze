//! Opt-In Alive2-Style `AIR` Translation Validation (`air_tv`).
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
//!    - Exact reduced-width exhaustive bitvector checking (full-width exhaustive when `width <= 8`
//!      and state space fits in budget; reduced-width exhaustive with full-width witness lifting
//!      for wider bitvectors),
//!    - Deterministic SplitMix64 seeded concrete vectors (fixed seed, zero ambient randomness),
//!    - Deterministic SMT-LIB2 `QF_BV` refinement-negation emitter ([`emit_smtlib2_qf_bv`]) with
//!      `(set-option :rlimit <N>)`.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO, zero external crates.

use core::fmt::{self, Write as _};

use blaze_int::Int;
use blaze_own::{AString, AVec, Alloc};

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
    /// Shift left (`Ub` if shift amount `>= width`).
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
    /// Signed remainder (`Trap` if divisor == 0 or `INT_MIN % -1`).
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
pub struct AirFunc<'a> {
    pub width: u8,
    pub param_count: u8,
    pub nodes: AVec<'a, AirOp>,
    pub root: AirNodeId,
}

/// Ergonomic builder for constructing topological [`AirFunc`] DAGs.
pub struct AirFuncBuilder<'a> {
    width: u8,
    param_count: u8,
    nodes: AVec<'a, AirOp>,
}

impl<'a> AirFuncBuilder<'a> {
    pub fn new_in(width: u8, param_count: u8, alloc: Alloc<'a>) -> Self {
        Self { width, param_count, nodes: AVec::new_in(alloc) }
    }

    pub fn push(&mut self, op: AirOp) -> AirNodeId {
        let id = AirNodeId(self.nodes.len().narrow_or_stop::<u16>());
        self.nodes.push(op);
        id
    }

    pub fn finish(self, root: AirNodeId) -> AirFunc<'a> {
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
        &self.inputs[..usize::from(self.param_count)]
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
const fn mask_width(width: u8) -> u64 {
    if width >= 64 { u64::MAX } else { (1u64 << width) - 1 }
}

#[inline]
const fn sign_bit(width: u8) -> u64 {
    1u64 << (width - 1)
}

#[inline]
const fn to_signed(val: u64, width: u8) -> i64 {
    let masked = val & mask_width(width);
    if width >= 64 {
        masked.cast_signed()
    } else {
        let shift = u32::from(64 - width);
        masked.wrapping_shl(shift).cast_signed().wrapping_shr(shift)
    }
}

#[inline]
const fn sign_extend_from_to(val: u64, from_w: u8, to_w: u8) -> u64 {
    to_signed(val, from_w).cast_unsigned() & mask_width(to_w)
}

fn validate_func(func: &AirFunc<'_>) -> Result<(), AirMalformedError> {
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
        let node_id = AirNodeId(idx.narrow_or_stop::<u16>());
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

fn validate_pair(before: &AirFunc<'_>, after: &AirFunc<'_>) -> Result<(), AirMalformedError> {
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
    func: &AirFunc<'_>,
    width: u8,
    inputs: &[u64; MAX_AIR_PARAMS],
    fuel_used: &mut u64,
    fuel_limit: u64,
) -> Option<AirOutcome> {
    let mut cache: [Option<AirOutcome>; MAX_AIR_NODES] = [None; MAX_AIR_NODES];
    eval_node(func, func.root, width, inputs, &mut cache, fuel_used, fuel_limit)
}

fn eval_node(
    func: &AirFunc<'_>,
    node: AirNodeId,
    width: u8,
    inputs: &[u64; MAX_AIR_PARAMS],
    cache: &mut [Option<AirOutcome>; MAX_AIR_NODES],
    fuel_used: &mut u64,
    fuel_limit: u64,
) -> Option<AirOutcome> {
    let idx = usize::from(node.0);
    if let Some(cached) = cache[idx] {
        return Some(cached);
    }
    if *fuel_used >= fuel_limit {
        return None;
    }
    *fuel_used += 1;

    let mask = mask_width(width);
    let op = func.nodes[idx];

    let outcome = match op {
        AirOp::Param(p) => AirOutcome::Ok(inputs[usize::from(p)] & mask),
        AirOp::Const(c) => AirOutcome::Ok(c & mask),
        AirOp::Trap => AirOutcome::Trap,
        AirOp::Ub => AirOutcome::Ub,
        AirOp::Not(a) => match eval_node(func, a, width, inputs, cache, fuel_used, fuel_limit)? {
            AirOutcome::Ok(v) => AirOutcome::Ok((!v) & mask),
            other => other,
        },
        AirOp::Neg(a) => match eval_node(func, a, width, inputs, cache, fuel_used, fuel_limit)? {
            AirOutcome::Ok(v) => AirOutcome::Ok(v.wrapping_neg() & mask),
            other => other,
        },
        AirOp::Select { cond, then_v, else_v } => {
            match eval_node(func, cond, width, inputs, cache, fuel_used, fuel_limit)? {
                AirOutcome::Ok(c) => {
                    let chosen = if c != 0 { then_v } else { else_v };
                    eval_node(func, chosen, width, inputs, cache, fuel_used, fuel_limit)?
                }
                other => other,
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
                other => other,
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
                other => {
                    cache[idx] = Some(other);
                    return Some(other);
                }
            };
            let rhs = match eval_node(func, b, width, inputs, cache, fuel_used, fuel_limit)? {
                AirOutcome::Ok(v) => v,
                other => {
                    cache[idx] = Some(other);
                    return Some(other);
                }
            };
            eval_binop(op, lhs, rhs, width, mask)
        }
    };

    cache[idx] = Some(outcome);
    Some(outcome)
}

fn eval_binop(op: AirOp, lhs: u64, rhs: u64, width: u8, mask: u64) -> AirOutcome {
    let a = lhs & mask;
    let b = rhs & mask;
    match op {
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
                let sh = b.narrow_or_stop::<u32>();
                AirOutcome::Ok(a.wrapping_shl(sh) & mask)
            }
        }
        AirOp::LShr(_, _) => {
            if b >= u64::from(width) {
                AirOutcome::Ub
            } else {
                let sh = b.narrow_or_stop::<u32>();
                AirOutcome::Ok(a.wrapping_shr(sh) & mask)
            }
        }
        AirOp::AShr(_, _) => {
            if b >= u64::from(width) {
                AirOutcome::Ub
            } else {
                let sh = b.narrow_or_stop::<u32>();
                AirOutcome::Ok(to_signed(a, width).wrapping_shr(sh).cast_unsigned() & mask)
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
                AirOutcome::Ok(sa.wrapping_div(sb).cast_unsigned() & mask)
            }
        }
        AirOp::SRem(_, _) => {
            let sa = to_signed(a, width);
            let sb = to_signed(b, width);
            let min_s = if width == 64 { i64::MIN } else { -(1i64 << (width - 1)) };
            if sb == 0 || (sa == min_s && sb == -1) {
                AirOutcome::Trap
            } else {
                AirOutcome::Ok(sa.wrapping_rem(sb).cast_unsigned() & mask)
            }
        }
        AirOp::Eq(_, _) => AirOutcome::Ok(u64::from(a == b) & mask),
        AirOp::Ult(_, _) => AirOutcome::Ok(u64::from(a < b) & mask),
        AirOp::Slt(_, _) => AirOutcome::Ok(u64::from(to_signed(a, width) < to_signed(b, width)) & mask),
        _ => unreachable!("eval_binop only called for binary AirOp variants"),
    }
}

fn check_single_vector(
    before: &AirFunc<'_>,
    after: &AirFunc<'_>,
    width: u8,
    inputs: &[u64; MAX_AIR_PARAMS],
    fuel_used: &mut u64,
    fuel_limit: u64,
    vectors_checked: &mut u64,
) -> Result<Option<(AirOutcome, AirOutcome)>, ()> {
    let Some(b_out) = eval_air_at_width(before, width, inputs, fuel_used, fuel_limit) else {
        return Err(());
    };
    let Some(a_out) = eval_air_at_width(after, width, inputs, fuel_used, fuel_limit) else {
        return Err(());
    };
    *vectors_checked += 1;
    if air_refines(b_out, a_out) {
        Ok(None)
    } else {
        Ok(Some((b_out, a_out)))
    }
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
        if !out[..len].contains(&v) {
            out[len] = v;
            len += 1;
        }
    }
    (out, len)
}

fn splitmix64_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn choose_reduced_exhaustive_width(before: &AirFunc<'_>, after: &AirFunc<'_>) -> u8 {
    let target = match before.param_count {
        0 => before.width,
        1 => before.width.min(6), // <= 64 combinations
        2 => before.width.min(4), // <= 256 combinations
        3 => before.width.min(3), // <= 512 combinations
        4 => before.width.min(2), // <= 256 combinations
        _ => return 0,
    };
    if target == before.width {
        return target;
    }
    // Only reduce width when all constants in both functions fit cleanly in `target` bits and
    // any constant shift RHS is strictly `< target` (width-polymorphic safety).
    let target_mask = mask_width(target);
    for func in [before, after] {
        for &op in func.nodes.iter() {
            match op {
                AirOp::Const(c) => {
                    let full = c & mask_width(func.width);
                    let fits_u = (full & !target_mask) == 0;
                    let fits_s = sign_extend_from_to(full, target, func.width) == full;
                    if !fits_u && !fits_s {
                        return 0;
                    }
                }
                AirOp::Shl(_, rhs) | AirOp::LShr(_, rhs) | AirOp::AShr(_, rhs) => {
                    if let AirOp::Const(sh) = func.nodes[usize::from(rhs.0)]
                        && sh >= u64::from(target)
                    {
                        return 0;
                    }
                }
                _ => {}
            }
        }
    }
    target
}

/// Validate Alive2-style refinement `before ⊑ after` under a strictly deterministic `fuel` budget.
///
/// Zero wall-clock timeouts, zero ambient randomness, zero heap allocations.
pub fn validate_air_refinement(
    before: &AirFunc<'_>,
    after: &AirFunc<'_>,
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

    // Special case: 0-parameter constant function — 1 exact evaluation suffices.
    if params == 0 {
        let inputs = [0u64; MAX_AIR_PARAMS];
        return match check_single_vector(
            before,
            after,
            width,
            &inputs,
            &mut fuel_used,
            fuel,
            &mut vectors_checked,
        ) {
            Err(()) => AirTvResult::BudgetExhausted {
                fuel_used,
                fuel_limit: fuel,
                vectors_checked,
            },
            Ok(Some((before_outcome, after_outcome))) => {
                AirTvResult::Counterexample(AirCounterexample {
                    inputs,
                    param_count: 0,
                    width,
                    before_outcome,
                    after_outcome,
                })
            }
            Ok(None) => AirTvResult::Verified {
                width,
                exhaustive_width: width,
                exact_exhaustive: true,
                vectors_checked,
                fuel_used,
                rlimit,
            },
        };
    }

    // Stage 1: Full-width edge-case concrete refinement vectors.
    let (edges, edge_len) = edge_values_for_width(width);
    match params {
        1 => {
            for &e0 in &edges[..edge_len] {
                let mut inputs = [0u64; MAX_AIR_PARAMS];
                inputs[0] = e0;
                match check_single_vector(
                    before,
                    after,
                    width,
                    &inputs,
                    &mut fuel_used,
                    fuel,
                    &mut vectors_checked,
                ) {
                    Err(()) => {
                        return AirTvResult::BudgetExhausted {
                            fuel_used,
                            fuel_limit: fuel,
                            vectors_checked,
                        };
                    }
                    Ok(Some((before_outcome, after_outcome))) => {
                        return AirTvResult::Counterexample(AirCounterexample {
                            inputs,
                            param_count: params,
                            width,
                            before_outcome,
                            after_outcome,
                        });
                    }
                    Ok(None) => {}
                }
            }
        }
        2 => {
            for &e0 in &edges[..edge_len] {
                for &e1 in &edges[..edge_len] {
                    let mut inputs = [0u64; MAX_AIR_PARAMS];
                    inputs[0] = e0;
                    inputs[1] = e1;
                    match check_single_vector(
                        before,
                        after,
                        width,
                        &inputs,
                        &mut fuel_used,
                        fuel,
                        &mut vectors_checked,
                    ) {
                        Err(()) => {
                            return AirTvResult::BudgetExhausted {
                                fuel_used,
                                fuel_limit: fuel,
                                vectors_checked,
                            };
                        }
                        Ok(Some((before_outcome, after_outcome))) => {
                            return AirTvResult::Counterexample(AirCounterexample {
                                inputs,
                                param_count: params,
                                width,
                                before_outcome,
                                after_outcome,
                            });
                        }
                        Ok(None) => {}
                    }
                }
            }
        }
        _ => {
            // Diagonal + single-parameter edge sweeps for 3..=8 parameters.
            for &e in &edges[..edge_len] {
                let mut inputs = [e; MAX_AIR_PARAMS];
                for p in usize::from(params)..MAX_AIR_PARAMS {
                    inputs[p] = 0;
                }
                match check_single_vector(
                    before,
                    after,
                    width,
                    &inputs,
                    &mut fuel_used,
                    fuel,
                    &mut vectors_checked,
                ) {
                    Err(()) => {
                        return AirTvResult::BudgetExhausted {
                            fuel_used,
                            fuel_limit: fuel,
                            vectors_checked,
                        };
                    }
                    Ok(Some((before_outcome, after_outcome))) => {
                        return AirTvResult::Counterexample(AirCounterexample {
                            inputs,
                            param_count: params,
                            width,
                            before_outcome,
                            after_outcome,
                        });
                    }
                    Ok(None) => {}
                }
            }
        }
    }

    // Stage 2: Exact reduced-width exhaustive bitvector check.
    let exh_w = choose_reduced_exhaustive_width(before, after);
    if exh_w > 0 {
        let domain: u64 = 1u64 << exh_w;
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
            let mut idx = 0usize;
            while idx < usize::from(params) {
                rw_inputs[idx] = tmp & (domain - 1);
                tmp >>= exh_w;
                idx += 1;
            }
            match check_single_vector(
                before,
                after,
                exh_w,
                &rw_inputs,
                &mut fuel_used,
                fuel,
                &mut vectors_checked,
            ) {
                Err(()) => {
                    return AirTvResult::BudgetExhausted {
                        fuel_used,
                        fuel_limit: fuel,
                        vectors_checked,
                    };
                }
                Ok(Some((b_out, a_out))) => {
                    if exh_w == width {
                        return AirTvResult::Counterexample(AirCounterexample {
                            inputs: rw_inputs,
                            param_count: params,
                            width,
                            before_outcome: b_out,
                            after_outcome: a_out,
                        });
                    }
                    // Lift reduced-width counterexample (zero-extended and sign-extended) to full
                    // `width` so we never report a spurious reduced-width artifact.
                    let mut sext_inputs = [0u64; MAX_AIR_PARAMS];
                    for i in 0..usize::from(params) {
                        sext_inputs[i] = sign_extend_from_to(rw_inputs[i], exh_w, width);
                    }
                    for cand in [rw_inputs, sext_inputs] {
                        match check_single_vector(
                            before,
                            after,
                            width,
                            &cand,
                            &mut fuel_used,
                            fuel,
                            &mut vectors_checked,
                        ) {
                            Err(()) => {
                                return AirTvResult::BudgetExhausted {
                                    fuel_used,
                                    fuel_limit: fuel,
                                    vectors_checked,
                                };
                            }
                            Ok(Some((fb, fa))) => {
                                return AirTvResult::Counterexample(AirCounterexample {
                                    inputs: cand,
                                    param_count: params,
                                    width,
                                    before_outcome: fb,
                                    after_outcome: fa,
                                });
                            }
                            Ok(None) => {}
                        }
                    }
                }
                Ok(None) => {}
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
                *slot = splitmix64_next(&mut rng) & mask;
            }
            match check_single_vector(
                before,
                after,
                width,
                &inputs,
                &mut fuel_used,
                fuel,
                &mut vectors_checked,
            ) {
                Err(()) => {
                    return AirTvResult::BudgetExhausted {
                        fuel_used,
                        fuel_limit: fuel,
                        vectors_checked,
                    };
                }
                Ok(Some((before_outcome, after_outcome))) => {
                    return AirTvResult::Counterexample(AirCounterexample {
                        inputs,
                        param_count: params,
                        width,
                        before_outcome,
                        after_outcome,
                    });
                }
                Ok(None) => {}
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
pub fn emit_smtlib2_qf_bv<'a>(
    before: &AirFunc<'_>,
    after: &AirFunc<'_>,
    rlimit: u64,
    alloc: Alloc<'a>,
) -> Result<AString<'a>, AirMalformedError> {
    validate_pair(before, after)?;

    let w = before.width;
    let mut out = AString::with_capacity_in(1024, alloc);
    let _ = writeln!(&mut out, "; Blaze Opt-In AIR Translation Validation (Alive2 QF_BV)");
    let _ = writeln!(&mut out, "(set-logic QF_BV)");
    let _ = writeln!(&mut out, "(set-option :rlimit {rlimit})");
    for p in 0..before.param_count {
        let _ = writeln!(&mut out, "(declare-const p{p} (_ BitVec {w}))");
    }

    emit_func_smt(&mut out, "b", before);
    emit_func_smt(&mut out, "a", after);

    let br = before.root.0;
    let ar = after.root.0;
    let _ = writeln!(
        &mut out,
        "(assert (and (not b{br}_ub) (or a{ar}_ub (not (= b{br}_trap a{ar}_trap)) (and (not b{br}_trap) (not (= b{br}_val a{ar}_val))))))"
    );
    let _ = writeln!(&mut out, "(check-sat)");
    Ok(out)
}

fn emit_func_smt(out: &mut AString<'_>, prefix: &str, func: &AirFunc<'_>) {
    let w = func.width;
    let mask = mask_width(w);
    let sbit = sign_bit(w);
    let all_ones = mask;

    for (idx, &op) in func.nodes.iter().enumerate() {
        match op {
            AirOp::Param(p) => {
                let _ = writeln!(out, "(define-fun {prefix}{idx}_ub () Bool false)");
                let _ = writeln!(out, "(define-fun {prefix}{idx}_trap () Bool false)");
                let _ = writeln!(out, "(define-fun {prefix}{idx}_val () (_ BitVec {w}) p{p})");
            }
            AirOp::Const(c) => {
                let cv = c & mask;
                let _ = writeln!(out, "(define-fun {prefix}{idx}_ub () Bool false)");
                let _ = writeln!(out, "(define-fun {prefix}{idx}_trap () Bool false)");
                let _ =
                    writeln!(out, "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (_ bv{cv} {w}))");
            }
            AirOp::Trap => {
                let _ = writeln!(out, "(define-fun {prefix}{idx}_ub () Bool false)");
                let _ = writeln!(out, "(define-fun {prefix}{idx}_trap () Bool true)");
                let _ =
                    writeln!(out, "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (_ bv0 {w}))");
            }
            AirOp::Ub => {
                let _ = writeln!(out, "(define-fun {prefix}{idx}_ub () Bool true)");
                let _ = writeln!(out, "(define-fun {prefix}{idx}_trap () Bool false)");
                let _ =
                    writeln!(out, "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (_ bv0 {w}))");
            }
            AirOp::Not(a) => {
                let a = a.0;
                let _ = writeln!(out, "(define-fun {prefix}{idx}_ub () Bool {prefix}{a}_ub)");
                let _ = writeln!(out, "(define-fun {prefix}{idx}_trap () Bool {prefix}{a}_trap)");
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (bvnot {prefix}{a}_val))"
                );
            }
            AirOp::Neg(a) => {
                let a = a.0;
                let _ = writeln!(out, "(define-fun {prefix}{idx}_ub () Bool {prefix}{a}_ub)");
                let _ = writeln!(out, "(define-fun {prefix}{idx}_trap () Bool {prefix}{a}_trap)");
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (bvneg {prefix}{a}_val))"
                );
            }
            AirOp::Select { cond, then_v, else_v } => {
                let c = cond.0;
                let t = then_v.0;
                let e = else_v.0;
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_ub () Bool (or {prefix}{c}_ub (and (not {prefix}{c}_trap) (ite (not (= {prefix}{c}_val (_ bv0 {w}))) {prefix}{t}_ub {prefix}{e}_ub))))"
                );
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_trap () Bool (or (and (not {prefix}{c}_ub) {prefix}{c}_trap) (and (not {prefix}{c}_ub) (not {prefix}{c}_trap) (ite (not (= {prefix}{c}_val (_ bv0 {w}))) {prefix}{t}_trap {prefix}{e}_trap))))"
                );
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (ite (not (= {prefix}{c}_val (_ bv0 {w}))) {prefix}{t}_val {prefix}{e}_val))"
                );
            }
            AirOp::Assume { cond, val } => {
                let c = cond.0;
                let v = val.0;
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_ub () Bool (or {prefix}{c}_ub (and (not {prefix}{c}_trap) (or (= {prefix}{c}_val (_ bv0 {w})) {prefix}{v}_ub))))"
                );
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_trap () Bool (or (and (not {prefix}{c}_ub) {prefix}{c}_trap) (and (not {prefix}{c}_ub) (not {prefix}{c}_trap) (not (= {prefix}{c}_val (_ bv0 {w}))) {prefix}{v}_trap)))"
                );
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) {prefix}{v}_val)"
                );
            }
            AirOp::Add(a, b)
            | AirOp::Sub(a, b)
            | AirOp::Mul(a, b)
            | AirOp::BitAnd(a, b)
            | AirOp::BitOr(a, b)
            | AirOp::BitXor(a, b) => {
                let a = a.0;
                let b = b.0;
                let smt_op = match op {
                    AirOp::Add(_, _) => "bvadd",
                    AirOp::Sub(_, _) => "bvsub",
                    AirOp::Mul(_, _) => "bvmul",
                    AirOp::BitAnd(_, _) => "bvand",
                    AirOp::BitOr(_, _) => "bvor",
                    AirOp::BitXor(_, _) => "bvxor",
                    _ => unreachable!(),
                };
                emit_strict_bin_guards(out, prefix, idx, a, b, "false", "false");
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) ({smt_op} {prefix}{a}_val {prefix}{b}_val))"
                );
            }
            AirOp::AddNuw(a, b) => {
                let a = a.0;
                let b = b.0;
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_ovf () Bool (= ((_ extract {w} {w}) (bvadd ((_ zero_extend 1) {prefix}{a}_val) ((_ zero_extend 1) {prefix}{b}_val))) #b1))"
                );
                emit_strict_bin_guards(
                    out,
                    prefix,
                    idx,
                    a,
                    b,
                    "{ovf}",
                    "false",
                );
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (bvadd {prefix}{a}_val {prefix}{b}_val))"
                );
            }
            AirOp::AddNsw(a, b) => {
                let a = a.0;
                let b = b.0;
                let wm1 = w - 1;
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_ovf () Bool (let ((s (bvadd ((_ sign_extend 1) {prefix}{a}_val) ((_ sign_extend 1) {prefix}{b}_val)))) (not (= ((_ extract {w} {w}) s) ((_ extract {wm1} {wm1}) s)))))"
                );
                emit_strict_bin_guards(out, prefix, idx, a, b, "{ovf}", "false");
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (bvadd {prefix}{a}_val {prefix}{b}_val))"
                );
            }
            AirOp::Shl(a, b) | AirOp::LShr(a, b) | AirOp::AShr(a, b) => {
                let a = a.0;
                let b = b.0;
                let smt_op = match op {
                    AirOp::Shl(_, _) => "bvshl",
                    AirOp::LShr(_, _) => "bvlshr",
                    AirOp::AShr(_, _) => "bvashr",
                    _ => unreachable!(),
                };
                // Width `w` may be `>= 2^w` only for tiny widths (`w <= 2`), so use `bvuge` at
                // extended width to avoid truncation of `w`.
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_ovf () Bool (bvuge ((_ zero_extend 8) {prefix}{b}_val) (_ bv{w} {})))",
                    u16::from(w) + 8
                );
                emit_strict_bin_guards(out, prefix, idx, a, b, "{ovf}", "false");
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) ({smt_op} {prefix}{a}_val {prefix}{b}_val))"
                );
            }
            AirOp::UDiv(a, b) | AirOp::URem(a, b) => {
                let a = a.0;
                let b = b.0;
                let smt_op = match op {
                    AirOp::UDiv(_, _) => "bvudiv",
                    AirOp::URem(_, _) => "bvurem",
                    _ => unreachable!(),
                };
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_trp () Bool (= {prefix}{b}_val (_ bv0 {w})))"
                );
                emit_strict_bin_guards(out, prefix, idx, a, b, "false", "{trp}");
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) ({smt_op} {prefix}{a}_val {prefix}{b}_val))"
                );
            }
            AirOp::SDiv(a, b) | AirOp::SRem(a, b) => {
                let a = a.0;
                let b = b.0;
                let smt_op = match op {
                    AirOp::SDiv(_, _) => "bvsdiv",
                    AirOp::SRem(_, _) => "bvsrem",
                    _ => unreachable!(),
                };
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_trp () Bool (or (= {prefix}{b}_val (_ bv0 {w})) (and (= {prefix}{a}_val (_ bv{sbit} {w})) (= {prefix}{b}_val (_ bv{all_ones} {w})))))"
                );
                emit_strict_bin_guards(out, prefix, idx, a, b, "false", "{trp}");
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) ({smt_op} {prefix}{a}_val {prefix}{b}_val))"
                );
            }
            AirOp::Eq(a, b) | AirOp::Ult(a, b) | AirOp::Slt(a, b) => {
                let a = a.0;
                let b = b.0;
                let smt_cmp = match op {
                    AirOp::Eq(_, _) => "=",
                    AirOp::Ult(_, _) => "bvult",
                    AirOp::Slt(_, _) => "bvslt",
                    _ => unreachable!(),
                };
                emit_strict_bin_guards(out, prefix, idx, a, b, "false", "false");
                let _ = writeln!(
                    out,
                    "(define-fun {prefix}{idx}_val () (_ BitVec {w}) (ite ({smt_cmp} {prefix}{a}_val {prefix}{b}_val) (_ bv1 {w}) (_ bv0 {w})))"
                );
            }
        }
    }
}

fn emit_strict_bin_guards(
    out: &mut AString<'_>,
    prefix: &str,
    idx: usize,
    a: u16,
    b: u16,
    extra_ub_tag: &str,
    extra_trap_tag: &str,
) {
    let extra_ub_is_ovf = extra_ub_tag == "{ovf}";
    let extra_trap_is_trp = extra_trap_tag == "{trp}";

    let _ = write!(
        out,
        "(define-fun {prefix}{idx}_ub () Bool (or {prefix}{a}_ub (and (not {prefix}{a}_trap) {prefix}{b}_ub)"
    );
    if extra_ub_is_ovf {
        let _ = write!(
            out,
            " (and (not {prefix}{a}_trap) (not {prefix}{b}_trap) {prefix}{idx}_ovf)"
        );
    }
    let _ = writeln!(out, "))");

    let _ = write!(
        out,
        "(define-fun {prefix}{idx}_trap () Bool (or (and (not {prefix}{a}_ub) {prefix}{a}_trap) (and (not {prefix}{a}_ub) (not {prefix}{a}_trap) (not {prefix}{b}_ub) {prefix}{b}_trap)"
    );
    if extra_trap_is_trp {
        let _ = write!(
            out,
            " (and (not {prefix}{a}_ub) (not {prefix}{a}_trap) (not {prefix}{b}_ub) (not {prefix}{b}_trap) {prefix}{idx}_trp)"
        );
    }
    let _ = writeln!(out, "))");
}

#[cfg(test)]
mod tests {
    use super::*;

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn valid_algebraic_optimizations_pass_air_tv() {
        let alloc = test_alloc();

        // 1. `x + 0 -> x` (64-bit)
        let mut b1 = AirFuncBuilder::new_in(64, 1, alloc);
        let x = b1.push(AirOp::Param(0));
        let zero = b1.push(AirOp::Const(0));
        let add0 = b1.push(AirOp::Add(x, zero));
        let before1 = b1.finish(add0);

        let mut a1 = AirFuncBuilder::new_in(64, 1, alloc);
        let x_after = a1.push(AirOp::Param(0));
        let after1 = a1.finish(x_after);

        let res1 = validate_air_refinement(&before1, &after1, 100_000);
        assert!(
            matches!(res1, AirTvResult::Verified { width: 64, vectors_checked, .. } if vectors_checked > 0),
            "x + 0 -> x must verify, got {res1:?}"
        );

        // 2. `x * 2 -> x << 1` (64-bit)
        let mut b2 = AirFuncBuilder::new_in(64, 1, alloc);
        let x2 = b2.push(AirOp::Param(0));
        let two = b2.push(AirOp::Const(2));
        let mul2 = b2.push(AirOp::Mul(x2, two));
        let before2 = b2.finish(mul2);

        let mut a2 = AirFuncBuilder::new_in(64, 1, alloc);
        let x2a = a2.push(AirOp::Param(0));
        let one = a2.push(AirOp::Const(1));
        let shl1 = a2.push(AirOp::Shl(x2a, one));
        let after2 = a2.finish(shl1);

        let res2 = validate_air_refinement(&before2, &after2, 100_000);
        assert!(
            matches!(res2, AirTvResult::Verified { width: 64, exhaustive_width: 6, .. }),
            "x * 2 -> x << 1 must verify with reduced-width exhaustive check, got {res2:?}"
        );

        // 3. UB refinement: `add_nuw(x, 1) -> add(x, 1)` is VALID (UB refines to Ok(0) on wrap).
        let mut b3 = AirFuncBuilder::new_in(8, 1, alloc);
        let x3 = b3.push(AirOp::Param(0));
        let c1 = b3.push(AirOp::Const(1));
        let nuw = b3.push(AirOp::AddNuw(x3, c1));
        let before3 = b3.finish(nuw);

        let mut a3 = AirFuncBuilder::new_in(8, 1, alloc);
        let x3a = a3.push(AirOp::Param(0));
        let c1a = a3.push(AirOp::Const(1));
        let plain = a3.push(AirOp::Add(x3a, c1a));
        let after3 = a3.finish(plain);

        let res3 = validate_air_refinement(&before3, &after3, 100_000);
        assert!(
            matches!(res3, AirTvResult::Verified { width: 8, .. }),
            "dropping nuw (UB -> Ok) must refine validly, got {res3:?}"
        );
    }

    #[test]
    fn unsound_signed_div2_to_ashr1_rejected_with_concrete_counterexample() {
        let alloc = test_alloc();

        // `x / 2` (signed) -> `x >> 1` (arithmetic right shift): UNSOUND for negative odd `x`!
        let mut b = AirFuncBuilder::new_in(32, 1, alloc);
        let x = b.push(AirOp::Param(0));
        let two = b.push(AirOp::Const(2));
        let sdiv = b.push(AirOp::SDiv(x, two));
        let before = b.finish(sdiv);

        let mut a = AirFuncBuilder::new_in(32, 1, alloc);
        let xa = a.push(AirOp::Param(0));
        let one = a.push(AirOp::Const(1));
        let ashr = a.push(AirOp::AShr(xa, one));
        let after = a.finish(ashr);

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

    #[test]
    fn unsound_trap_introduction_where_before_returned_ok_rejected() {
        let alloc = test_alloc();

        // `before`: returns `x` (`Ok(0)` when `x == 0`).
        let mut b = AirFuncBuilder::new_in(32, 1, alloc);
        let x = b.push(AirOp::Param(0));
        let before = b.finish(x);

        // `after`: traps when `x == 0`, otherwise returns `x`.
        let mut a = AirFuncBuilder::new_in(32, 1, alloc);
        let xa = a.push(AirOp::Param(0));
        let zero = a.push(AirOp::Const(0));
        let is_zero = a.push(AirOp::Eq(xa, zero));
        let trap = a.push(AirOp::Trap);
        let sel = a.push(AirOp::Select { cond: is_zero, then_v: trap, else_v: xa });
        let after = a.finish(sel);

        match validate_air_refinement(&before, &after, 100_000) {
            AirTvResult::Counterexample(ce) => {
                assert_eq!(ce.inputs[0], 0);
                assert_eq!(ce.before_outcome, AirOutcome::Ok(0));
                assert_eq!(ce.after_outcome, AirOutcome::Trap);
            }
            other => panic!("expected counterexample for trap introduction, got {other:?}"),
        }
    }

    #[test]
    fn deterministic_fuel_budget_and_smtlib2_rlimit_emitter() {
        let alloc = test_alloc();

        let mut b = AirFuncBuilder::new_in(32, 1, alloc);
        let x = b.push(AirOp::Param(0));
        let two = b.push(AirOp::Const(2));
        let mul = b.push(AirOp::Mul(x, two));
        let before = b.finish(mul);

        let mut a = AirFuncBuilder::new_in(32, 1, alloc);
        let xa = a.push(AirOp::Param(0));
        let one = a.push(AirOp::Const(1));
        let shl = a.push(AirOp::Shl(xa, one));
        let after = a.finish(shl);

        // Tiny fuel budget deterministically exhausts without any wall-clock timer.
        assert!(matches!(
            validate_air_refinement(&before, &after, 2),
            AirTvResult::BudgetExhausted { fuel_limit: 2, .. }
        ));

        // Deterministic SMT-LIB2 QF_BV query emission includes `:rlimit` and Alive2 negation.
        let smt1 = emit_smtlib2_qf_bv(&before, &after, 50_000, alloc).expect("emit smt 1");
        let smt2 = emit_smtlib2_qf_bv(&before, &after, 50_000, alloc).expect("emit smt 2");
        assert_eq!(smt1.as_str(), smt2.as_str());
        assert!(smt1.as_str().contains("(set-logic QF_BV)"));
        assert!(smt1.as_str().contains("(set-option :rlimit 50000)"));
        assert!(smt1.as_str().contains("bvmul"));
        assert!(smt1.as_str().contains("bvshl"));
        assert!(smt1.as_str().contains("(check-sat)"));
    }
}
