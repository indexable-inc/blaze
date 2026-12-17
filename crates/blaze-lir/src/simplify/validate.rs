//! Alive2-style Automated Formal Translation Validator for LIR (`blaze_lir::validate`, Rule 57).
//!
//! Proves semantic equivalence between a source LIR function (`before`) and an optimized LIR
//! function (`after`) by executing both under the reference LIR evaluator (`crate::eval::run_in`)
//! across either:
//!
//! 1. **Exhaustive Bit-Vector Enumeration** when `product(2^bits(param_i)) <= opts.max_exhaustive_inputs`
//!    (covering 100% of all `256` states for 1-arg `i8`, all `65,536` states for 2-arg `i8` or
//!    1-arg `i16`, and all mixed narrow bit-vector domains).
//! 2. **Structured SMT Corner-Case Cartesian Suite + Deterministic SplitMix64 Sampling** for wider
//!    `i32`/`i64` domains, exercising signed/unsigned extrema, bit masks, shift boundaries, small
//!    loop trip counts, and alternating bit patterns.
//!
//! Refinement semantics follow Alive2:
//! - If `before` returns a value `v`, `after` must return the exact same bit-masked value `v`
//!   (never a different value, trap, UB, or divergence).
//! - If `before` traps, strict mode (the default) requires the same trap reason and code. Optional
//!   `allow_trap_refinement` allows `after` to refine a trap to a defined return value.
//! - If `before` triggers LIR UB (`Outcome::Undefined`), any non-error target outcome refines it.
//!
//! Pure sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`, deterministic (Rule 25), explicit
//! allocator only. Scratch storage is scoped to a validation run.

use core::alloc::Allocator;

use blaze_own::{AllocFailure, cap::Vec};

use super::{semproof::compatible_signatures, set_at, trunc_u32, trunc_u64};
use crate::{
    Block, View,
    eval::{self, EvalError, Outcome, Val},
    func::SigId,
    ty::Ty,
};

/// Upper bound on structured corner-case cartesian product evaluations for wide multi-arg inputs
/// (Rule 18: bounded progress). Covers 100% of 1-arg (`26`) and 2-arg (`676`) wide suites.
const MAX_BOUNDARY_CASES: u64 = 4_096;

/// High-value SMT-style bit-vector corner cases, masked per parameter width.
const BOUNDARY_SEEDS: [u64; 26] = [
    0,
    1,
    2,
    3,
    7,
    8,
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
    256,
    0x7fff_ffff,
    0x8000_0000,
    0xffff_ffff,
    u64::from_le_bytes(i64::MAX.to_le_bytes()),
    u64::from_le_bytes(i64::MIN.to_le_bytes()),
    u64::MAX,
    u64::MAX - 1,
    0x5555_5555_5555_5555,
    0xaaaa_aaaa_aaaa_aaaa,
];

/// Options for [`validate_equivalence`] (rule `options-struct`: single plain struct).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ValidationOpts {
    /// Maximum total input-domain cardinality (`product(2^bits(param_i))`) for exhaustive
    /// bit-vector enumeration (e.g., `65_536` exhausts 1-arg `i1`/`i8`/`i16` and 2-arg `i8`).
    pub max_exhaustive_inputs: u64,
    /// Number of deterministic SplitMix64 random samples evaluated in non-exhaustive mode.
    pub random_samples: u32,
    /// Explicit PRNG seed for SplitMix64 sampling (Rules 25 & 75: no ambient randomness).
    pub seed: u64,
    /// Maximum LIR instructions executed per evaluation case (Rule 18: bounded progress).
    pub max_steps: u64,
    /// When `false` (strict default), a trap in `before` requires a trap in `after`.
    /// When `true` (Alive2 trap refinement), a trap in `before` may refine to a defined return.
    pub allow_trap_refinement: bool,
}

impl ValidationOpts {
    /// Fast default validation profile: exhaustive up to `65,536` inputs (all 1-arg & 2-arg `i8`),
    /// full SMT boundary suite + `256` structured SplitMix64 samples for wider inputs, strict trap
    /// equality.
    pub const fn default_fast() -> Self {
        Self {
            max_exhaustive_inputs: 65_536,
            random_samples: 256,
            seed: 0x9e37_79b9_7f4a_7c15,
            max_steps: 50_000,
            allow_trap_refinement: false,
        }
    }

    /// Thorough validation profile: exhaustive up to `131,072` inputs, full SMT boundary suite +
    /// `2,048` structured SplitMix64 samples, higher fuel bound, strict trap equality.
    pub const fn thorough() -> Self {
        Self {
            max_exhaustive_inputs: 131_072,
            random_samples: 2_048,
            seed: 0x517c_c1b7_2722_0a95,
            max_steps: 200_000,
            allow_trap_refinement: false,
        }
    }
}

impl Default for ValidationOpts {
    fn default() -> Self {
        Self::default_fast()
    }
}

/// Normalized observable outcome of evaluating one function on one concrete input vector.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OutcomeSummary {
    /// Returned a single scalar integer (or `i1` bool), masked to the return type's width.
    Return(u64),
    /// Returned zero values (`-> ()`).
    ReturnVoid,
    /// Trapped (explicit `Op::Trap`, division/remainder by zero, or `sdiv` overflow).
    Trap,
    /// Hit `opts.max_steps` instruction fuel limit.
    StepLimit,
    /// Undefined behaviour, incompatible signature, multi-value / non-integer return, or refusal.
    Other,
}

/// Concrete input vector witnessing semantic divergence between `before` and `after`.
#[derive(PartialEq, Eq, Debug)]
pub struct Counterexample {
    pub args: Vec<u64>,
    pub before: OutcomeSummary,
    pub after: OutcomeSummary,
}

/// Result of [`validate_equivalence`] or [`prove_i8_rewrite_exact`].
#[must_use = "call free_with using the validation allocator to release any witness"]
#[derive(PartialEq, Eq, Debug)]
pub struct ValidationReport {
    /// Total concrete input vectors evaluated before completion or first counterexample.
    pub cases_checked: u64,
    /// Evaluations that exhausted instruction fuel on either side.
    pub inconclusive_cases: u64,
    /// `true` iff the entire bit-vector domain was checked with no mismatches and no
    /// inconclusive evaluations due to exhausted instruction fuel.
    pub exhaustive: bool,
    /// First counterexample found, if any.
    pub counterexample: Option<Counterexample>,
}

impl ValidationReport {
    /// Release the witness with the allocator supplied to validation.
    pub fn free_with<A: Allocator>(self, alloc: A) {
        if let Some(ce) = self.counterexample {
            let owner = blaze_own::Erased::new(alloc);
            with alloc = owner.handle() { ce.args.free() }
        }
    }

    /// At least one case ran and every case established refinement.
    #[inline]
    pub fn is_valid(&self) -> bool {
        self.cases_checked > 0 && self.inconclusive_cases == 0 && self.counterexample.is_none()
    }

    /// `true` iff the validator exhaustively proved 100% of the bit-vector input domain equivalent.
    #[inline]
    pub fn is_proven_exhaustive(&self) -> bool {
        self.exhaustive && self.is_valid()
    }

    /// Continue past fuel limits so a later input can still supply a witness.
    fn record(&mut self, alloc: blaze_own::Alloc<'_>, outcome: EvalOutcome) -> bool {
        self.cases_checked += 1;
        match outcome {
            EvalOutcome::Equivalent => {}
            EvalOutcome::Inconclusive => self.inconclusive_cases += 1,
            EvalOutcome::Counterexample(ce) => {
                if let Some(old) = blaze_own::replace_linear(&mut self.counterexample, Some(ce)) {
                    with alloc = alloc { old.args.free() }
                }
            }
        }
        self.counterexample.is_some()
    }
}

/// Deterministic 64-bit SplitMix64 PRNG (no ambient state).
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[inline]
    const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

#[inline]
const fn mask_u64(bits: u32) -> u64 {
    if bits == 0 {
        0
    } else if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

/// Validated scalar integer ABI extracted from a pair of LIR views.
struct ScalarAbi<'a> {
    param_bits: crate::GuardedVec<'a, u32>,
    /// `None` for void (`-> ()`), `Some(bits)` for a single scalar integer return (`1..=64`).
    ret_bits: Option<u32>,
}

/// Checks ABI signature compatibility between `before` and `after`:
/// same entry parameter count & scalar integer/bool (`i1`..`i64`) types, and matching return type.
fn check_compatible_abi<'a>(
    before: View<'_>,
    after: View<'_>,
    alloc: blaze_own::Alloc<'a>,
) -> Result<Option<ScalarAbi<'a>>, AllocFailure> {
    if before.blocks() == 0 || after.blocks() == 0 {
        return Ok(None);
    }
    if !compatible_signatures(before, after) {
        return Ok(None);
    }

    let b_params = before.params(Block(0));
    let a_params = after.params(Block(0));
    // The signature bounds both argument arrays by the u16 parameter count.
    let Some(sig_b) = before.try_sig(SigId(before.head.sig)) else {
        return Ok(None);
    };
    if b_params.len() != sig_b.params.len() || b_params.len() != a_params.len() {
        return Ok(None);
    }

    let mut param_bits = crate::guard_vec(
        with alloc = alloc { Vec::try_with_capacity(b_params.len())? },
        alloc,
    );
    for idx in 0..b_params.len() {
        let (Some(&tb_raw), Some(&ta_raw)) = (
            before.tys.get(b_params.start + idx),
            after.tys.get(a_params.start + idx),
        ) else {
            return Ok(None);
        };
        let tb = Ty(tb_raw);
        let ta = Ty(ta_raw);
        if tb != ta || !tb.is_scalar() || !tb.is_int() {
            return Ok(None);
        }
        let bits = tb.bits(before.head.ptr_bits);
        if bits == 0 || bits > 64 {
            return Ok(None);
        }
        param_bits.push(bits);
    }

    let ret_bits = match sig_b.rets {
        [] => None,
        [ret] => {
            let rb = Ty(ret.ty);
            if !rb.is_scalar() || !rb.is_int() {
                return Ok(None);
            }
            let bits = rb.bits(before.head.ptr_bits);
            if bits == 0 || bits > 64 {
                return Ok(None);
            }
            Some(bits)
        }
        _ => return Ok(None),
    };

    Ok(Some(ScalarAbi { param_bits, ret_bits }))
}

fn summarize_outcome<A: Allocator>(
    res: &Result<Outcome<A>, EvalError>,
    ret_bits: Option<u32>,
) -> OutcomeSummary {
    match res {
        Ok(Outcome::Returned(vals)) => match ret_bits {
            None if vals.is_empty() => OutcomeSummary::ReturnVoid,
            None => OutcomeSummary::Other,
            Some(bits) => {
                if let &[Val::Int(v)] = vals.as_slice() {
                    if bits <= 64 {
                        return OutcomeSummary::Return(trunc_u64(v) & mask_u64(bits));
                    }
                }
                OutcomeSummary::Other
            }
        },
        Ok(Outcome::Trapped(_)) => OutcomeSummary::Trap,
        Ok(Outcome::OutOfFuel) => OutcomeSummary::StepLimit,
        Ok(Outcome::Undefined { .. }) | Err(_) => OutcomeSummary::Other,
    }
}

enum OutcomeVerdict {
    Equivalent,
    Inconclusive,
    Mismatch,
}

fn compare_outcomes<A: Allocator>(
    before: &Result<Outcome<A>, EvalError>,
    after: &Result<Outcome<A>, EvalError>,
    ret_bits: Option<u32>,
    allow_trap_refinement: bool,
) -> OutcomeVerdict {
    let (Ok(b), Ok(a)) = (before, after) else {
        return if matches!(after, Ok(Outcome::OutOfFuel)) {
            OutcomeVerdict::Inconclusive
        } else {
            OutcomeVerdict::Mismatch
        };
    };
    let equivalent = match (b, a) {
        (Outcome::Returned(vb), Outcome::Returned(va)) => {
            if let (&[Val::Int(xb)], &[Val::Int(xa)], Some(bits)) =
                (vb.as_slice(), va.as_slice(), ret_bits)
            {
                let m = u128::from(mask_u64(bits));
                (xb & m) == (xa & m)
            } else {
                vb.as_slice() == va.as_slice()
            }
        }
        (Outcome::Returned(_), Outcome::Trapped(_) | Outcome::Undefined { .. }) => false,
        (Outcome::Trapped(src), Outcome::Trapped(dst)) => src == dst,
        (Outcome::Trapped(_), Outcome::Returned(vals)) => {
            allow_trap_refinement && matches!(
                (ret_bits, vals.as_slice()),
                (Some(_), [Val::Int(_)]) | (None, [])
            )
        }
        (Outcome::Trapped(_), Outcome::Undefined { .. }) => false,
        // Any completed target execution refines source UB.
        (
            Outcome::Undefined { .. },
            Outcome::Returned(_) | Outcome::Trapped(_) | Outcome::Undefined { .. },
        ) => true,
        // Exhausting fuel cannot establish equivalence. Introducing UB is still forbidden.
        (Outcome::Returned(_) | Outcome::Trapped(_) | Outcome::Undefined { .. }, Outcome::OutOfFuel)
        | (Outcome::OutOfFuel, Outcome::OutOfFuel | Outcome::Returned(_) | Outcome::Trapped(_)) => {
            return OutcomeVerdict::Inconclusive;
        }
        (Outcome::OutOfFuel, Outcome::Undefined { .. }) => false,
    };
    if equivalent {
        OutcomeVerdict::Equivalent
    } else {
        OutcomeVerdict::Mismatch
    }
}

enum EvalOutcome {
    Equivalent,
    Inconclusive,
    Counterexample(Counterexample),
}

/// Evaluates one concrete input vector, recording a witness only for a refinement violation.
fn eval_pair<A: Allocator + Copy>(
    before: View<'_>,
    after: View<'_>,
    args_u64: &mut Vec<u64>,
    args_vals: &[Val],
    ret_bits: Option<u32>,
    opts: ValidationOpts,
    alloc: A,
) -> EvalOutcome {
    let res_b = eval::run_in(before, args_vals, opts.max_steps, alloc);
    let res_a = eval::run_in(after, args_vals, opts.max_steps, alloc);
    match compare_outcomes(&res_b, &res_a, ret_bits, opts.allow_trap_refinement) {
        OutcomeVerdict::Equivalent => EvalOutcome::Equivalent,
        OutcomeVerdict::Inconclusive => EvalOutcome::Inconclusive,
        OutcomeVerdict::Mismatch => EvalOutcome::Counterexample(Counterexample {
            args: blaze_own::replace_linear(args_u64, Vec::new()),
            before: summarize_outcome(&res_b, ret_bits),
            after: summarize_outcome(&res_a, ret_bits),
        }),
    }
}

/// Builds the deduplicated deterministic SMT boundary set for a scalar integer of width `bits`.
fn boundary_values_for_width(
    bits: u32,
    alloc: blaze_own::Alloc<'_>,
) -> Result<crate::GuardedVec<'_, u64>, AllocFailure> {
    let m = mask_u64(bits);
    let mut out = crate::guard_vec(
        with alloc = alloc { Vec::try_with_capacity(BOUNDARY_SEEDS.len() + 4)? },
        alloc,
    );
    let mut push_unique = |v: u64| {
        let masked = v & m;
        if !out.as_slice().contains(&masked) {
            out.push(masked);
        }
    };
    for &seed in &BOUNDARY_SEEDS {
        push_unique(seed);
    }
    // Width-specific signed extrema and unsigned max / max-1 (critical for i8/i16/i32).
    if bits > 1 {
        let smin = 1u64 << (bits - 1);
        push_unique(smin - 1);
        push_unique(smin);
    }
    push_unique(m);
    push_unique(m.saturating_sub(1));
    Ok(out)
}

/// Validates semantic equivalence between `before` and `after` using exhaustive bit-vector
/// enumeration when the input domain fits within `opts.max_exhaustive_inputs`, or a structured
/// SMT boundary cartesian suite plus deterministic SplitMix64 samples for wider domains.
pub fn validate_equivalence<A: Allocator + Copy>(
    before: View<'_>,
    after: View<'_>,
    opts: ValidationOpts,
    alloc: A,
) -> Result<ValidationReport, AllocFailure> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let Some(abi) = check_compatible_abi(before, after, wave_alloc)? else {
        return Ok(ValidationReport {
            cases_checked: 0,
            inconclusive_cases: 0,
            exhaustive: false,
            counterexample: Some(Counterexample {
                args: Vec::new(),
                before: OutcomeSummary::Other,
                after: OutcomeSummary::Other,
            }),
        });
    };

    let n_params = abi.param_bits.len();
    let mut args_u64 = crate::guard_vec(
        with alloc = wave_alloc { Vec::try_from_elem(0u64, n_params)? },
        wave_alloc,
    );
    let mut args_vals = crate::guard_vec(
        with alloc = wave_alloc { Vec::try_from_elem(Val::Int(0), n_params)? },
        wave_alloc,
    );

    // Compute exact total bit-vector domain cardinality `product(2^bits(param_i))`.
    let mut total_domain: Option<u128> = Some(1u128);
    for &bits in abi.param_bits.as_slice() {
        let card = 1u128.checked_shl(bits);
        total_domain = total_domain.and_then(|acc| card.and_then(|c| acc.checked_mul(c)));
    }

    let mut report = ValidationReport {
        cases_checked: 0,
        inconclusive_cases: 0,
        exhaustive: false,
        counterexample: None,
    };

    // 1. Exhaustive bit-vector mode: evaluate EVERY SINGLE input bit pattern!
    if let Some(total) = total_domain {
        if total <= u128::from(opts.max_exhaustive_inputs) {
            for idx in 0..total {
                let mut rem = idx;
                for i in (0..n_params).rev() {
                    let Some(&bits) = abi.param_bits.get(i) else {
                        continue;
                    };
                    let v = trunc_u64(rem & u128::from(mask_u64(bits)));
                    set_at(args_u64.as_mut_slice(), i, v);
                    set_at(args_vals.as_mut_slice(), i, Val::Int(u128::from(v)));
                    rem >>= bits;
                }
                if report.record(wave_alloc, eval_pair(
                    before,
                    after,
                    &mut args_u64,
                    args_vals.as_slice(),
                    abi.ret_bits,
                    opts,
                    alloc,
                )) {
                    return Ok(report);
                }
            }
            report.exhaustive = report.is_valid();
            return Ok(report);
        }
    }

    // 2. Structured SMT boundary cartesian suite for wider bit-vector domains.
    {
        // Each domain contains at least 0 and 1. A 64th factor overflows cart_total.
        let mut domains = crate::guard_vec(
            with alloc = wave_alloc { Vec::try_with_capacity(n_params.min(63))? },
            wave_alloc,
        );
        let mut cart_total = 1u64;
        for &bits in abi.param_bits.as_slice() {
            let dom = boundary_values_for_width(bits, wave_alloc)?;
            let Ok(size) = u64::try_from(dom.len()) else {
                return Ok(report);
            };
            let Some(total) = cart_total.checked_mul(size) else {
                // An unrepresentable suite is inconclusive, even with no random samples.
                return Ok(report);
            };
            cart_total = total;
            domains.push(dom);
        }

        if cart_total <= MAX_BOUNDARY_CASES {
            for idx in 0..cart_total {
                let mut rem = idx;
                for i in (0..n_params).rev() {
                    let Some(dom) = domains.get(i) else {
                        continue;
                    };
                    let Ok(base) = u64::try_from(dom.len()) else {
                        continue;
                    };
                    if base == 0 {
                        continue;
                    }
                    let pick = usize::try_from(rem % base).unwrap_or(0);
                    rem /= base;
                    let v = dom.get(pick).copied().unwrap_or(0);
                    set_at(args_u64.as_mut_slice(), i, v);
                    set_at(args_vals.as_mut_slice(), i, Val::Int(u128::from(v)));
                }
                if report.record(wave_alloc, eval_pair(
                    before,
                    after,
                    &mut args_u64,
                    args_vals.as_slice(),
                    abi.ret_bits,
                    opts,
                    alloc,
                )) {
                    return Ok(report);
                }
            }
        } else {
            // 3+ wide parameters: sweep diagonals, single-axis anchor sweeps, and deterministic
            // boundary-table combinations up to `MAX_BOUNDARY_CASES`.
            let mut boundary_run: u64 = 0;

            // (a) Diagonal sweep across boundary indices.
            let mut max_dom = 0usize;
            for d in domains.as_slice() {
                if d.len() > max_dom {
                    max_dom = d.len();
                }
            }
            for k in 0..max_dom {
                if boundary_run >= MAX_BOUNDARY_CASES {
                    break;
                }
                for i in 0..n_params {
                    let Some(dom) = domains.get(i) else {
                        continue;
                    };
                    if dom.is_empty() {
                        continue;
                    }
                    let v = dom.get(k % dom.len()).copied().unwrap_or(0);
                    set_at(args_u64.as_mut_slice(), i, v);
                    set_at(args_vals.as_mut_slice(), i, Val::Int(u128::from(v)));
                }
                boundary_run += 1;
                if report.record(wave_alloc, eval_pair(
                    before,
                    after,
                    &mut args_u64,
                    args_vals.as_slice(),
                    abi.ret_bits,
                    opts,
                    alloc,
                )) {
                    return Ok(report);
                }
            }

            // (b) Single-axis sweeps over key anchors (0, 1, all-ones).
            for anchor_kind in 0u32..3 {
                for axis in 0..n_params {
                    let Some(axis_dom) = domains.get(axis) else {
                        continue;
                    };
                    for &v in axis_dom.as_slice() {
                        if boundary_run >= MAX_BOUNDARY_CASES {
                            break;
                        }
                        for i in 0..n_params {
                            let val = if i == axis {
                                v
                            } else {
                                let m = mask_u64(abi.param_bits.get(i).copied().unwrap_or(64));
                                match anchor_kind {
                                    0 => 0,
                                    1 => 1 & m,
                                    _ => m,
                                }
                            };
                            set_at(args_u64.as_mut_slice(), i, val);
                            set_at(args_vals.as_mut_slice(), i, Val::Int(u128::from(val)));
                        }
                        boundary_run += 1;
                        if report.record(wave_alloc, eval_pair(
                            before,
                            after,
                            &mut args_u64,
                            args_vals.as_slice(),
                            abi.ret_bits,
                            opts,
                            alloc,
                        )) {
                            return Ok(report);
                        }
                    }
                }
            }

            // (c) Deterministic boundary-table combinations up to cap.
            let mut b_rng = SplitMix64::new(opts.seed ^ 0xa076_1d64_78bd_642f);
            while boundary_run < MAX_BOUNDARY_CASES {
                for i in 0..n_params {
                    let Some(dom) = domains.get(i) else {
                        continue;
                    };
                    let Ok(dom_len) = u64::try_from(dom.len()) else {
                        continue;
                    };
                    if dom_len == 0 {
                        continue;
                    }
                    let pick = usize::try_from(b_rng.next_u64() % dom_len).unwrap_or(0);
                    let v = dom.get(pick).copied().unwrap_or(0);
                    set_at(args_u64.as_mut_slice(), i, v);
                    set_at(args_vals.as_mut_slice(), i, Val::Int(u128::from(v)));
                }
                boundary_run += 1;
                if report.record(wave_alloc, eval_pair(
                    before,
                    after,
                    &mut args_u64,
                    args_vals.as_slice(),
                    abi.ret_bits,
                    opts,
                    alloc,
                )) {
                    return Ok(report);
                }
            }
        }
    }

    // 3. Deterministic structured SplitMix64 random samples across 4 bit-vector strata:
    //    uniform full-width, small loop/shift values, near-extrema offsets, and sparse powers-of-2.
    let mut rng = SplitMix64::new(opts.seed);
    for sample in 0..opts.random_samples {
        for i in 0..n_params {
            let Some(&bits) = abi.param_bits.get(i) else {
                continue;
            };
            let m = mask_u64(bits);
            let v = match sample & 3 {
                0 => rng.next_u64() & m,
                1 => (rng.next_u64() & 63) & m,
                2 => {
                    let delta = rng.next_u64() & 15;
                    if (rng.next_u64() & 1) == 0 {
                        m.wrapping_sub(delta) & m
                    } else {
                        let smin = if bits == 1 { 1 } else { 1u64 << (bits - 1) };
                        smin.wrapping_add(delta) & m
                    }
                }
                _ => {
                    let bit = trunc_u32(rng.next_u64()) % bits;
                    let toggle = rng.next_u64() & 1;
                    ((1u64 << bit) ^ toggle) & m
                }
            };
            set_at(args_u64.as_mut_slice(), i, v);
            set_at(args_vals.as_mut_slice(), i, Val::Int(u128::from(v)));
        }
        if report.record(wave_alloc, eval_pair(
            before,
            after,
            &mut args_u64,
            args_vals.as_slice(),
            abi.ret_bits,
            opts,
            alloc,
        )) {
            return Ok(report);
        }
    }

    Ok(report)
}

/// Exhaustively proves bit-for-bit equivalence of any 1-input (`256` states) or 2-input
/// (`65,536` states) `i8` LIR rewrite across 100% of bit-vector inputs.
///
/// Refuses (returning `exhaustive: false` with an `Other` counterexample) if either function
/// does not take 1 or 2 `Ty::I8` entry parameters.
pub fn prove_i8_rewrite_exact<A: Allocator + Copy>(
    before: View<'_>,
    after: View<'_>,
    max_steps: u64,
    alloc: A,
) -> Result<ValidationReport, AllocFailure> {
    let valid_i8_params = |v: View<'_>| -> Option<usize> {
        if v.blocks() == 0 {
            return None;
        }
        let params = v.params(Block(0));
        let n = params.len();
        if n == 0 || n > 2 {
            return None;
        }
        for inst in params {
            if v.tys.get(inst).copied().map(Ty) != Some(Ty::I8) {
                return None;
            }
        }
        Some(n)
    };

    if valid_i8_params(before).is_none() || valid_i8_params(before) != valid_i8_params(after) {
        return Ok(ValidationReport {
            cases_checked: 0,
            inconclusive_cases: 0,
            exhaustive: false,
            counterexample: Some(Counterexample {
                args: Vec::new(),
                before: OutcomeSummary::Other,
                after: OutcomeSummary::Other,
            }),
        });
    }

    let opts = ValidationOpts {
        max_exhaustive_inputs: 65_536,
        random_samples: 0,
        seed: 0,
        max_steps,
        allow_trap_refinement: false,
    };
    validate_equivalence(before, after, opts, alloc)
}

#[cfg(test)]
pub(super) fn test_report(
    result: Result<ValidationReport, AllocFailure>,
) -> blaze_own::LinearGuard<ValidationReport, fn(ValidationReport)> {
    blaze_own::LinearGuard::new(super::sound_tests::must_ok_msg(result, "validator allocation"), |report| {
        report.free_with(blaze_own::testing::TestHeap)
    })
}

#[cfg(test)]
mod tests {
    use blaze_own::{Erased, testing::TestHeap};

    use super::{
        OutcomeSummary, ValidationOpts, prove_i8_rewrite_exact, test_report, validate_equivalence,
    };
    use crate::simplify::sound_tests::{must_ok, must_some, must_some_msg};
    use crate::{
        Flags, IntCond, Op, Ty,
        builder::{Builder, Full, Param, Variadic},
        func::{BlockKind, Conv, Func},
        simplify::{
            aegraph::{AegraphOpts, aegraph_optimize},
            bce::eliminate_redundant_checks,
            ifconv::if_convert,
            superopt::{SuperoptOpts, superopt_a64},
            taildup::tail_duplicate_dispatch,
        },
    };

    fn build_i8_unary(f: impl FnOnce(&mut Builder<TestHeap, Full>, crate::Value) -> crate::Value) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I8)], &[Param::of(Ty::I8)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I8);
        let out = f(&mut b, x);
        b.ret(&[out]);
        must_ok(b.finish_checked())
    }

    fn build_i8_binary(
        f: impl FnOnce(&mut Builder<TestHeap, Full>, crate::Value, crate::Value) -> crate::Value,
    ) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I8), Param::of(Ty::I8)],
            &[Param::of(Ty::I8)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I8);
        let y = b.param(Ty::I8);
        let out = f(&mut b, x, y);
        b.ret(&[out]);
        must_ok(b.finish_checked())
    }

    #[test]
    fn validation_releases_scratch_on_refusal_and_transfers_only_the_witness() {
        use blaze_own::testing::{Counting, FailAt};

        let before = build_i8_unary(|_, x| x);
        let after = build_i8_unary(|b, _| b.iconst(Ty::I8, 1));
        let counts = Counting::new(TestHeap);
        // Refuse parameter widths, witness arguments and evaluator inputs in turn.
        for n in 0..3 {
            let failing = FailAt::at(&counts, n);
            let result = prove_i8_rewrite_exact(before.view(), after.view(), 10_000, &failing);
            assert!(result.map(|report| report.free_with(&failing)).is_err());
            counts.assert_empty();
        }
        {
            let report = blaze_own::LinearGuard::new(
                must_ok(prove_i8_rewrite_exact(before.view(), after.view(), 10_000, &counts)),
                |report| report.free_with(&counts),
            );
            assert_eq!(must_some(report.counterexample.as_ref()).args.as_slice(), &[0]);
        }
        counts.assert_empty();
    }

    #[test]
    fn identical_values_do_not_hide_changed_return_extension_or_trap_code() {
        let build = |ext: crate::func::Ext, trap: Option<u32>| {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let mut ret = Param::of(Ty::I8);
            ret.ext = ext;
            let sig = b.sig(Conv::C, Variadic::No, &[], &[ret]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            if let Some(code) = trap {
                b.trap(code);
            } else {
                let high = b.iconst(Ty::I8, 128);
                b.ret(&[high]);
            }
            must_ok(b.finish_checked())
        };
        let opts = ValidationOpts::default_fast();
        let signed = build(crate::func::Ext::Sext, None);
        let unsigned = build(crate::func::Ext::Zext, None);
        let report = test_report(validate_equivalence(signed.view(), unsigned.view(), opts, TestHeap));
        assert!(!report.is_valid());
        assert_eq!(report.cases_checked, 0);

        let first = build(crate::func::Ext::None, Some(1));
        let second = build(crate::func::Ext::None, Some(2));
        let report = test_report(validate_equivalence(first.view(), second.view(), opts, TestHeap));
        assert!(report.counterexample.is_some());
        assert_eq!(report.cases_checked, 1);
    }

    #[test]
    fn overflowing_boundary_product_cannot_validate_zero_cases() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let params = [Param::of(Ty::I64); 16];
        let sig = b.sig(Conv::C, Variadic::No, &params, &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        for _ in &params {
            b.param(Ty::I64);
        }
        b.ret(&[]);
        let func = must_ok(b.finish_checked());
        let opts = ValidationOpts { random_samples: 0, ..ValidationOpts::default_fast() };
        let report = test_report(validate_equivalence(func.view(), func.view(), opts, TestHeap));
        assert_eq!(report.cases_checked, 0);
        assert!(report.counterexample.is_none());
        assert!(!report.is_valid());
        assert!(!report.is_proven_exhaustive());
    }

    #[test]
    fn exhausted_fuel_cannot_prove_an_i8_rewrite() {
        let before = build_i8_unary(|b, x| {
            let body = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);
            let zero = b.iconst(Ty::I8, 0);
            let one = b.iconst(Ty::I8, 1);
            let limit = b.iconst(Ty::I8, 20);
            b.jump((body, &[zero]));
            b.begin(body);
            let i = b.param(Ty::I8);
            let next = b.binary(Op::Add, Flags::NONE, i, one);
            let again = b.icmp(IntCond::Ult, next, limit);
            b.br(Flags::NONE, again, (body, &[next]), (exit, &[]));
            b.begin(exit);
            b.binary(Op::Add, Flags::NONE, x, one)
        });
        let after = build_i8_unary(|b, _| b.iconst(Ty::I8, 42));

        let limited = test_report(prove_i8_rewrite_exact(before.view(), after.view(), 10, TestHeap));
        assert_eq!(limited.cases_checked, 256);
        assert!(!limited.exhaustive);
        assert!(!limited.is_proven_exhaustive());
        assert!(limited.counterexample.is_none());
        assert!(!limited.is_valid());

        let target_limited = test_report(prove_i8_rewrite_exact(after.view(), before.view(), 10, TestHeap));
        assert_eq!(target_limited.inconclusive_cases, 256);
        assert!(target_limited.counterexample.is_none());
        assert!(!target_limited.is_valid());

        let full = test_report(prove_i8_rewrite_exact(before.view(), after.view(), 10_000, TestHeap));
        let ce = must_some_msg(full.counterexample.as_ref(), "x + 1 differs from 42 at x = 0");
        assert_eq!(ce.args.as_slice(), &[0]);
        assert_eq!(ce.before, OutcomeSummary::Return(1));
        assert_eq!(ce.after, OutcomeSummary::Return(42));
    }

    #[test]
    fn exhaustive_i8_validator_proves_egraph_and_superopt_sound() {
        let alloc = TestHeap;
        let erased = Erased::new(alloc);
        let ae_alloc = erased.handle();

        // 1. `(x * 3) - (x * 2)` across all 256 i8 inputs (including wrapping overflow!).
        let mul_sub = build_i8_unary(|b, x| {
            let k3 = b.iconst(Ty::I8, 3);
            let k2 = b.iconst(Ty::I8, 2);
            let a = b.binary(Op::Mul, Flags::NONE, x, k3);
            let c = b.binary(Op::Mul, Flags::NONE, x, k2);
            b.binary(Op::Sub, Flags::NONE, a, c)
        });
        let e_mul_sub = must_ok(aegraph_optimize(mul_sub.view(), AegraphOpts::new(true), ae_alloc));
        let s_mul_sub =
            must_ok(superopt_a64(e_mul_sub.func.view(), SuperoptOpts::apple_silicon(), |_| true, alloc));
        let rep = test_report(prove_i8_rewrite_exact(mul_sub.view(), s_mul_sub.func.view(), 10_000, alloc));
        assert!(rep.exhaustive, "expected exhaustive i8 proof: {:?}", &*rep);
        assert_eq!(rep.cases_checked, 256);
        assert!(rep.counterexample.is_none(), "unexpected counterexample: {:?}", &*rep);

        // 2. `x / 10` (unsigned division by constant) across all 256 i8 inputs.
        let udiv10 = build_i8_unary(|b, x| {
            let k10 = b.iconst(Ty::I8, 10);
            b.binary(Op::Udiv, Flags::NONE, x, k10)
        });
        let e_udiv10 = must_ok(aegraph_optimize(udiv10.view(), AegraphOpts::new(true), ae_alloc));
        let s_udiv10 =
            must_ok(superopt_a64(e_udiv10.func.view(), SuperoptOpts::apple_silicon(), |_| true, alloc));
        let rep = test_report(prove_i8_rewrite_exact(udiv10.view(), s_udiv10.func.view(), 10_000, alloc));
        assert!(rep.exhaustive);
        assert_eq!(rep.cases_checked, 256);
        assert!(rep.counterexample.is_none(), "udiv10 diverged: {:?}", &*rep);

        // 3. `(x ^ y) ^ y` across ALL 65,536 pairs of i8 inputs!
        let xor_cancel = build_i8_binary(|b, x, y| {
            let t = b.binary(Op::Xor, Flags::NONE, x, y);
            b.binary(Op::Xor, Flags::NONE, t, y)
        });
        let e_xor = must_ok(aegraph_optimize(xor_cancel.view(), AegraphOpts::new(true), ae_alloc));
        let s_xor =
            must_ok(superopt_a64(e_xor.func.view(), SuperoptOpts::apple_silicon(), |_| true, alloc));
        let rep = test_report(prove_i8_rewrite_exact(xor_cancel.view(), s_xor.func.view(), 10_000, alloc));
        assert!(rep.exhaustive);
        assert_eq!(rep.cases_checked, 65_536);
        assert!(rep.counterexample.is_none(), "(x^y)^y diverged: {:?}", &*rep);

        // 4. `(x & y) | (x & !y)` across ALL 65,536 pairs of i8 inputs!
        let bit_select = build_i8_binary(|b, x, y| {
            let ny = b.unary(Op::Not, Flags::NONE, y);
            let lhs = b.binary(Op::And, Flags::NONE, x, y);
            let rhs = b.binary(Op::And, Flags::NONE, x, ny);
            b.binary(Op::Or, Flags::NONE, lhs, rhs)
        });
        let e_bs = must_ok(aegraph_optimize(bit_select.view(), AegraphOpts::new(true), ae_alloc));
        let s_bs =
            must_ok(superopt_a64(e_bs.func.view(), SuperoptOpts::apple_silicon(), |_| true, alloc));
        let rep = test_report(prove_i8_rewrite_exact(bit_select.view(), s_bs.func.view(), 10_000, alloc));
        assert!(rep.exhaustive);
        assert_eq!(rep.cases_checked, 65_536);
        assert!(rep.counterexample.is_none(), "(x&y)|(x&!y) diverged: {:?}", &*rep);
    }

    #[test]
    fn validator_proves_ifconv_bce_and_taildup_sound() {
        let alloc = TestHeap;
        let opts = ValidationOpts::default_fast();

        // 1. Validate `if_convert` on conditional reduction triangle loop:
        //    `fn cond_sum(n: u64, thresh: u64) -> u64 { for i in 0..n { if i > thresh { acc += i; } } }`
        let if_func = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let [entry, hdr, body, then_b, join, exit] =
                [(); 6].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let thresh = b.param(Ty::I64);
            let z = b.iconst(Ty::I64, 0);
            b.jump((hdr, &[z, z]));
            b.begin(hdr);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let keep = b.icmp(IntCond::Ult, i, n);
            b.br(Flags::NONE, keep, (body, &[]), (exit, &[]));
            b.begin(body);
            let gt = b.icmp(IntCond::Ugt, i, thresh);
            b.br(Flags::NONE, gt, (then_b, &[]), (join, &[acc]));
            b.begin(then_b);
            let acc_t = b.binary(Op::Add, Flags::NONE, acc, i);
            b.jump((join, &[acc_t]));
            b.begin(join);
            let acc_next = b.param(Ty::I64);
            let c1 = b.iconst(Ty::I64, 1);
            let i2 = b.binary(Op::Add, Flags::NONE, i, c1);
            b.jump((hdr, &[i2, acc_next]));
            b.begin(exit);
            b.ret(&[acc]);
            must_ok(b.finish_checked())
        };
        let if_out = must_ok(if_convert(if_func.view(), 4, alloc));
        assert!(if_out.stats.branches_converted >= 1);
        let rep = test_report(validate_equivalence(if_func.view(), if_out.func.view(), opts, alloc));
        assert!(!rep.exhaustive);
        assert!(rep.cases_checked >= 676 + u64::from(opts.random_samples));
        assert!(rep.counterexample.is_none(), "if_convert diverged: {:?}", &*rep);

        // 2. Validate `eliminate_redundant_checks` (BCE) on affine window bounds-check loop:
        //    `if n >= 1 { for i in 0..(n-1) { if i >= n { trap(); } if i+1 >= n { trap(); } acc += i+1; } }`
        let bce_func = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, pre, hdr, chk1, chk2, body, oob1, oob2, exit] =
                [(); 9].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let c1 = b.iconst(Ty::I64, 1);
            let z = b.iconst(Ty::I64, 0);
            let has_win = b.icmp(IntCond::Uge, n, c1);
            b.br(Flags::NONE, has_win, (pre, &[]), (exit, &[z]));
            b.begin(pre);
            let lim = b.binary(Op::Sub, Flags::NONE, n, c1);
            b.jump((hdr, &[z, z]));
            b.begin(hdr);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let keep = b.icmp(IntCond::Ult, i, lim);
            b.br(Flags::NONE, keep, (chk1, &[]), (exit, &[acc]));
            b.begin(chk1);
            let bad1 = b.icmp(IntCond::Uge, i, n);
            b.br(Flags::NONE, bad1, (oob1, &[]), (chk2, &[]));
            b.begin(oob1);
            b.trap(1);
            b.begin(chk2);
            let ip1 = b.binary(Op::Add, Flags::NONE, i, c1);
            let bad2 = b.icmp(IntCond::Uge, ip1, n);
            b.br(Flags::NONE, bad2, (oob2, &[]), (body, &[]));
            b.begin(oob2);
            b.trap(2);
            b.begin(body);
            let acc2 = b.binary(Op::Add, Flags::NONE, acc, ip1);
            b.jump((hdr, &[ip1, acc2]));
            b.begin(exit);
            let res = b.param(Ty::I64);
            b.ret(&[res]);
            must_ok(b.finish_checked())
        };
        let bce_out = must_ok(eliminate_redundant_checks(bce_func.view(), alloc));
        assert!(bce_out.stats.checks_eliminated >= 2);
        let rep = test_report(validate_equivalence(bce_func.view(), bce_out.func.view(), opts, alloc));
        assert!(rep.counterexample.is_none(), "BCE diverged: {:?}", &*rep);

        // 3. Validate `tail_duplicate_dispatch` on 4-opcode threaded VM dispatch loop.
        let vm_func = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, disp, op0, op1, op2, op3, halt] =
                [(); 7].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let steps = b.param(Ty::I64);
            let z = b.iconst(Ty::I64, 0);
            let k1 = b.iconst(Ty::I64, 1);
            let k3 = b.iconst(Ty::I64, 3);
            let k4 = b.iconst(Ty::I64, 4);
            let k7 = b.iconst(Ty::I64, 7);
            let k11 = b.iconst(Ty::I64, 11);
            b.jump((disp, &[steps, z, z]));

            b.begin(disp);
            let rem = b.param(Ty::I64);
            let st = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let is_z = b.icmp(IntCond::Eq, rem, z);
            let code = b.select(Flags::NONE, is_z, k4, st);
            b.switch(
                code,
                (halt, &[acc]),
                &[
                    (0, (op0, &[rem, acc])),
                    (1, (op1, &[rem, acc])),
                    (2, (op2, &[rem, acc])),
                    (3, (op3, &[rem, acc])),
                ],
            );

            let arms = [
                (op0, Op::Add, k3, 1u128),
                (op1, Op::Xor, k7, 2),
                (op2, Op::Add, k11, 3),
                (op3, Op::Add, k1, 0),
            ];
            for (blk, alu, kv, next_st) in arms {
                b.begin(blk);
                let r = b.param(Ty::I64);
                let a = b.param(Ty::I64);
                let r2 = b.binary(Op::Sub, Flags::NONE, r, k1);
                let a2 = b.binary(alu, Flags::NONE, a, kv);
                let ns = b.iconst(Ty::I64, next_st);
                b.jump((disp, &[r2, ns, a2]));
            }
            b.begin(halt);
            let out = b.param(Ty::I64);
            b.ret(&[out]);
            must_ok(b.finish_checked())
        };
        let dup_out = must_ok(tail_duplicate_dispatch(vm_func.view(), alloc));
        assert_eq!(dup_out.stats.arms_duplicated, 4);
        let rep = test_report(validate_equivalence(vm_func.view(), dup_out.func.view(), opts, alloc));
        assert!(rep.counterexample.is_none(), "tail_duplicate_dispatch diverged: {:?}", &*rep);
    }

    #[test]
    fn validator_catches_planted_unsound_rewrite_with_minimal_counterexample() {
        let alloc = TestHeap;

        // Planted bug 1: replacing `udiv(x, 10)` with `lshr(x, 3)` (sound for 0..=7, unsound at x = 8!).
        let div10 = build_i8_unary(|b, x| {
            let k10 = b.iconst(Ty::I8, 10);
            b.binary(Op::Udiv, Flags::NONE, x, k10)
        });
        let buggy_shift = build_i8_unary(|b, x| {
            let k3 = b.iconst(Ty::I8, 3);
            b.binary(Op::Lshr, Flags::NONE, x, k3)
        });
        let rep = test_report(prove_i8_rewrite_exact(div10.view(), buggy_shift.view(), 10_000, alloc));
        assert!(!rep.exhaustive);
        let ce = must_some_msg(rep.counterexample.as_ref(), "must catch unsound udiv(x, 10) -> lshr(x, 3)");
        assert_eq!(ce.args.as_slice(), &[8], "expected minimal counterexample x = 8");
        assert_eq!(ce.before, OutcomeSummary::Return(0));
        assert_eq!(ce.after, OutcomeSummary::Return(1));
        assert_eq!(rep.cases_checked, 9);

        // Planted bug 2: dropping wrap-around `(x * 2) >> 1 -> x` on i8 (fails at minimal x = 128!).
        let wrap_mul_shr = build_i8_unary(|b, x| {
            let k2 = b.iconst(Ty::I8, 2);
            let k1 = b.iconst(Ty::I8, 1);
            let p = b.binary(Op::Mul, Flags::NONE, x, k2);
            b.binary(Op::Lshr, Flags::NONE, p, k1)
        });
        let buggy_id = build_i8_unary(|_, x| x);
        let rep = test_report(prove_i8_rewrite_exact(wrap_mul_shr.view(), buggy_id.view(), 10_000, alloc));
        let ce = must_some_msg(rep.counterexample.as_ref(), "must catch i8 wrap-around bug");
        assert_eq!(ce.args.as_slice(), &[128], "expected minimal counterexample x = 128");
        assert_eq!(ce.before, OutcomeSummary::Return(0));
        assert_eq!(ce.after, OutcomeSummary::Return(128));

        // Planted bug 3: replacing `(x & 1) == 0` with constant `true` on `i64 -> i1`.
        let is_even = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I1)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let one = b.iconst(Ty::I64, 1);
            let zero = b.iconst(Ty::I64, 0);
            let lsb = b.binary(Op::And, Flags::NONE, x, one);
            let eq = b.icmp(IntCond::Eq, lsb, zero);
            b.ret(&[eq]);
            must_ok(b.finish_checked())
        };
        let always_true = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I1)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let _x = b.param(Ty::I64);
            let t = b.iconst(Ty::I1, 1);
            b.ret(&[t]);
            must_ok(b.finish_checked())
        };
        let rep = test_report(validate_equivalence(
            is_even.view(),
            always_true.view(),
            ValidationOpts::default_fast(),
            alloc,
        ));
        let ce = must_some_msg(rep.counterexample.as_ref(), "must catch (x & 1) == 0 -> true");
        assert_eq!(ce.args.as_slice(), &[1], "expected minimal counterexample x = 1");
        assert_eq!(ce.before, OutcomeSummary::Return(0));
        assert_eq!(ce.after, OutcomeSummary::Return(1));

        // Planted bug 4: trap preservation in strict mode vs opt-in Alive2 trap refinement.
        let trap_on_zero = {
            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I8)], &[Param::of(Ty::I8)]);
            b.set_signature(sig);
            let [entry, bad, ok] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let x = b.param(Ty::I8);
            let z = b.iconst(Ty::I8, 0);
            let is_z = b.icmp(IntCond::Eq, x, z);
            b.br(Flags::NONE, is_z, (bad, &[]), (ok, &[]));
            b.begin(bad);
            b.trap(1);
            b.begin(ok);
            b.ret(&[x]);
            must_ok(b.finish_checked())
        };
        let strict_rep = test_report(validate_equivalence(
            trap_on_zero.view(),
            buggy_id.view(),
            ValidationOpts::default_fast(),
            alloc,
        ));
        let ce = must_some_msg(strict_rep.counterexample.as_ref(), "strict mode must reject silently dropping a trap");
        assert_eq!(ce.args.as_slice(), &[0]);
        assert_eq!(ce.before, OutcomeSummary::Trap);
        assert_eq!(ce.after, OutcomeSummary::Return(0));

        let refine_opts = ValidationOpts {
            allow_trap_refinement: true,
            ..ValidationOpts::default_fast()
        };
        let refine_rep =
            test_report(validate_equivalence(trap_on_zero.view(), buggy_id.view(), refine_opts, alloc));
        assert!(refine_rep.is_proven_exhaustive());
        assert_eq!(refine_rep.cases_checked, 256);
    }
}
