//! Zero-Allocation Differential Oracle & Minimal Counterexample Finder (`src/oracle.rs`).
//!
//! Fast pre-filter run before invoking Lean 4:
//! 1. Sweeps exhaustive boundary vectors (`0, 1, 2, 7, 8, 63, 64, 0x7FFF..., 0x8000..., 0xFFFF...`,
//!    every power of two `2^k` and `2^k ± 1`, SWAR byte-boundary patterns).
//! 2. Sweeps precondition-specialized domains (all `0..bound` for `VarLt`, all 64 powers of two
//!    for `VarIsPow2` / `AlignUpNoOverflow`) so constrained specs never starve for valid inputs.
//! 3. Sweeps deterministic `blaze_rng::SplitMix64` random vectors (precondition-aware).
//! 4. On any Alive2 refinement violation (`spec_out = Some(s)` and `cand_out != Some(s)` or
//!    postcondition failure), deterministically shrinks the failing tuple to a minimal
//!    [`Counterexample`].

use blaze_rng::SplitMix64;

use crate::spec::{
    MAX_ARITY, Precondition, PrimitivePrecond, SpecDecl, SpecError, SpecExpr, eval_spec,
};

/// Default deterministic seed for [`OracleConfig`].
pub const DEFAULT_ORACLE_SEED: u64 = 0x5EC5_2040_B1A2_E001;

/// Default number of deterministic SplitMix64 random vectors tested per candidate.
pub const DEFAULT_ORACLE_RANDOM_VECTORS: u32 = 1024;

/// Core 64-bit boundary constants covering zero, small shifts, byte/word edges, signed extremes,
/// SWAR lane patterns, and `u64::MAX`.
const CORE_BOUNDARIES: [u64; 32] = [
    0,
    1,
    2,
    3,
    4,
    7,
    8,
    9,
    15,
    16,
    31,
    32,
    62,
    63,
    64,
    65,
    127,
    128,
    255,
    256,
    0x0101_0101_0101_0101,
    0x0102_0304_0506_0708,
    0x0102_0300_0506_0708,
    0x7F7F_7F7F_7F7F_7F7F,
    0x8080_8080_8080_8080,
    0x8181_8181_8181_8181,
    0x00FF_FFFF_FFFF_FFFF,
    0xFFFF_FFFF_FFFF_FF00,
    0x7FFF_FFFF_FFFF_FFFF,
    0x8000_0000_0000_0000,
    0xFFFF_FFFF_FFFF_FFFE,
    0xFFFF_FFFF_FFFF_FFFF,
];

/// Compact boundary subset used for Cartesian products on binary (`arity == 2`) specs.
const PAIR_BOUNDARIES: [u64; 18] = [
    0,
    1,
    2,
    3,
    4,
    7,
    8,
    15,
    16,
    31,
    32,
    63,
    64,
    0x0000_0000_FFFF_FFFF,
    0x7FFF_FFFF_FFFF_FFFF,
    0x8000_0000_0000_0000,
    0xFFFF_FFFF_FFFF_FFFE,
    0xFFFF_FFFF_FFFF_FFFF,
];

/// Configuration for [`run_differential_oracle`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OracleConfig {
    /// Deterministic SplitMix64 seed.
    pub seed: u64,
    /// Number of deterministic random vectors tested after boundary sweeps.
    pub random_vectors: u32,
    /// Maximum shrinking iterations performed when minimizing a failing input tuple.
    pub max_shrink_steps: u32,
}

impl Default for OracleConfig {
    fn default() -> Self {
        Self::standard()
    }
}

impl OracleConfig {
    /// Standard deterministic configuration (`1024` random vectors + exhaustive boundary sweeps).
    pub const fn standard() -> Self {
        Self {
            seed: DEFAULT_ORACLE_SEED,
            random_vectors: DEFAULT_ORACLE_RANDOM_VECTORS,
            max_shrink_steps: 64,
        }
    }
}

/// Exact minimal counterexample demonstrating that a candidate violates a [`SpecDecl`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Counterexample {
    /// Input parameter tuple (`inputs[0..arity]` are active).
    pub inputs: [u64; MAX_ARITY],
    /// Number of active input parameters.
    pub arity: u8,
    /// Reference `spec_body` output (`None` = UB).
    pub spec_out: Option<u64>,
    /// Candidate implementation output (`None` = UB).
    pub cand_out: Option<u64>,
}

impl Counterexample {
    /// Active input parameter slice of length `arity`.
    #[inline]
    pub fn active_inputs(&self) -> &[u64] {
        let len = usize::from(self.arity).min(MAX_ARITY);
        &self.inputs[..len]
    }
}

/// Outcome of running the differential oracle on one candidate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OracleVerdict {
    /// Candidate refined `spec_body` and satisfied `ensures` across every tested vector.
    Passed {
        vectors_tested: u64,
        boundary_tested: u64,
        random_tested: u64,
    },
    /// Candidate disagreed with `spec_body` or violated `ensures` on a concrete minimal input.
    Refuted {
        counterexample: Counterexample,
        vectors_tested: u64,
    },
}

/// Typed oracle validation failure.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OracleError {
    /// Either the spec declaration or the candidate expression failed structural validation.
    InvalidSpec(SpecError),
    /// Precondition was unsatisfiable across all boundary and random draws (0 valid vectors).
    NoValidInputsFound,
}

/// Evaluates whether `(spec, candidate)` disagrees on `env` under Alive2 refinement + `ensures`,
/// assuming the caller already verified `spec.requires.holds(env)`.
#[inline]
fn check_disagreement_verified_precond(
    spec: &SpecDecl,
    candidate: &SpecExpr,
    env: &[u64],
) -> Option<(Option<u64>, Option<u64>)> {
    let spec_out = eval_spec(&spec.spec_body, env);
    let cand_out = eval_spec(candidate, env);
    match spec_out {
        // Alive2 refinement: UB in spec may be refined to any candidate outcome.
        None => None,
        Some(expected) => match cand_out {
            Some(actual) if actual == expected && spec.ensures.holds(env, actual) => None,
            _ => Some((spec_out, cand_out)),
        },
    }
}

/// Evaluates whether `(spec, candidate)` disagrees on `env` under Alive2 refinement + `ensures`.
///
/// Returns `Some((spec_out, cand_out))` when `env` satisfies `spec.requires` AND the candidate
/// fails refinement or postcondition; returns `None` when `env` is excluded or passes.
#[inline]
fn check_disagreement(
    spec: &SpecDecl,
    candidate: &SpecExpr,
    env: &[u64],
) -> Option<(Option<u64>, Option<u64>)> {
    if !spec.requires.holds(env) {
        return None;
    }
    check_disagreement_verified_precond(spec, candidate, env)
}

/// Deterministically shrinks a failing input tuple toward smaller, simpler values while
/// preserving precondition satisfaction and spec/candidate disagreement.
fn shrink_counterexample(
    spec: &SpecDecl,
    candidate: &SpecExpr,
    mut inputs: [u64; MAX_ARITY],
    max_steps: u32,
) -> Counterexample {
    let arity = usize::from(spec.arity).min(MAX_ARITY);
    let mut step = 0u32;
    let mut improved = true;

    while improved && step < max_steps {
        improved = false;
        let mut lane = 0usize;
        while lane < arity && step < max_steps {
            let orig = inputs[lane];
            if orig == 0 {
                lane += 1;
                continue;
            }
            let trials = [
                0,
                1,
                2,
                orig >> 1,
                orig.wrapping_sub(1),
                orig & 0xFF,
                orig & 0xFFFF,
                orig & 0xFFFF_FFFF,
            ];
            let mut t = 0usize;
            while t < trials.len() && step < max_steps {
                let next = trials[t];
                if next < orig {
                    step += 1;
                    inputs[lane] = next;
                    if check_disagreement(spec, candidate, &inputs[..arity]).is_some() {
                        improved = true;
                        break;
                    }
                    inputs[lane] = orig;
                }
                t += 1;
            }
            lane += 1;
        }
    }

    let spec_out = eval_spec(&spec.spec_body, &inputs[..arity]);
    let cand_out = eval_spec(candidate, &inputs[..arity]);
    Counterexample {
        inputs,
        arity: spec.arity,
        spec_out,
        cand_out,
    }
}

/// Applies precondition-aware projection to a random input tuple so constrained specs test
/// dense valid inputs instead of rejecting nearly every uniform `u64` draw.
fn project_random_inputs(precond: &Precondition, rng: &mut SplitMix64, inputs: &mut [u64]) {
    match *precond {
        Precondition::True => {}
        Precondition::VarLt { var, bound } => {
            if let Some(slot) = inputs.get_mut(usize::from(var))
                && bound > 0
            {
                *slot = rng.below(bound);
            }
        }
        Precondition::VarNonZero { var } => {
            if let Some(slot) = inputs.get_mut(usize::from(var))
                && *slot == 0
            {
                *slot = 1;
            }
        }
        Precondition::VarIsPow2 { var } => {
            if let Some(slot) = inputs.get_mut(usize::from(var)) {
                let shift = u32::from_le_bytes([(rng.next_u64() & 63).to_le_bytes()[0], 0, 0, 0]);
                *slot = 1u64 << shift;
            }
        }
        Precondition::AlignUpNoOverflow { val_var, align_var } => {
            let shift = u32::from_le_bytes([(rng.next_u64() & 63).to_le_bytes()[0], 0, 0, 0]);
            let align = 1u64 << shift;
            let max_val = u64::MAX - align.wrapping_sub(1);
            if let Some(slot) = inputs.get_mut(usize::from(align_var)) {
                *slot = align;
            }
            if let Some(slot) = inputs.get_mut(usize::from(val_var))
                && *slot > max_val
            {
                *slot %= max_val.saturating_add(1).max(1);
            }
        }
        Precondition::And2 { first, second } => {
            project_primitive(first, rng, inputs);
            project_primitive(second, rng, inputs);
        }
    }
}

fn project_primitive(p: PrimitivePrecond, rng: &mut SplitMix64, inputs: &mut [u64]) {
    match p {
        PrimitivePrecond::VarLt { var, bound } => {
            if let Some(slot) = inputs.get_mut(usize::from(var))
                && bound > 0
            {
                *slot = rng.below(bound);
            }
        }
        PrimitivePrecond::VarNonZero { var } => {
            if let Some(slot) = inputs.get_mut(usize::from(var))
                && *slot == 0
            {
                *slot = 1;
            }
        }
        PrimitivePrecond::VarIsPow2 { var } => {
            if let Some(slot) = inputs.get_mut(usize::from(var)) {
                let shift = u32::from_le_bytes([(rng.next_u64() & 63).to_le_bytes()[0], 0, 0, 0]);
                *slot = 1u64 << shift;
            }
        }
        PrimitivePrecond::VarUle { lhs, rhs } => {
            let li = usize::from(lhs);
            let ri = usize::from(rhs);
            if li < inputs.len() && ri < inputs.len() && inputs[li] > inputs[ri] {
                inputs.swap(li, ri);
            }
        }
        PrimitivePrecond::SumNoOverflow { lhs, rhs } => {
            let li = usize::from(lhs);
            let ri = usize::from(rhs);
            if li < inputs.len() && ri < inputs.len() && inputs[li].checked_add(inputs[ri]).is_none()
            {
                inputs[li] >>= 1;
                inputs[ri] >>= 1;
            }
        }
    }
}

/// Runs the zero-allocation differential oracle comparing `candidate` against `spec`.
///
/// Immediately returns [`OracleVerdict::Refuted`] with a deterministically shrunk
/// [`Counterexample`] on the first input where `candidate` disagrees with `spec.spec_body`
/// or violates `spec.ensures`.
pub fn run_differential_oracle(
    spec: &SpecDecl,
    candidate: &SpecExpr,
    config: &OracleConfig,
) -> Result<OracleVerdict, OracleError> {
    spec.validate().map_err(OracleError::InvalidSpec)?;
    candidate.validate(spec.arity).map_err(OracleError::InvalidSpec)?;

    let arity = usize::from(spec.arity);
    let mut boundary_tested = 0u64;
    let mut random_tested = 0u64;

    macro_rules! probe {
        ($env_arr:expr, $counter:expr) => {{
            let env_slice = &$env_arr[..arity];
            if spec.requires.holds(env_slice) {
                $counter = $counter.saturating_add(1);
                if check_disagreement_verified_precond(spec, candidate, env_slice).is_some() {
                    let cex = shrink_counterexample(
                        spec,
                        candidate,
                        $env_arr,
                        config.max_shrink_steps,
                    );
                    return Ok(OracleVerdict::Refuted {
                        counterexample: cex,
                        vectors_tested: boundary_tested.saturating_add(random_tested),
                    });
                }
            }
        }};
    }

    // Phase 1: Exhaustive boundary sweeps tailored by arity.
    if arity == 0 {
        let env = [0u64; MAX_ARITY];
        probe!(env, boundary_tested);
    } else if arity == 1 {
        let mut i = 0usize;
        while i < CORE_BOUNDARIES.len() {
            let mut env = [0u64; MAX_ARITY];
            env[0] = CORE_BOUNDARIES[i];
            probe!(env, boundary_tested);
            i += 1;
        }
        // Exhaustive powers of two (2^k, 2^k - 1, 2^k + 1) across all 64 bit positions.
        let mut bit = 0u32;
        while bit < 64 {
            let p = 1u64 << bit;
            let variants = [p.wrapping_sub(1), p, p.wrapping_add(1)];
            let mut v = 0usize;
            while v < variants.len() {
                let mut env = [0u64; MAX_ARITY];
                env[0] = variants[v];
                probe!(env, boundary_tested);
                v += 1;
            }
            bit += 1;
        }
    } else if arity == 2 {
        // Full Cartesian product over compact boundary values.
        let mut i = 0usize;
        while i < PAIR_BOUNDARIES.len() {
            let mut j = 0usize;
            while j < PAIR_BOUNDARIES.len() {
                let mut env = [0u64; MAX_ARITY];
                env[0] = PAIR_BOUNDARIES[i];
                env[1] = PAIR_BOUNDARIES[j];
                probe!(env, boundary_tested);
                j += 1;
            }
            i += 1;
        }

        // Precondition-specialized boundary sweeps (shifts 0..64, all 64 powers of two).
        match spec.requires {
            Precondition::VarLt { var, bound } => {
                let limit = bound.min(64);
                let mut k = 0u64;
                while k < limit {
                    let mut i = 0usize;
                    while i < PAIR_BOUNDARIES.len() {
                        let mut env = [0u64; MAX_ARITY];
                        if var == 0 {
                            env[0] = k;
                            env[1] = PAIR_BOUNDARIES[i];
                        } else {
                            env[0] = PAIR_BOUNDARIES[i];
                            env[1] = k;
                        }
                        probe!(env, boundary_tested);
                        i += 1;
                    }
                    k += 1;
                }
            }
            Precondition::VarIsPow2 { var } => {
                let mut bit = 0u32;
                while bit < 64 {
                    let p = 1u64 << bit;
                    let mut i = 0usize;
                    while i < PAIR_BOUNDARIES.len() {
                        let mut env = [0u64; MAX_ARITY];
                        if var == 0 {
                            env[0] = p;
                            env[1] = PAIR_BOUNDARIES[i];
                        } else {
                            env[0] = PAIR_BOUNDARIES[i];
                            env[1] = p;
                        }
                        probe!(env, boundary_tested);
                        i += 1;
                    }
                    bit += 1;
                }
            }
            Precondition::AlignUpNoOverflow { val_var, align_var } => {
                let mut bit = 0u32;
                while bit < 64 {
                    let align = 1u64 << bit;
                    let max_val = u64::MAX - align.wrapping_sub(1);
                    let edge_vals = [
                        0,
                        1,
                        align.wrapping_sub(1),
                        align,
                        align.wrapping_add(1),
                        max_val.saturating_sub(1),
                        max_val,
                    ];
                    let mut e = 0usize;
                    while e < edge_vals.len() {
                        let mut env = [0u64; MAX_ARITY];
                        env[usize::from(val_var)] = edge_vals[e];
                        env[usize::from(align_var)] = align;
                        probe!(env, boundary_tested);
                        e += 1;
                    }
                    bit += 1;
                }
            }
            Precondition::True | Precondition::VarNonZero { .. } | Precondition::And2 { .. } => {}
        }
    } else {
        // Arity 3..=MAX_ARITY: diagonal + single-lane boundary perturbations.
        let mut i = 0usize;
        while i < PAIR_BOUNDARIES.len() {
            let mut env = [PAIR_BOUNDARIES[i]; MAX_ARITY];
            probe!(env, boundary_tested);
            let mut lane = 0usize;
            while lane < arity {
                let saved = env[lane];
                env[lane] = PAIR_BOUNDARIES[(i + lane + 1) % PAIR_BOUNDARIES.len()];
                probe!(env, boundary_tested);
                env[lane] = saved;
                lane += 1;
            }
            i += 1;
        }
    }

    // Phase 2: Deterministic SplitMix64 random vectors with precondition projection.
    let mut rng = SplitMix64::new(config.seed);
    let mut draw = 0u32;
    while draw < config.random_vectors {
        let mut env = [0u64; MAX_ARITY];
        let mut lane = 0usize;
        while lane < arity {
            env[lane] = rng.next_u64();
            lane += 1;
        }
        project_random_inputs(&spec.requires, &mut rng, &mut env[..arity]);
        probe!(env, random_tested);
        draw += 1;
    }

    let total = boundary_tested.saturating_add(random_tested);
    if total == 0 {
        return Err(OracleError::NoValidInputsFound);
    }

    Ok(OracleVerdict::Passed {
        vectors_tested: total,
        boundary_tested,
        random_tested,
    })
}
