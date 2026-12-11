//! Built-In Canonical Low-Level Blaze Spec Library (`src/builtin_specs.rs`).
//!
//! Six real low-level Blaze specs paired with fast SWAR / branchless / shift-mask /
//! strength-reduced candidates AND intentionally-buggy decoy candidates:
//!
//! 1. `is_pow2_u64`
//! 2. `align_up_pow2_u64`
//! 3. `branchless_min_u64`
//! 4. `has_zero_byte_swar`
//! 5. `div_by_pow2_u64`
//! 6. `mod_pow2_u64`

use blaze_bench::MicroArch;

use crate::pipeline::{Candidate, CandidateSet, CandidateStrategy, PipelineError};
use crate::spec::{CostObjective, IntCond, Postcondition, Precondition, SpecBuilder, SpecDecl};

/// Number of built-in canonical specs shipped in this crate.
pub const BUILTIN_SPEC_COUNT: usize = 6;

/// One built-in [`SpecDecl`] bundled with its competing [`CandidateSet`] (fast candidates + decoy)
/// and the canonical name of its expected promoted winner.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SpecBundle {
    pub spec: SpecDecl,
    pub candidates: CandidateSet,
    pub expected_winner: &'static str,
}

fn push_candidate(set: &mut CandidateSet, cand: &Candidate) -> Result<(), PipelineError> {
    set.push(cand)
}

fn finish_builder(
    b: &SpecBuilder,
    root: crate::spec::ExprId,
) -> Result<crate::spec::SpecExpr, PipelineError> {
    b.finish(root).map_err(PipelineError::Spec)
}

/// 1. `is_pow2_u64(x)`: returns `1` iff `x` is an exact power of two (`x != 0 && (x & (x - 1)) == 0`).
///
/// - Reference spec: explicit zero guard + nested `select`.
/// - Winner (`is_pow2_branchless_xor_ult`): 3-op branchless `(x - 1) <u (x ^ (x - 1))`.
/// - Runner-up (`is_pow2_branchless_and_cmp`): `(x != 0) & ((x & (x - 1)) == 0)`.
/// - Buggy decoy (`is_pow2_decoy_forgets_zero`): `(x & (x - 1)) == 0` (wrong at `x = 0`).
pub fn is_pow2_u64_bundle(chip: MicroArch) -> Result<SpecBundle, PipelineError> {
    // Reference spec: select(x == 0, 0, select((x & (x - 1)) == 0, 1, 0))
    let spec_body = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let zero = b.constant(0);
        let one = b.constant(1);
        let is_zero = b.cmp(IntCond::Eq, x, zero);
        let xm1 = b.sub(x, one);
        let cleared = b.and(x, xm1);
        let cleared_zero = b.cmp(IntCond::Eq, cleared, zero);
        let inner = b.select(cleared_zero, one, zero);
        let root = b.select(is_zero, zero, inner);
        finish_builder(&b, root)?
    };

    // Fast branchless candidate (3 ops: sub, xor, cmp<u): (x - 1) <u (x ^ (x - 1))
    let cand_xor_ult = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let one = b.constant(1);
        let xm1 = b.sub(x, one);
        let xored = b.xor(x, xm1);
        let root = b.cmp(IntCond::Ult, xm1, xored);
        finish_builder(&b, root)?
    };

    // Secondary sound branchless candidate (5 ops): (x != 0) & ((x & (x - 1)) == 0)
    let cand_and_cmp = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let zero = b.constant(0);
        let one = b.constant(1);
        let nz = b.cmp(IntCond::Ne, x, zero);
        let xm1 = b.sub(x, one);
        let cleared = b.and(x, xm1);
        let eq0 = b.cmp(IntCond::Eq, cleared, zero);
        let root = b.and(nz, eq0);
        finish_builder(&b, root)?
    };

    // Buggy decoy: forgets `x != 0` guard -> returns `1` for `x = 0`!
    let decoy = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let zero = b.constant(0);
        let one = b.constant(1);
        let xm1 = b.sub(x, one);
        let cleared = b.and(x, xm1);
        let root = b.cmp(IntCond::Eq, cleared, zero);
        finish_builder(&b, root)?
    };

    let spec = SpecDecl {
        name: "is_pow2_u64",
        arity: 1,
        requires: Precondition::True,
        ensures: Postcondition::BoolResult,
        spec_body,
        objective: CostObjective::MinCycles,
        chip,
    };

    let mut candidates = CandidateSet::new();
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "is_pow2_decoy_forgets_zero",
            strategy: CandidateStrategy::Decoy,
            expr: decoy,
        },
    )?;
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "is_pow2_branchless_and_cmp",
            strategy: CandidateStrategy::Branchless,
            expr: cand_and_cmp,
        },
    )?;
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "is_pow2_branchless_xor_ult",
            strategy: CandidateStrategy::Branchless,
            expr: cand_xor_ult,
        },
    )?;

    Ok(SpecBundle {
        spec,
        candidates,
        expected_winner: "is_pow2_branchless_xor_ult",
    })
}

/// 2. `align_up_pow2_u64(x, align)`: rounds `x` up to the next multiple of power-of-two `align`.
///
/// - Precondition: `is_pow2(align) && x <= u64::MAX - (align - 1)`.
/// - Reference spec: `select(x %u align == 0, x, x + (align - (x %u align)))` (uses `URem`).
/// - Winner (`align_up_pow2_bitmask`): `(x + (align - 1)) & !(align - 1)` (4 ALU ops, 0 div).
/// - Buggy decoy (`align_up_pow2_decoy_off_by_one`): `(x + align) & !(align - 1)` (over-aligns
///   already-aligned inputs such as `x = 0, align = 8`).
pub fn align_up_pow2_u64_bundle(chip: MicroArch) -> Result<SpecBundle, PipelineError> {
    // Reference spec: rem = x %u align; select(rem == 0, x, x + (align - rem))
    let spec_body = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let align = b.var(1);
        let zero = b.constant(0);
        let rem = b.urem(x, align);
        let is_aligned = b.cmp(IntCond::Eq, rem, zero);
        let pad = b.sub(align, rem);
        let bumped = b.add(x, pad);
        let root = b.select(is_aligned, x, bumped);
        finish_builder(&b, root)?
    };

    // Fast shift-mask/bitmask candidate: mask = align - 1; (x + mask) & !mask
    let cand_bitmask = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let align = b.var(1);
        let one = b.constant(1);
        let mask = b.sub(align, one);
        let sum = b.add(x, mask);
        let inv_mask = b.not(mask);
        let root = b.and(sum, inv_mask);
        finish_builder(&b, root)?
    };

    // Buggy decoy: `(x + align) & !(align - 1)` -> returns `8` for `(0, 8)` instead of `0`.
    let decoy = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let align = b.var(1);
        let one = b.constant(1);
        let mask = b.sub(align, one);
        let sum = b.add(x, align);
        let inv_mask = b.not(mask);
        let root = b.and(sum, inv_mask);
        finish_builder(&b, root)?
    };

    let spec = SpecDecl {
        name: "align_up_pow2_u64",
        arity: 2,
        requires: Precondition::AlignUpNoOverflow { val_var: 0, align_var: 1 },
        ensures: Postcondition::AlignedAndUge { val_var: 0, align_var: 1 },
        spec_body,
        objective: CostObjective::MinCycles,
        chip,
    };

    let mut candidates = CandidateSet::new();
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "align_up_pow2_decoy_off_by_one",
            strategy: CandidateStrategy::Decoy,
            expr: decoy,
        },
    )?;
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "align_up_pow2_bitmask",
            strategy: CandidateStrategy::ShiftMask,
            expr: cand_bitmask,
        },
    )?;

    Ok(SpecBundle {
        spec,
        candidates,
        expected_winner: "align_up_pow2_bitmask",
    })
}

/// 3. `branchless_min_u64(a, b)`: unsigned minimum of two 64-bit integers.
///
/// - Reference spec: 3-way trichotomy `select(a <u b, a, select(a >u b, b, a))`.
/// - Winner (`min_csel_branchless`): single `CMP + CSEL` (`select(a <u b, a, b)`).
/// - Runner-up (`min_xor_mask_branchless`): `b ^ ((a ^ b) & -(a <u b))` (sound, higher cost).
/// - Buggy decoy (`min_decoy_signed_cmp`): `select(a <s b, a, b)` (fails on bit-63 values).
pub fn branchless_min_u64_bundle(chip: MicroArch) -> Result<SpecBundle, PipelineError> {
    // Reference spec: select(a <u b, a, select(a >u b, b, a))
    let spec_body = {
        let mut b = SpecBuilder::new();
        let a = b.var(0);
        let bb = b.var(1);
        let lt = b.cmp(IntCond::Ult, a, bb);
        let gt = b.cmp(IntCond::Ugt, a, bb);
        let inner = b.select(gt, bb, a);
        let root = b.select(lt, a, inner);
        finish_builder(&b, root)?
    };

    // Fast hardware CSEL/CMOV winner: select(a <u b, a, b)
    let cand_csel = {
        let mut b = SpecBuilder::new();
        let a = b.var(0);
        let bb = b.var(1);
        let lt = b.cmp(IntCond::Ult, a, bb);
        let root = b.select(lt, a, bb);
        finish_builder(&b, root)?
    };

    // Sound XOR-mask branchless runner-up: b ^ ((a ^ b) & -(a <u b))
    let cand_xor_mask = {
        let mut b = SpecBuilder::new();
        let a = b.var(0);
        let bb = b.var(1);
        let lt = b.cmp(IntCond::Ult, a, bb);
        let mask = b.neg(lt);
        let diff = b.xor(a, bb);
        let masked = b.and(diff, mask);
        let root = b.xor(bb, masked);
        finish_builder(&b, root)?
    };

    // Buggy decoy: uses signed `Slt` instead of unsigned `Ult`!
    let decoy = {
        let mut b = SpecBuilder::new();
        let a = b.var(0);
        let bb = b.var(1);
        let slt = b.cmp(IntCond::Slt, a, bb);
        let root = b.select(slt, a, bb);
        finish_builder(&b, root)?
    };

    let spec = SpecDecl {
        name: "branchless_min_u64",
        arity: 2,
        requires: Precondition::True,
        ensures: Postcondition::MinOfTwo { lhs: 0, rhs: 1 },
        spec_body,
        objective: CostObjective::MinUops,
        chip,
    };

    let mut candidates = CandidateSet::new();
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "min_decoy_signed_cmp",
            strategy: CandidateStrategy::Decoy,
            expr: decoy,
        },
    )?;
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "min_xor_mask_branchless",
            strategy: CandidateStrategy::Branchless,
            expr: cand_xor_mask,
        },
    )?;
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "min_csel_branchless",
            strategy: CandidateStrategy::Branchless,
            expr: cand_csel,
        },
    )?;

    Ok(SpecBundle {
        spec,
        candidates,
        expected_winner: "min_csel_branchless",
    })
}

/// 4. `has_zero_byte_swar(x)`: returns `1` iff any of the 8 bytes in `x` equals `0x00`.
///
/// - Reference spec: scalar 8-byte extraction & OR-tree reduction (30 ops).
/// - Winner (`has_zero_byte_mycroft_swar`): Mycroft's 5-op SWAR formula
///   `((x - 0x0101_0101_0101_0101) & !x & 0x8080_8080_8080_8080) != 0`.
/// - Buggy decoy (`has_zero_byte_decoy_missing_not_x`): omits `& !x` (false positive for high
///   bytes `0x81..=0xFF`).
pub fn has_zero_byte_swar_bundle(chip: MicroArch) -> Result<SpecBundle, PipelineError> {
    // Reference spec: check each of the 8 bytes individually and OR-reduce via balanced tree.
    let spec_body = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let zero = b.constant(0);
        let byte_mask = b.constant(0xFF);

        let b0_val = b.and(x, byte_mask);
        let z0 = b.cmp(IntCond::Eq, b0_val, zero);

        let s8 = b.constant(8);
        let b1_sh = b.lshr(x, s8);
        let b1_val = b.and(b1_sh, byte_mask);
        let z1 = b.cmp(IntCond::Eq, b1_val, zero);

        let s16 = b.constant(16);
        let b2_sh = b.lshr(x, s16);
        let b2_val = b.and(b2_sh, byte_mask);
        let z2 = b.cmp(IntCond::Eq, b2_val, zero);

        let s24 = b.constant(24);
        let b3_sh = b.lshr(x, s24);
        let b3_val = b.and(b3_sh, byte_mask);
        let z3 = b.cmp(IntCond::Eq, b3_val, zero);

        let s32 = b.constant(32);
        let b4_sh = b.lshr(x, s32);
        let b4_val = b.and(b4_sh, byte_mask);
        let z4 = b.cmp(IntCond::Eq, b4_val, zero);

        let s40 = b.constant(40);
        let b5_sh = b.lshr(x, s40);
        let b5_val = b.and(b5_sh, byte_mask);
        let z5 = b.cmp(IntCond::Eq, b5_val, zero);

        let s48 = b.constant(48);
        let b6_sh = b.lshr(x, s48);
        let b6_val = b.and(b6_sh, byte_mask);
        let z6 = b.cmp(IntCond::Eq, b6_val, zero);

        let s56 = b.constant(56);
        let b7_sh = b.lshr(x, s56);
        let b7_val = b.and(b7_sh, byte_mask);
        let z7 = b.cmp(IntCond::Eq, b7_val, zero);

        let o01 = b.or(z0, z1);
        let o23 = b.or(z2, z3);
        let o45 = b.or(z4, z5);
        let o67 = b.or(z6, z7);
        let o03 = b.or(o01, o23);
        let o47 = b.or(o45, o67);
        let root = b.or(o03, o47);
        finish_builder(&b, root)?
    };

    // Fast SWAR winner: ((x - 0x0101...) & !x & 0x8080...) != 0
    let cand_swar = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let zero = b.constant(0);
        let ones = b.constant(0x0101_0101_0101_0101);
        let highs = b.constant(0x8080_8080_8080_8080);
        let sub = b.sub(x, ones);
        let not_x = b.not(x);
        let masked = b.and(sub, not_x);
        let hi_bits = b.and(masked, highs);
        let root = b.cmp(IntCond::Ne, hi_bits, zero);
        finish_builder(&b, root)?
    };

    // Buggy decoy: forgets `& !x` -> false positive for `0xFFFF_FFFF_FFFF_FFFF`!
    let decoy = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let zero = b.constant(0);
        let ones = b.constant(0x0101_0101_0101_0101);
        let highs = b.constant(0x8080_8080_8080_8080);
        let sub = b.sub(x, ones);
        let hi_bits = b.and(sub, highs);
        let root = b.cmp(IntCond::Ne, hi_bits, zero);
        finish_builder(&b, root)?
    };

    let spec = SpecDecl {
        name: "has_zero_byte_swar",
        arity: 1,
        requires: Precondition::True,
        ensures: Postcondition::BoolResult,
        spec_body,
        objective: CostObjective::MinBytes,
        chip,
    };

    let mut candidates = CandidateSet::new();
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "has_zero_byte_decoy_missing_not_x",
            strategy: CandidateStrategy::Decoy,
            expr: decoy,
        },
    )?;
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "has_zero_byte_mycroft_swar",
            strategy: CandidateStrategy::Swar,
            expr: cand_swar,
        },
    )?;

    Ok(SpecBundle {
        spec,
        candidates,
        expected_winner: "has_zero_byte_mycroft_swar",
    })
}

/// 5. `div_by_pow2_u64(x, k)`: unsigned division `x /u (1 << k)` for `k < 64`.
///
/// Matches `BlazeSemantics.RewriteVerify.rule_udiv_pow2_to_lshr`.
/// - Winner (`div_by_pow2_lshr`): `x >>u k` (1 cycle, 1 uop, 0 divider pressure).
/// - Buggy decoy (`div_by_pow2_decoy_ashr`): `x >>s k` (sign-extends MSB-set `x`).
pub fn div_by_pow2_u64_bundle(chip: MicroArch) -> Result<SpecBundle, PipelineError> {
    // Reference spec: x /u (1 << k)
    let spec_body = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let k = b.var(1);
        let one = b.constant(1);
        let pow2 = b.shl(one, k);
        let root = b.udiv(x, pow2);
        finish_builder(&b, root)?
    };

    // Strength-reduced winner: x >>u k
    let cand_lshr = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let k = b.var(1);
        let root = b.lshr(x, k);
        finish_builder(&b, root)?
    };

    // Buggy decoy: arithmetic right shift `x >>s k` fails when bit 63 is set!
    let decoy = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let k = b.var(1);
        let root = b.ashr(x, k);
        finish_builder(&b, root)?
    };

    let spec = SpecDecl {
        name: "div_by_pow2_u64",
        arity: 2,
        requires: Precondition::VarLt { var: 1, bound: 64 },
        ensures: Postcondition::ResultUleVar { var: 0 },
        spec_body,
        objective: CostObjective::MinCycles,
        chip,
    };

    let mut candidates = CandidateSet::new();
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "div_by_pow2_decoy_ashr",
            strategy: CandidateStrategy::Decoy,
            expr: decoy,
        },
    )?;
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "div_by_pow2_lshr",
            strategy: CandidateStrategy::StrengthReduced,
            expr: cand_lshr,
        },
    )?;

    Ok(SpecBundle {
        spec,
        candidates,
        expected_winner: "div_by_pow2_lshr",
    })
}

/// 6. `mod_pow2_u64(x, k)`: unsigned remainder `x %u (1 << k)` for `k < 64`.
///
/// Matches `BlazeSemantics.RewriteVerify.rule_urem_pow2_to_and`.
/// - Winner (`mod_pow2_and_mask`): `x & ((1 << k) - 1)` (3 cycles, 0 divider pressure).
/// - Buggy decoy (`mod_pow2_decoy_no_minus_one`): `x & (1 << k)` (forgets `- 1`).
pub fn mod_pow2_u64_bundle(chip: MicroArch) -> Result<SpecBundle, PipelineError> {
    // Reference spec: x %u (1 << k)
    let spec_body = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let k = b.var(1);
        let one = b.constant(1);
        let pow2 = b.shl(one, k);
        let root = b.urem(x, pow2);
        finish_builder(&b, root)?
    };

    // Shift-mask winner: x & ((1 << k) - 1)
    let cand_mask = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let k = b.var(1);
        let one = b.constant(1);
        let pow2 = b.shl(one, k);
        let mask = b.sub(pow2, one);
        let root = b.and(x, mask);
        finish_builder(&b, root)?
    };

    // Buggy decoy: `x & (1 << k)` forgets `- 1`!
    let decoy = {
        let mut b = SpecBuilder::new();
        let x = b.var(0);
        let k = b.var(1);
        let one = b.constant(1);
        let pow2 = b.shl(one, k);
        let root = b.and(x, pow2);
        finish_builder(&b, root)?
    };

    let spec = SpecDecl {
        name: "mod_pow2_u64",
        arity: 2,
        requires: Precondition::VarLt { var: 1, bound: 64 },
        ensures: Postcondition::ResultUltPow2 { shift_var: 1 },
        spec_body,
        objective: CostObjective::MaxComplexity,
        chip,
    };

    let mut candidates = CandidateSet::new();
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "mod_pow2_decoy_no_minus_one",
            strategy: CandidateStrategy::Decoy,
            expr: decoy,
        },
    )?;
    push_candidate(
        &mut candidates,
        &Candidate {
            name: "mod_pow2_and_mask",
            strategy: CandidateStrategy::ShiftMask,
            expr: cand_mask,
        },
    )?;

    Ok(SpecBundle {
        spec,
        candidates,
        expected_winner: "mod_pow2_and_mask",
    })
}

/// Builds all 6 canonical Blaze spec bundles targeting `chip`.
pub fn all_builtin_specs(chip: MicroArch) -> Result<[SpecBundle; BUILTIN_SPEC_COUNT], PipelineError> {
    Ok([
        is_pow2_u64_bundle(chip)?,
        align_up_pow2_u64_bundle(chip)?,
        branchless_min_u64_bundle(chip)?,
        has_zero_byte_swar_bundle(chip)?,
        div_by_pow2_u64_bundle(chip)?,
        mod_pow2_u64_bundle(chip)?,
    ])
}

/// Ensures every built-in spec and candidate satisfies structural validation (helper for self-checks).
pub fn validate_all_builtin_specs(chip: MicroArch) -> Result<(), PipelineError> {
    let bundles = all_builtin_specs(chip)?;
    let mut i = 0usize;
    while i < bundles.len() {
        bundles[i].spec.validate().map_err(PipelineError::Spec)?;
        let cands = bundles[i].candidates.as_slice();
        let mut j = 0usize;
        while j < cands.len() {
            cands[j]
                .expr
                .validate(bundles[i].spec.arity)
                .map_err(PipelineError::Spec)?;
            j += 1;
        }
        i += 1;
    }
    Ok(())
}
