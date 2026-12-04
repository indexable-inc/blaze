//! Formal machine-checked proofs of `blaze-flow`'s REAL projection-disjointness, move-overlap,
//! nested-index evaluation-order, and two-phase borrow soundness rules.
//!
//! Every theorem encodes the exact production rules from `crates/blaze-flow/src/loans.rs`
//! (`constant_disjoint` and `overlap`) and `crates/blaze-flow/src/moves.rs` (`maybe_uninit` and
//! `maybe_uninit_with`) against exact concrete memory-cell semantics:
//!
//! 1. **`prove_constant_disjoint_soundness`**: universally proves across all `u16` array lengths,
//!    concrete cells, offsets, minimum lengths, and subslice bounds that all 5 match arms of
//!    `loans::constant_disjoint` never claim two concrete-cell-overlapping projections are
//!    disjoint.
//! 2. **`prove_move_overlap_soundness`**: universally proves that `moves::maybe_uninit`'s
//!    `loans::overlap` check catches every concrete cell collision between any moved-out
//!    projection (`Whole`, `ConstantIndex`, `Subslice`) and any subsequent access (`Whole`,
//!    `Index(i)`, `ConstantIndex`, `Subslice`).
//! 3. **`prove_nested_index_eval_order_soundness`**: models the exact 4-step nested-index
//!    execution trace `&mut arr[idx1][{ side_effect_on_arr; idx2 }]` over a concrete 2D memory
//!    cell `(r, c)` (`r < R, c < C`) and proves that whenever `moves::maybe_uninit` accepts the
//!    borrow after step 3, the target cell `(idx1, idx2)` is mathematically guaranteed to be
//!    initialized (making Dave Plummer's nested-index UAF impossible) and unaliased when loans
//!    also accept.
//! 4. **`prove_two_phase_borrow_soundness`**: coinductively proves RFC 2025 / `blaze-flow`
//!    two-phase borrow lifecycle safety (`Reserved -> Activated -> Released`) across unbounded
//!    interleavings of reads, shared borrows, writes, moves, and conflicting `&mut` borrows.
//! 5. **3 Planted Soundness-Regression Controls (Rule 23)**:
//!    - `planted::moves_prefix_only_dave_plummer_uaf`: reverts `maybe_uninit` to legacy
//!      `is_prefix`-only checking and proves the CDCL+LRAT solver automatically discovers the
//!      concrete `ConstantIndex` vs `Index` UAF witness.
//!    - `planted::constant_disjoint_off_by_one`: plants a 1-character off-by-one bug in Arm 3 of
//!      `constant_disjoint` (`offset >= to` -> `offset >= to.saturating_sub(1)`) and proves the
//!      solver immediately refutes it with a colliding concrete `(len, cell, offset, to)`.
//!    - `planted::two_phase_write_while_reserved`: permits a mutating write through a `Reserved`
//!      two-phase borrow alongside an active shared borrow and proves `prove_coinductive_invariant`
//!      returns `CoindVerdict::StepViolated`.
//!
//! Every positive theorem emits an independently fresh-verified LRAT certificate sealed into a
//! canonical `BLAZE-PCC-V1` envelope and audited into a Rule-74 [`VerifiedArtifact`].
//!
//! Everything here is `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO, and explicitly allocated
//! via [`Alloc`].

use blaze_own::{AString, AVec, Alloc, format_in};

use crate::bv_lrat::{
    BvBinOp, BvBuilder, BvCmp, BvCounterexample, BvId, BvOpts, BvVerdict, PredId, prove_bv,
};
use crate::coind_cegis::{CoindVerdict, TransitionSystem, prove_coinductive_invariant};
use crate::pcc::{
    EffectManifest, VerifiedArtifact, seal_bitvec_lrat, serialize_envelope, verify_pcc_envelope,
};

// =================================================================================================
// Public Report Types
// =================================================================================================

/// Category of a machine-checked `blaze-flow` soundness theorem or planted regression control.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FlowSoundnessKind {
    ConstantDisjointSoundness,
    MoveOverlapSoundness,
    NestedIndexEvalOrderSoundness,
    TwoPhaseBorrowSoundness,
    PlantedSoundnessRegressionControl,
}

/// Outcome of verifying one `blaze-flow` soundness theorem or planted soundness-regression control.
#[derive(Debug)]
pub struct FlowSoundnessReport<'a> {
    pub name: AString<'a>,
    pub kind: FlowSoundnessKind,
    pub passed: bool,
    pub summary: AString<'a>,
    pub verified: Option<VerifiedArtifact<'a>>,
    pub pcc_wire: Option<AString<'a>>,
    pub counterexample: Option<AString<'a>>,
}

// =================================================================================================
// Shared Bitvector, Formatting & PCC Sealing Helpers
// =================================================================================================

const fn flow_proof_opts() -> BvOpts {
    BvOpts { max_conflicts: 200_000, max_vars: 250_000, verify_fresh: true }
}

#[inline]
fn and_all(b: &mut BvBuilder<'_>, preds: &[PredId]) -> PredId {
    if preds.is_empty() {
        return b.pred_const(true);
    }
    let mut acc = preds[0];
    let mut i = 1usize;
    while i < preds.len() {
        let next = preds[i];
        acc = b.pred_and(acc, next);
        i += 1;
    }
    acc
}

#[inline]
fn or_all(b: &mut BvBuilder<'_>, preds: &[PredId]) -> PredId {
    if preds.is_empty() {
        return b.pred_const(false);
    }
    let mut acc = preds[0];
    let mut i = 1usize;
    while i < preds.len() {
        let next = preds[i];
        acc = b.pred_or(acc, next);
        i += 1;
    }
    acc
}

#[inline]
fn pred_ite(b: &mut BvBuilder<'_>, cond: PredId, then_p: PredId, else_p: PredId) -> PredId {
    let not_cond = b.pred_not(cond);
    let t_branch = b.pred_and(cond, then_p);
    let e_branch = b.pred_and(not_cond, else_p);
    b.pred_or(t_branch, e_branch)
}

#[inline]
fn bv_max(b: &mut BvBuilder<'_>, x: BvId, y: BvId) -> BvId {
    let x_ge_y = b.cmp(BvCmp::Uge, x, y);
    b.bv_ite(x_ge_y, x, y)
}

#[inline]
fn bv_saturating_sub(b: &mut BvBuilder<'_>, x: BvId, y: BvId, zero: BvId) -> BvId {
    let x_ge_y = b.cmp(BvCmp::Uge, x, y);
    let diff = b.bv_bin(BvBinOp::Sub, x, y);
    b.bv_ite(x_ge_y, diff, zero)
}

fn format_counterexample<'a>(ce: &BvCounterexample<'_>, alloc: Alloc<'a>) -> AString<'a> {
    let mut out = AString::new_in(alloc);
    for (i, entry) in ce.bv_values.as_slice().iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let part = format_in!(alloc, "{}:u{}={}", entry.0.as_str(), entry.1, entry.2);
        out.push_str(part.as_str());
    }
    for entry in ce.bool_values.as_slice() {
        if !out.is_empty() {
            out.push_str(", ");
        }
        let part = format_in!(alloc, "{}:bool={}", entry.0.as_str(), entry.1);
        out.push_str(part.as_str());
    }
    if out.is_empty() {
        out.push_str("<empty counterexample>");
    }
    out
}

fn lookup_bv(ce: &BvCounterexample<'_>, name: &str) -> Option<u64> {
    for entry in ce.bv_values.as_slice() {
        if entry.0.as_str() == name {
            return Some(entry.2);
        }
    }
    None
}

fn lookup_bool(ce: &BvCounterexample<'_>, name: &str) -> Option<bool> {
    for entry in ce.bool_values.as_slice() {
        if entry.0.as_str() == name {
            return Some(entry.1);
        }
    }
    None
}

fn failed_report<'a>(
    name: &str,
    kind: FlowSoundnessKind,
    summary: AString<'a>,
    counterexample: Option<AString<'a>>,
    alloc: Alloc<'a>,
) -> FlowSoundnessReport<'a> {
    FlowSoundnessReport {
        name: AString::from_str_in(name, alloc),
        kind,
        passed: false,
        summary,
        verified: None,
        pcc_wire: None,
        counterexample,
    }
}

fn seal_and_audit_bv_proof<'a>(
    name: &str,
    kind: FlowSoundnessKind,
    spec_bytes: &[u8],
    impl_bytes: &[u8],
    bv: &BvBuilder<'a>,
    opts: BvOpts,
    detail: &str,
    alloc: Alloc<'a>,
) -> FlowSoundnessReport<'a> {
    let cert = match prove_bv(bv, opts, alloc) {
        BvVerdict::Proved(c) => c,
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            return failed_report(
                name,
                kind,
                format_in!(alloc, "{detail} refuted: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            );
        }
        BvVerdict::BudgetExceeded { conflicts } => {
            return failed_report(
                name,
                kind,
                format_in!(alloc, "{detail} exceeded SAT conflict budget ({conflicts} conflicts)"),
                None,
                alloc,
            );
        }
        BvVerdict::Refused { reason } => {
            return failed_report(name, kind, reason, None, alloc);
        }
    };

    if !cert.fresh_verified {
        return failed_report(
            name,
            kind,
            format_in!(alloc, "{detail}: LRAT certificate was not fresh-verified by TCB"),
            None,
            alloc,
        );
    }

    let manifest = EffectManifest::pure_total();
    let pcc_env = seal_bitvec_lrat(
        name,
        manifest,
        spec_bytes,
        impl_bytes,
        cert.cnf_text.as_str(),
        cert.lrat_text.as_str(),
        alloc,
    );
    let verified = match verify_pcc_envelope(&pcc_env, &manifest, alloc) {
        Ok(v) => v,
        Err(err) => {
            return failed_report(
                name,
                kind,
                format_in!(alloc, "{detail}: BLAZE-PCC-V1 audit failed: {}", err.as_str()),
                None,
                alloc,
            );
        }
    };
    let wire = serialize_envelope(&pcc_env, alloc);
    let summary = format_in!(
        alloc,
        "proved {detail} ({} vars, {} clauses, {} LRAT steps, {} conflicts, {} audited steps)",
        cert.num_vars,
        cert.num_orig_clauses,
        cert.num_proof_steps,
        cert.conflicts,
        verified.checked_steps()
    );

    FlowSoundnessReport {
        name: AString::from_str_in(name, alloc),
        kind,
        passed: true,
        summary,
        verified: Some(verified),
        pcc_wire: Some(wire),
        counterexample: None,
    }
}

// =================================================================================================
// Exact Symbolic Model of `blaze-flow/src/loans.rs::constant_disjoint` & `overlap`
// =================================================================================================

/// Symbolic constant array/slice projection matching `blaze_flow::flow::Proj`:
/// - `is_sub == false`: `Proj::ConstantIndex { offset: a, min_length: b, from_end }`
/// - `is_sub == true`:  `Proj::Subslice { from: a, to: b, from_end }`
#[derive(Clone, Copy)]
struct ConstProjSym {
    is_sub: PredId,
    from_end: PredId,
    a: BvId,
    b: BvId,
}

/// Symbolic 1-level array/slice place projection for `moves::maybe_uninit` & `loans::overlap`:
/// - `is_whole == true`: whole array local (depth 0)
/// - `is_whole == false && is_index == true`: runtime `Proj::Index(idx_var)` (depth 1)
/// - `is_whole == false && is_index == false`: constant `ConstantIndex` or `Subslice` (`cproj`)
#[derive(Clone, Copy)]
struct MoveProjSym {
    is_whole: PredId,
    is_index: PredId,
    idx_var: BvId,
    cproj: ConstProjSym,
}

fn add_const_proj_vars(
    b: &mut BvBuilder<'_>,
    is_sub_name: &str,
    from_end_name: &str,
    a_name: &str,
    b_name: &str,
) -> ConstProjSym {
    let is_sub = b.add_bool_var(is_sub_name);
    let from_end = b.add_bool_var(from_end_name);
    let a = b.add_bv_var(a_name, 16);
    let b_id = b.add_bv_var(b_name, 16);
    ConstProjSym { is_sub, from_end, a, b: b_id }
}

/// Exact well-formedness predicate for a constant projection on an array/slice of length `len`:
/// - `Ci(offset, min_len, from_end=false)`: `offset <u min_len && min_len <=u len`
/// - `Ci(offset, min_len, from_end=true)`:  `1 <=u offset && offset <=u min_len && min_len <=u len`
/// - `Sub(from, to, from_end=false)`:       `from <=u to && to <=u len`
/// - `Sub(from, to, from_end=true)`:        `to <=u len && from <=u (len - to)` (exact non-overflowing `from + to <= len`)
fn const_proj_well_formed(b: &mut BvBuilder<'_>, p: ConstProjSym, len: BvId, c1: BvId) -> PredId {
    let a_lt_b = b.cmp(BvCmp::Ult, p.a, p.b);
    let a_le_b = b.cmp(BvCmp::Ule, p.a, p.b);
    let b_le_len = b.cmp(BvCmp::Ule, p.b, len);
    let c1_le_a = b.cmp(BvCmp::Ule, c1, p.a);

    let wf_ci_start = b.pred_and(a_lt_b, b_le_len);
    let wf_ci_end = and_all(b, &[c1_le_a, a_le_b, b_le_len]);

    let wf_sub_start = b.pred_and(a_le_b, b_le_len);
    let len_sub_b = b.bv_bin(BvBinOp::Sub, len, p.b);
    let a_le_len_sub_b = b.cmp(BvCmp::Ule, p.a, len_sub_b);
    let wf_sub_end = b.pred_and(b_le_len, a_le_len_sub_b);

    let wf_ci = pred_ite(b, p.from_end, wf_ci_end, wf_ci_start);
    let wf_sub = pred_ite(b, p.from_end, wf_sub_end, wf_sub_start);
    pred_ite(b, p.is_sub, wf_sub, wf_ci)
}

/// Exact concrete memory-cell membership `in_proj(p, len, cell)` for `cell <u len`:
/// - `Ci(offset, min_len, from_end=false)`: `cell == offset`
/// - `Ci(offset, min_len, from_end=true)`:  `cell == len - offset`
/// - `Sub(from, to, from_end=false)`:       `from <=u cell && cell <u to`
/// - `Sub(from, to, from_end=true)`:        `from <=u cell && cell <u (len - to)`
fn const_proj_contains_cell(
    b: &mut BvBuilder<'_>,
    p: ConstProjSym,
    len: BvId,
    cell: BvId,
) -> PredId {
    let in_ci_start = b.cmp(BvCmp::Eq, cell, p.a);
    let len_sub_a = b.bv_bin(BvBinOp::Sub, len, p.a);
    let in_ci_end = b.cmp(BvCmp::Eq, cell, len_sub_a);

    let a_le_cell = b.cmp(BvCmp::Ule, p.a, cell);
    let cell_lt_b = b.cmp(BvCmp::Ult, cell, p.b);
    let in_sub_start = b.pred_and(a_le_cell, cell_lt_b);

    let len_sub_b = b.bv_bin(BvBinOp::Sub, len, p.b);
    let cell_lt_len_sub_b = b.cmp(BvCmp::Ult, cell, len_sub_b);
    let in_sub_end = b.pred_and(a_le_cell, cell_lt_len_sub_b);

    let in_ci = pred_ite(b, p.from_end, in_ci_end, in_ci_start);
    let in_sub = pred_ite(b, p.from_end, in_sub_end, in_sub_start);
    pred_ite(b, p.is_sub, in_sub, in_ci)
}

/// Exact bit-level encoding of ALL 5 match arms of `crates/blaze-flow/src/loans.rs::constant_disjoint`
/// (lines 87–98):
///
/// 1. `(Ci(a, fa), Ci(b, fb)) if fa == fb => a != b`
/// 2. `(Ci(begin, m1, false), Ci(end, m2, true)) | sym => begin < m1.max(m2).saturating_sub(end)`
/// 3. `(Ci(offset, false), Sub(from, to, false)) | sym => offset < from || offset >= to`
///    (when `plant_arm3_off_by_one` is `true`, plants `offset >= to.saturating_sub(1)`)
/// 4. `(Ci(offset, false), Sub(from, true)) | sym => offset < from`
/// 5. `(Ci(offset, true), Sub(to, true)) | sym => offset <= to`
/// 6. `_ => false`
fn encode_constant_disjoint(
    b: &mut BvBuilder<'_>,
    p1: ConstProjSym,
    p2: ConstProjSym,
    c0: BvId,
    c1: BvId,
    plant_arm3_off_by_one: bool,
) -> PredId {
    let not_sub1 = b.pred_not(p1.is_sub);
    let not_end1 = b.pred_not(p1.from_end);
    let not_sub2 = b.pred_not(p2.is_sub);
    let not_end2 = b.pred_not(p2.from_end);

    let p1_ci_start = b.pred_and(not_sub1, not_end1);
    let p1_ci_end = b.pred_and(not_sub1, p1.from_end);
    let p1_sub_start = b.pred_and(p1.is_sub, not_end1);
    let p1_sub_end = b.pred_and(p1.is_sub, p1.from_end);

    let p2_ci_start = b.pred_and(not_sub2, not_end2);
    let p2_ci_end = b.pred_and(not_sub2, p2.from_end);
    let p2_sub_start = b.pred_and(p2.is_sub, not_end2);
    let p2_sub_end = b.pred_and(p2.is_sub, p2.from_end);

    // Arm 1: `(Ci { offset: a, from_end: fa, .. }, Ci { offset: b, from_end: fb, .. }) if fa == fb => a != b`
    let both_ci = b.pred_and(not_sub1, not_sub2);
    let same_end = b.pred_iff(p1.from_end, p2.from_end);
    let a1_ne_a2 = b.cmp(BvCmp::Ne, p1.a, p2.a);
    let arm1 = and_all(b, &[both_ci, same_end, a1_ne_a2]);

    // Arm 2: `(Ci { offset: begin, min_length: m1, from_end: false }, Ci { offset: end, min_length: m2, from_end: true }) | sym
    //         => begin < m1.max(m2).saturating_sub(end)`
    let max_m = bv_max(b, p1.b, p2.b);
    let bound_fwd = bv_saturating_sub(b, max_m, p2.a, c0);
    let cond2_fwd = b.cmp(BvCmp::Ult, p1.a, bound_fwd);
    let arm2_fwd = and_all(b, &[p1_ci_start, p2_ci_end, cond2_fwd]);

    let bound_rev = bv_saturating_sub(b, max_m, p1.a, c0);
    let cond2_rev = b.cmp(BvCmp::Ult, p2.a, bound_rev);
    let arm2_rev = and_all(b, &[p1_ci_end, p2_ci_start, cond2_rev]);
    let arm2 = b.pred_or(arm2_fwd, arm2_rev);

    // Arm 3: `(Ci { offset, from_end: false, .. }, Sub { from, to, from_end: false }) | sym
    //         => offset < from || offset >= to` (or planted off-by-one `offset >= to.saturating_sub(1)`)
    let arm3_fwd_lt = b.cmp(BvCmp::Ult, p1.a, p2.a);
    let p2_to_bound = if plant_arm3_off_by_one {
        bv_saturating_sub(b, p2.b, c1, c0)
    } else {
        p2.b
    };
    let arm3_fwd_ge = b.cmp(BvCmp::Uge, p1.a, p2_to_bound);
    let cond3_fwd = b.pred_or(arm3_fwd_lt, arm3_fwd_ge);
    let arm3_fwd = and_all(b, &[p1_ci_start, p2_sub_start, cond3_fwd]);

    let arm3_rev_lt = b.cmp(BvCmp::Ult, p2.a, p1.a);
    let p1_to_bound = if plant_arm3_off_by_one {
        bv_saturating_sub(b, p1.b, c1, c0)
    } else {
        p1.b
    };
    let arm3_rev_ge = b.cmp(BvCmp::Uge, p2.a, p1_to_bound);
    let cond3_rev = b.pred_or(arm3_rev_lt, arm3_rev_ge);
    let arm3_rev = and_all(b, &[p1_sub_start, p2_ci_start, cond3_rev]);
    let arm3 = b.pred_or(arm3_fwd, arm3_rev);

    // Arm 4: `(Ci { offset, from_end: false, .. }, Sub { from, from_end: true, .. }) | sym => offset < from`
    let cond4_fwd = b.cmp(BvCmp::Ult, p1.a, p2.a);
    let arm4_fwd = and_all(b, &[p1_ci_start, p2_sub_end, cond4_fwd]);
    let cond4_rev = b.cmp(BvCmp::Ult, p2.a, p1.a);
    let arm4_rev = and_all(b, &[p1_sub_end, p2_ci_start, cond4_rev]);
    let arm4 = b.pred_or(arm4_fwd, arm4_rev);

    // Arm 5: `(Ci { offset, from_end: true, .. }, Sub { to, from_end: true, .. }) | sym => offset <= to`
    let cond5_fwd = b.cmp(BvCmp::Ule, p1.a, p2.b);
    let arm5_fwd = and_all(b, &[p1_ci_end, p2_sub_end, cond5_fwd]);
    let cond5_rev = b.cmp(BvCmp::Ule, p2.a, p1.b);
    let arm5_rev = and_all(b, &[p1_sub_end, p2_ci_end, cond5_rev]);
    let arm5 = b.pred_or(arm5_fwd, arm5_rev);

    or_all(b, &[arm1, arm2, arm3, arm4, arm5])
}

fn move_proj_well_formed(b: &mut BvBuilder<'_>, p: MoveProjSym, len: BvId, c1: BvId) -> PredId {
    let wf_const = const_proj_well_formed(b, p.cproj, len, c1);
    let wf_index = b.cmp(BvCmp::Ult, p.idx_var, len);
    let wf_non_whole = pred_ite(b, p.is_index, wf_index, wf_const);
    let t = b.pred_const(true);
    pred_ite(b, p.is_whole, t, wf_non_whole)
}

fn move_proj_contains_cell(
    b: &mut BvBuilder<'_>,
    p: MoveProjSym,
    len: BvId,
    cell: BvId,
) -> PredId {
    let in_const = const_proj_contains_cell(b, p.cproj, len, cell);
    let in_index = b.cmp(BvCmp::Eq, cell, p.idx_var);
    let in_non_whole = pred_ite(b, p.is_index, in_index, in_const);
    let t = b.pred_const(true);
    pred_ite(b, p.is_whole, t, in_non_whole)
}

/// Exact encoding of `loans::overlap(flow, p_moved, false, p_acc, false)` as used by
/// `moves::maybe_uninit` (`crates/blaze-flow/src/moves.rs` line 535):
/// - If either projection is `Whole` (depth 0), they overlap.
/// - If either depth-1 projection is runtime `Proj::Index`, `constant_disjoint` returns `false`,
///   so `overlap` returns `true`.
/// - If both are constant projections (`ConstantIndex` / `Subslice`), `overlap` returns
///   `!constant_disjoint(p_moved, p_acc)`.
fn encode_overlap_for_moves(
    b: &mut BvBuilder<'_>,
    p_moved: MoveProjSym,
    p_acc: MoveProjSym,
    c0: BvId,
    c1: BvId,
) -> PredId {
    let either_whole = b.pred_or(p_moved.is_whole, p_acc.is_whole);
    let moved_not_whole = b.pred_not(p_moved.is_whole);
    let acc_not_whole = b.pred_not(p_acc.is_whole);
    let moved_is_idx = b.pred_and(moved_not_whole, p_moved.is_index);
    let acc_is_idx = b.pred_and(acc_not_whole, p_acc.is_index);
    let either_idx = b.pred_or(moved_is_idx, acc_is_idx);

    let disj = encode_constant_disjoint(b, p_moved.cproj, p_acc.cproj, c0, c1, false);
    let not_disj = b.pred_not(disj);

    or_all(b, &[either_whole, either_idx, not_disj])
}

/// Legacy pre-fix `moves.rs` prefix-only check (`is_prefix(p_moved, p_acc) || is_prefix(p_acc, p_moved)`):
/// Two 1-level projections on the same array local are prefixes of each other ONLY if one is
/// `Whole` or they are the exact same `Place` node (same projection kind and constant parameters).
/// Crucially returns `false` for `ConstantIndex` vs `Index`, enabling Dave Plummer's UAF!
fn encode_legacy_prefix_only_for_moves(
    b: &mut BvBuilder<'_>,
    p_moved: MoveProjSym,
    p_acc: MoveProjSym,
) -> PredId {
    let either_whole = b.pred_or(p_moved.is_whole, p_acc.is_whole);
    let both_index = b.pred_and(p_moved.is_index, p_acc.is_index);

    let not_idx_m = b.pred_not(p_moved.is_index);
    let not_idx_a = b.pred_not(p_acc.is_index);
    let both_const = b.pred_and(not_idx_m, not_idx_a);
    let same_sub = b.pred_iff(p_moved.cproj.is_sub, p_acc.cproj.is_sub);
    let same_end = b.pred_iff(p_moved.cproj.from_end, p_acc.cproj.from_end);
    let same_a = b.cmp(BvCmp::Eq, p_moved.cproj.a, p_acc.cproj.a);
    let same_b = b.cmp(BvCmp::Eq, p_moved.cproj.b, p_acc.cproj.b);
    let exact_same_const = and_all(b, &[both_const, same_sub, same_end, same_a, same_b]);

    or_all(b, &[either_whole, both_index, exact_same_const])
}

// =================================================================================================
// Theorem 1: Soundness of `crates/blaze-flow/src/loans.rs::constant_disjoint` (ALL 5 Arms)
// =================================================================================================

fn build_constant_disjoint_problem<'a>(
    plant_arm3_off_by_one: bool,
    alloc: Alloc<'a>,
) -> BvBuilder<'a> {
    let mut b = BvBuilder::new_in(alloc);

    let len = b.add_bv_var("len", 16);
    let cell = b.add_bv_var("cell", 16);
    let c0 = b.bv_const(0, 16);
    let c1 = b.bv_const(1, 16);

    let p1 = add_const_proj_vars(&mut b, "p1_is_sub", "p1_from_end", "p1_a", "p1_b");
    let p2 = add_const_proj_vars(&mut b, "p2_is_sub", "p2_from_end", "p2_a", "p2_b");

    // Concrete array domain: `len >= 1` and `cell <u len`.
    let len_ge_1 = b.cmp(BvCmp::Uge, len, c1);
    let cell_lt_len = b.cmp(BvCmp::Ult, cell, len);
    let wf1 = const_proj_well_formed(&mut b, p1, len, c1);
    let wf2 = const_proj_well_formed(&mut b, p2, len, c1);
    let disj = encode_constant_disjoint(&mut b, p1, p2, c0, c1, plant_arm3_off_by_one);

    b.add_assume(len_ge_1);
    b.add_assume(cell_lt_len);
    b.add_assume(wf1);
    b.add_assume(wf2);
    b.add_assume(disj);

    // Goal: `!(in_proj(p1, len, cell) && in_proj(p2, len, cell))`.
    let in1 = const_proj_contains_cell(&mut b, p1, len, cell);
    let in2 = const_proj_contains_cell(&mut b, p2, len, cell);
    let both_in = b.pred_and(in1, in2);
    let no_collision = b.pred_not(both_in);
    b.set_goal(no_collision);

    b
}

/// Universally proves across all `u16` array lengths `len >= 1`, concrete cells `cell <u len`,
/// and all pairs `(p1, p2)` of `ConstantIndex` / `Subslice` projections that all 5 match arms of
/// `crates/blaze-flow/src/loans.rs::constant_disjoint` are sound:
/// `well_formed(p1, len) && well_formed(p2, len) && constant_disjoint(p1, p2)
///  -> !(in_proj(p1, len, cell) && in_proj(p2, len, cell))`.
pub fn prove_constant_disjoint_soundness<'a>(alloc: Alloc<'a>) -> FlowSoundnessReport<'a> {
    const NAME: &str = "flow_soundness::constant_disjoint_soundness";
    let bv = build_constant_disjoint_problem(false, alloc);
    seal_and_audit_bv_proof(
        NAME,
        FlowSoundnessKind::ConstantDisjointSoundness,
        b"blaze_flow::loans::constant_disjoint:u16:forall len>=1,cell<len,p1,p2. wf/\\disjoint=>!(in(p1,cell)/\\in(p2,cell))",
        b"crates/blaze-flow/src/loans.rs::constant_disjoint(all_5_arms)",
        &bv,
        flow_proof_opts(),
        "all 5 arms of blaze-flow loans::constant_disjoint are sound over concrete u16 memory cells",
        alloc,
    )
}

// =================================================================================================
// Theorem 2: Soundness of `crates/blaze-flow/src/moves.rs::maybe_uninit` (`loans::overlap`)
// =================================================================================================

/// Universally proves across all `u16` array lengths `len >= 1`, concrete cells `cell <u len`,
/// runtime indices `i <u len`, moved-out projections `p_moved in {Whole, ConstantIndex, Subslice}`,
/// and accessed projections `p_acc in {Whole, Index(i), ConstantIndex, Subslice}` that:
/// `(exists cell < len: in_proj(p_moved, len, cell) && in_proj(p_acc, len, cell))
///  -> overlap_for_moves(p_moved, p_acc) == true`.
pub fn prove_move_overlap_soundness<'a>(alloc: Alloc<'a>) -> FlowSoundnessReport<'a> {
    const NAME: &str = "flow_soundness::move_overlap_soundness";

    let mut b = BvBuilder::new_in(alloc);

    let len = b.add_bv_var("len", 16);
    let cell = b.add_bv_var("cell", 16);
    let c0 = b.bv_const(0, 16);
    let c1 = b.bv_const(1, 16);

    let moved_is_whole = b.add_bool_var("moved_is_whole");
    let moved_is_index = b.pred_const(false); // Rust/Blaze `move_out` forbids moving out of `Proj::Index`
    let moved_idx_unused = b.bv_const(0, 16);
    let moved_cproj = add_const_proj_vars(
        &mut b,
        "moved_is_sub",
        "moved_from_end",
        "moved_a",
        "moved_b",
    );
    let p_moved = MoveProjSym {
        is_whole: moved_is_whole,
        is_index: moved_is_index,
        idx_var: moved_idx_unused,
        cproj: moved_cproj,
    };

    let acc_is_whole = b.add_bool_var("acc_is_whole");
    let acc_is_index = b.add_bool_var("acc_is_index");
    let acc_idx = b.add_bv_var("acc_idx", 16);
    let acc_cproj = add_const_proj_vars(&mut b, "acc_is_sub", "acc_from_end", "acc_a", "acc_b");
    let p_acc = MoveProjSym {
        is_whole: acc_is_whole,
        is_index: acc_is_index,
        idx_var: acc_idx,
        cproj: acc_cproj,
    };

    let len_ge_1 = b.cmp(BvCmp::Uge, len, c1);
    let cell_lt_len = b.cmp(BvCmp::Ult, cell, len);
    let wf_moved = move_proj_well_formed(&mut b, p_moved, len, c1);
    let wf_acc = move_proj_well_formed(&mut b, p_acc, len, c1);
    let in_moved = move_proj_contains_cell(&mut b, p_moved, len, cell);
    let in_acc = move_proj_contains_cell(&mut b, p_acc, len, cell);

    b.add_assume(len_ge_1);
    b.add_assume(cell_lt_len);
    b.add_assume(wf_moved);
    b.add_assume(wf_acc);
    b.add_assume(in_moved);
    b.add_assume(in_acc);

    let overlaps = encode_overlap_for_moves(&mut b, p_moved, p_acc, c0, c1);
    b.set_goal(overlaps);

    seal_and_audit_bv_proof(
        NAME,
        FlowSoundnessKind::MoveOverlapSoundness,
        b"blaze_flow::moves::maybe_uninit:u16:forall len,cell,p_moved,p_acc. (in(p_moved,cell)/\\in(p_acc,cell))=>overlap(p_moved,p_acc)",
        b"crates/blaze-flow/src/moves.rs::maybe_uninit+loans::overlap",
        &b,
        flow_proof_opts(),
        "moves::maybe_uninit overlap check never misses a concrete cell collision across Whole/ConstantIndex/Subslice/Index",
        alloc,
    )
}

// =================================================================================================
// Theorem 3: Nested-Index Evaluation-Order Soundness (Dave Plummer UAF Class Impossibility)
// =================================================================================================

const NESTED_ACT_NONE: u64 = 0;
const NESTED_ACT_MOVE_WHOLE: u64 = 1;
const NESTED_ACT_MOVE_CONST_INDEX: u64 = 2;
const NESTED_ACT_BORROW_MUT: u64 = 3;

/// Models the exact 4-step nested-index evaluation trace:
/// `&mut arr[idx1][{ side_effect_on_arr; idx2 }]`
/// over a concrete 2D memory cell `(r, c) == (idx1, idx2)` (`r < R, c < C`):
///
/// - **Step 1:** `arr` initialized (`cell_init = 1`, `cell_mut = 0`).
/// - **Step 2:** outer index `idx1` evaluated (`idx1 <u R`).
/// - **Step 3:** inner index block runs arbitrary action
///   `act in {None, MoveWhole, MoveConstIndex(k), BorrowMut(k)}` on `arr`, updating both the
///   concrete 2D cell state `(cell_init, cell_mut)` and `blaze-flow`'s abstract `(uninit_proj,
///   loan_proj)` state.
/// - **Step 4:** `&mut arr[idx1][idx2]` executes AFTER Step 3; `moves::maybe_uninit` checks
///   `overlap(uninit_proj, Index)` and `loans::conflicts` checks `overlap(loan_proj, Index)`.
///
/// Proves via LRAT + `BLAZE-PCC-V1`:
/// 1. `moves_accepts -> cell_init_after == 1` (target cell `(idx1, idx2)` is guaranteed
///    initialized — nested-index UAF is mathematically impossible).
/// 2. `(moves_accepts && loans_accepts) -> (cell_init_after == 1 && cell_mut_after == 0)`
///    (target cell is both initialized and free of aliasing `&mut` borrows).
pub fn prove_nested_index_eval_order_soundness<'a>(alloc: Alloc<'a>) -> FlowSoundnessReport<'a> {
    const NAME: &str = "flow_soundness::nested_index_eval_order_soundness";

    let mut b = BvBuilder::new_in(alloc);

    // 2D array dimensions `R x C` and evaluated indices `(idx1, idx2)`.
    let rows = b.add_bv_var("rows", 16);
    let cols = b.add_bv_var("cols", 16);
    let idx1 = b.add_bv_var("idx1", 16);
    let idx2 = b.add_bv_var("idx2", 16);
    let cell_r = b.add_bv_var("cell_r", 16);
    let cell_c = b.add_bv_var("cell_c", 16);

    // Step-3 side-effect action and target constant-index projection parameters.
    let act = b.add_bv_var("act", 8);
    let k = b.add_bv_var("k", 16);
    let min_len = b.add_bv_var("min_len", 16);
    let from_end = b.add_bool_var("from_end");

    let c0_16 = b.bv_const(0, 16);
    let c1_16 = b.bv_const(1, 16);
    let c0_8 = b.bv_const(0, 8);
    let c1_8 = b.bv_const(1, 8);
    let act_none = b.bv_const(NESTED_ACT_NONE, 8);
    let act_move_whole = b.bv_const(NESTED_ACT_MOVE_WHOLE, 8);
    let act_move_ci = b.bv_const(NESTED_ACT_MOVE_CONST_INDEX, 8);
    let act_borrow_mut = b.bv_const(NESTED_ACT_BORROW_MUT, 8);

    // Well-formed 2D bounds and concrete observed target cell `(cell_r, cell_c) == (idx1, idx2)`.
    let rows_ge_1 = b.cmp(BvCmp::Uge, rows, c1_16);
    let cols_ge_1 = b.cmp(BvCmp::Uge, cols, c1_16);
    let idx1_lt_r = b.cmp(BvCmp::Ult, idx1, rows);
    let idx2_lt_c = b.cmp(BvCmp::Ult, idx2, cols);
    let r_eq_idx1 = b.cmp(BvCmp::Eq, cell_r, idx1);
    let c_eq_idx2 = b.cmp(BvCmp::Eq, cell_c, idx2);
    let act_valid = b.cmp(BvCmp::Ule, act, act_borrow_mut);

    b.add_assume(rows_ge_1);
    b.add_assume(cols_ge_1);
    b.add_assume(idx1_lt_r);
    b.add_assume(idx2_lt_c);
    b.add_assume(r_eq_idx1);
    b.add_assume(c_eq_idx2);
    b.add_assume(act_valid);

    let is_act_none = b.cmp(BvCmp::Eq, act, act_none);
    let is_act_move_whole = b.cmp(BvCmp::Eq, act, act_move_whole);
    let is_act_move_ci = b.cmp(BvCmp::Eq, act, act_move_ci);
    let is_act_borrow_mut = b.cmp(BvCmp::Eq, act, act_borrow_mut);

    // Constant-index projection payload for `MoveConstIndex(k)` / `BorrowMut(k)`.
    let f_pred = b.pred_const(false);
    let ci_proj = ConstProjSym { is_sub: f_pred, from_end, a: k, b: min_len };
    let uses_ci = b.pred_or(is_act_move_ci, is_act_borrow_mut);
    let ci_wf = const_proj_well_formed(&mut b, ci_proj, rows, c1_16);
    let ci_wf_guard = b.pred_implies(uses_ci, ci_wf);
    b.add_assume(ci_wf_guard);

    // Step 1: `arr` initialized (`cell_init_1 = 1`, `cell_mut_1 = 0`).
    let cell_init_1 = c1_8;
    let cell_mut_1 = c0_8;

    // Step 2: outer index `idx1` evaluated (`idx1 < R`); concrete cell state unchanged.
    let cell_init_2 = cell_init_1;
    let cell_mut_2 = cell_mut_1;

    // Step 3: inner index block executes `act` on `arr`.
    let cell_in_ci_row = const_proj_contains_cell(&mut b, ci_proj, rows, cell_r);
    let init_after_move_ci = b.bv_ite(cell_in_ci_row, c0_8, cell_init_2);
    let init_after_move_whole = b.bv_ite(is_act_move_whole, c0_8, cell_init_2);
    let init_after_ci_branch = b.bv_ite(is_act_move_ci, init_after_move_ci, init_after_move_whole);
    let cell_init_3 = b.bv_ite(is_act_none, cell_init_2, init_after_ci_branch);

    let mut_after_borrow_ci = b.bv_ite(cell_in_ci_row, c1_8, cell_mut_2);
    let cell_mut_3 = b.bv_ite(is_act_borrow_mut, mut_after_borrow_ci, cell_mut_2);

    // Abstract `blaze-flow` state updated by Step 3:
    let has_uninit = b.pred_or(is_act_move_whole, is_act_move_ci);
    let uninit_proj = MoveProjSym {
        is_whole: is_act_move_whole,
        is_index: f_pred,
        idx_var: c0_16,
        cproj: ci_proj,
    };

    let has_mut_loan = is_act_borrow_mut;
    let loan_proj = MoveProjSym {
        is_whole: f_pred,
        is_index: f_pred,
        idx_var: c0_16,
        cproj: ci_proj,
    };

    // Step 4: `&mut arr[idx1][idx2]` accesses `arr[Index(idx1)]` AFTER Step 3.
    let t_pred = b.pred_const(true);
    let acc_proj = MoveProjSym {
        is_whole: f_pred,
        is_index: t_pred,
        idx_var: idx1,
        cproj: ci_proj,
    };

    let uninit_overlaps = encode_overlap_for_moves(&mut b, uninit_proj, acc_proj, c0_16, c1_16);
    let maybe_uninit_step4 = b.pred_and(has_uninit, uninit_overlaps);
    let moves_accepts = b.pred_not(maybe_uninit_step4);

    let loan_overlaps = encode_overlap_for_moves(&mut b, loan_proj, acc_proj, c0_16, c1_16);
    let loan_conflict_step4 = b.pred_and(has_mut_loan, loan_overlaps);
    let loans_accepts = b.pred_not(loan_conflict_step4);

    // Safety goals at Step 4:
    // 1. `moves_accepts -> cell_init_3 == 1` (zero nested-index UAF!)
    // 2. `(moves_accepts && loans_accepts) -> (cell_init_3 == 1 && cell_mut_3 == 0)` (zero UAF & zero aliasing `&mut`!)
    let target_is_init = b.cmp(BvCmp::Eq, cell_init_3, c1_8);
    let target_not_aliased = b.cmp(BvCmp::Eq, cell_mut_3, c0_8);
    let goal_no_uaf = b.pred_implies(moves_accepts, target_is_init);

    let both_accept = b.pred_and(moves_accepts, loans_accepts);
    let target_safe = b.pred_and(target_is_init, target_not_aliased);
    let goal_full_safety = b.pred_implies(both_accept, target_safe);

    let goal = b.pred_and(goal_no_uaf, goal_full_safety);
    b.set_goal(goal);

    seal_and_audit_bv_proof(
        NAME,
        FlowSoundnessKind::NestedIndexEvalOrderSoundness,
        b"blaze_flow::nested_index_4step:&mut arr[idx1][{act;idx2}]:!maybe_uninit=>cell_init==1/\\(!maybe_uninit/\\!loan_conflict)=>cell_mut==0",
        b"crates/blaze-flow/src/moves.rs::maybe_uninit+loans.rs::overlap(step4_post_inner_block)",
        &b,
        flow_proof_opts(),
        "4-step nested-index evaluation trace &mut arr[idx1][{act; idx2}] guarantees initialized, unaliased target cell",
        alloc,
    )
}

// =================================================================================================
// Theorem 4: Coinductive Soundness of Two-Phase Borrow Lifecycle (RFC 2025 / `blaze-flow`)
// =================================================================================================

const PHASE_NONE: u64 = 0;
const PHASE_RESERVED: u64 = 1;
const PHASE_ACTIVATED: u64 = 2;
const PHASE_RELEASED: u64 = 3;

const MAX_SHARED_BORROWS: u64 = 15;

const TP_OP_RESERVE: u64 = 0;
const TP_OP_ACTIVATE: u64 = 1;
const TP_OP_RELEASE: u64 = 2;
const TP_OP_WRITE_TWO_PHASE: u64 = 3;
const TP_OP_SHARED_START: u64 = 4;
const TP_OP_SHARED_END: u64 = 5;
const TP_OP_ALIAS_READ: u64 = 6;
const TP_OP_ALIAS_WRITE: u64 = 7;
const TP_OP_ALIAS_MOVE: u64 = 8;
const TP_OP_OTHER_MUT_START: u64 = 9;
const TP_OP_OTHER_MUT_END: u64 = 10;

const TP_STATE_WIDTHS: &[(&str, u8)] = &[
    ("phase", 8),
    ("shared_count", 8),
    ("other_mut", 8),
    ("moved", 8),
    ("ub_flag", 8),
];

const TP_EVENT_WIDTHS: &[(&str, u8)] = &[("op", 8)];

/// Reactive transition-system model of `blaze-flow`'s RFC 2025 two-phase borrow lifecycle
/// (`crates/blaze-flow/src/loans.rs` lines 57–75 and 126–136):
///
/// - While `Reserved`, reads and shared borrows are permitted (no mutation through the two-phase
///   borrow has occurred yet), while writes, moves, and conflicting `&mut` borrows are forbidden.
/// - At `Activate`, zero conflicting shared or `&mut` borrows may remain live.
/// - While `Activated`, full `&mut` exclusivity holds: writes through the activated borrow are
///   safe and all alias reads/writes/moves/borrows are forbidden.
/// - Setting `allow_write_while_reserved = true` plants Control 3 (mutating through a `Reserved`
///   two-phase borrow while an active shared borrow exists -> aliasing-mutation UB).
struct TwoPhaseBorrowMachine {
    allow_write_while_reserved: bool,
}

impl TransitionSystem for TwoPhaseBorrowMachine {
    fn name(&self) -> &str {
        if self.allow_write_while_reserved {
            "flow_soundness::planted::two_phase_write_while_reserved"
        } else {
            "flow_soundness::two_phase_borrow_soundness"
        }
    }

    fn state_widths(&self) -> &[(&str, u8)] {
        TP_STATE_WIDTHS
    }

    fn event_widths(&self) -> &[(&str, u8)] {
        TP_EVENT_WIDTHS
    }

    fn init(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let phase = state[0];
        let shared_count = state[1];
        let other_mut = state[2];
        let moved = state[3];
        let ub_flag = state[4];

        let c0 = b.bv_const(0, 8);
        let p0 = b.cmp(BvCmp::Eq, phase, c0);
        let s0 = b.cmp(BvCmp::Eq, shared_count, c0);
        let m0 = b.cmp(BvCmp::Eq, other_mut, c0);
        let mv0 = b.cmp(BvCmp::Eq, moved, c0);
        let u0 = b.cmp(BvCmp::Eq, ub_flag, c0);
        and_all(b, &[p0, s0, m0, mv0, u0])
    }

    fn invariant(&self, b: &mut BvBuilder<'_>, state: &[BvId]) -> PredId {
        let phase = state[0];
        let shared_count = state[1];
        let other_mut = state[2];
        let moved = state[3];
        let ub_flag = state[4];

        let c0 = b.bv_const(0, 8);
        let c1 = b.bv_const(1, 8);
        let c_res = b.bv_const(PHASE_RESERVED, 8);
        let c_act = b.bv_const(PHASE_ACTIVATED, 8);
        let c_rel = b.bv_const(PHASE_RELEASED, 8);
        let c_max_sh = b.bv_const(MAX_SHARED_BORROWS, 8);

        let phase_valid = b.cmp(BvCmp::Ule, phase, c_rel);
        let shared_valid = b.cmp(BvCmp::Ule, shared_count, c_max_sh);
        let other_mut_valid = b.cmp(BvCmp::Ule, other_mut, c1);
        let moved_valid = b.cmp(BvCmp::Ule, moved, c1);
        let no_ub = b.cmp(BvCmp::Eq, ub_flag, c0);

        let is_res = b.cmp(BvCmp::Eq, phase, c_res);
        let is_act = b.cmp(BvCmp::Eq, phase, c_act);
        let not_res = b.pred_not(is_res);
        let not_act = b.pred_not(is_act);
        let tp_inactive = b.pred_and(not_res, not_act);

        let shared_zero = b.cmp(BvCmp::Eq, shared_count, c0);
        let no_other_mut = b.cmp(BvCmp::Eq, other_mut, c0);
        let has_other_mut = b.cmp(BvCmp::Eq, other_mut, c1);
        let not_moved = b.cmp(BvCmp::Eq, moved, c0);
        let is_moved = b.cmp(BvCmp::Eq, moved, c1);

        // 1. A moved-out place cannot have any live borrow (reserved, activated, shared, or mut).
        let moved_excl_rhs = and_all(b, &[tp_inactive, shared_zero, no_other_mut]);
        let inv_moved = b.pred_implies(is_moved, moved_excl_rhs);

        // 2. A conflicting `&mut` borrow excludes any two-phase borrow and any shared borrow.
        let other_mut_rhs = b.pred_and(tp_inactive, shared_zero);
        let inv_other_mut = b.pred_implies(has_other_mut, other_mut_rhs);

        // 3. An `Activated` two-phase borrow has full `&mut` exclusivity: zero shared borrows,
        //    zero conflicting `&mut`, and initialized.
        let act_excl_rhs = and_all(b, &[shared_zero, no_other_mut, not_moved]);
        let inv_activated = b.pred_implies(is_act, act_excl_rhs);

        // 4. A `Reserved` two-phase borrow excludes conflicting `&mut` and move-out, while
        //    permitting concurrent `shared_count >= 0` shared borrows (RFC 2025).
        let res_rhs = b.pred_and(no_other_mut, not_moved);
        let inv_reserved = b.pred_implies(is_res, res_rhs);

        and_all(
            b,
            &[
                phase_valid,
                shared_valid,
                other_mut_valid,
                moved_valid,
                no_ub,
                inv_moved,
                inv_other_mut,
                inv_activated,
                inv_reserved,
            ],
        )
    }

    fn step(
        &self,
        b: &mut BvBuilder<'_>,
        state: &[BvId],
        event: &[BvId],
        next_state: &[BvId],
    ) -> PredId {
        let phase = state[0];
        let shared_count = state[1];
        let other_mut = state[2];
        let moved = state[3];
        let ub_flag = state[4];

        let op = event[0];

        let n_phase = next_state[0];
        let n_shared = next_state[1];
        let n_other_mut = next_state[2];
        let n_moved = next_state[3];
        let n_ub = next_state[4];

        let c0 = b.bv_const(0, 8);
        let c1 = b.bv_const(1, 8);
        let c_none = b.bv_const(PHASE_NONE, 8);
        let c_res = b.bv_const(PHASE_RESERVED, 8);
        let c_act = b.bv_const(PHASE_ACTIVATED, 8);
        let c_rel = b.bv_const(PHASE_RELEASED, 8);
        let c_max_sh = b.bv_const(MAX_SHARED_BORROWS, 8);

        let op_reserve = b.bv_const(TP_OP_RESERVE, 8);
        let op_activate = b.bv_const(TP_OP_ACTIVATE, 8);
        let op_release = b.bv_const(TP_OP_RELEASE, 8);
        let op_write_tp = b.bv_const(TP_OP_WRITE_TWO_PHASE, 8);
        let op_shared_start = b.bv_const(TP_OP_SHARED_START, 8);
        let op_shared_end = b.bv_const(TP_OP_SHARED_END, 8);
        let op_alias_read = b.bv_const(TP_OP_ALIAS_READ, 8);
        let op_alias_write = b.bv_const(TP_OP_ALIAS_WRITE, 8);
        let op_alias_move = b.bv_const(TP_OP_ALIAS_MOVE, 8);
        let op_other_mut_start = b.bv_const(TP_OP_OTHER_MUT_START, 8);
        let op_other_mut_end = b.bv_const(TP_OP_OTHER_MUT_END, 8);

        let is_op_reserve = b.cmp(BvCmp::Eq, op, op_reserve);
        let is_op_activate = b.cmp(BvCmp::Eq, op, op_activate);
        let is_op_release = b.cmp(BvCmp::Eq, op, op_release);
        let is_op_write_tp = b.cmp(BvCmp::Eq, op, op_write_tp);
        let is_op_shared_start = b.cmp(BvCmp::Eq, op, op_shared_start);
        let is_op_shared_end = b.cmp(BvCmp::Eq, op, op_shared_end);
        let is_op_alias_read = b.cmp(BvCmp::Eq, op, op_alias_read);
        let is_op_alias_write = b.cmp(BvCmp::Eq, op, op_alias_write);
        let is_op_alias_move = b.cmp(BvCmp::Eq, op, op_alias_move);
        let is_op_other_mut_start = b.cmp(BvCmp::Eq, op, op_other_mut_start);
        let is_op_other_mut_end = b.cmp(BvCmp::Eq, op, op_other_mut_end);

        let is_none = b.cmp(BvCmp::Eq, phase, c_none);
        let is_res = b.cmp(BvCmp::Eq, phase, c_res);
        let is_act = b.cmp(BvCmp::Eq, phase, c_act);
        let is_rel = b.cmp(BvCmp::Eq, phase, c_rel);
        let not_res = b.pred_not(is_res);
        let not_act = b.pred_not(is_act);
        let can_reserve_phase = b.pred_or(is_none, is_rel);
        let tp_live = b.pred_or(is_res, is_act);
        let tp_inactive = b.pred_and(not_res, not_act);

        let shared_zero = b.cmp(BvCmp::Eq, shared_count, c0);
        let shared_pos = b.cmp(BvCmp::Ugt, shared_count, c0);
        let shared_room = b.cmp(BvCmp::Ult, shared_count, c_max_sh);
        let no_other_mut = b.cmp(BvCmp::Eq, other_mut, c0);
        let has_other_mut = b.cmp(BvCmp::Eq, other_mut, c1);
        let not_moved = b.cmp(BvCmp::Eq, moved, c0);
        let is_moved = b.cmp(BvCmp::Eq, moved, c1);

        // 0. ReserveTwoPhase: allowed even when `shared_count > 0` (acts as shared read on entry).
        let fire_reserve = and_all(b, &[is_op_reserve, can_reserve_phase, no_other_mut, not_moved]);

        // 1. ActivateTwoPhase: write access (`except: Some(l)`); requires ZERO live shared/mut borrows.
        let fire_activate =
            and_all(b, &[is_op_activate, is_res, shared_zero, no_other_mut, not_moved]);

        // 2. ReleaseTwoPhase: ends a Reserved or Activated two-phase borrow.
        let fire_release = b.pred_and(is_op_release, tp_live);

        // 3. WriteThroughTwoPhase: mutates through the two-phase borrow.
        //    Concrete memory-safety oracle: mutating while any alias borrow (`shared_count > 0`
        //    or `other_mut == 1`) is live or place is moved sets `ub_flag = 1`.
        let write_tp_guard = if self.allow_write_while_reserved {
            b.pred_or(is_act, is_res)
        } else {
            is_act
        };
        let fire_write_tp = b.pred_and(is_op_write_tp, write_tp_guard);
        let write_tp_ub = or_all(b, &[shared_pos, has_other_mut, is_moved]);
        let write_tp_next_ub = b.bv_ite(write_tp_ub, c1, ub_flag);

        // 4. SharedBorrowStart: PERMITTED while `Reserved` (`not_act`), forbidden while `Activated`.
        let fire_shared_start =
            and_all(b, &[is_op_shared_start, not_act, no_other_mut, not_moved, shared_room]);
        let shared_start_ub = or_all(b, &[is_act, has_other_mut, is_moved]);
        let shared_start_next_ub = b.bv_ite(shared_start_ub, c1, ub_flag);
        let shared_inc = b.bv_bin(BvBinOp::Add, shared_count, c1);

        // 5. SharedBorrowEnd: releases one active shared borrow.
        let fire_shared_end = b.pred_and(is_op_shared_end, shared_pos);
        let shared_dec = b.bv_bin(BvBinOp::Sub, shared_count, c1);

        // 6. AliasRead: PERMITTED while `Reserved` (`not_act`), forbidden while `Activated`.
        let fire_alias_read = and_all(b, &[is_op_alias_read, not_act, no_other_mut, not_moved]);
        let alias_read_ub = or_all(b, &[is_act, has_other_mut, is_moved]);
        let alias_read_next_ub = b.bv_ite(alias_read_ub, c1, ub_flag);

        // 7. AliasWrite: forbidden while `Reserved` OR `Activated` OR any other borrow is live.
        let fire_alias_write =
            and_all(b, &[is_op_alias_write, tp_inactive, shared_zero, no_other_mut]);
        let alias_write_ub = or_all(b, &[is_res, is_act, shared_pos, has_other_mut]);
        let alias_write_next_ub = b.bv_ite(alias_write_ub, c1, ub_flag);

        // 8. AliasMove: forbidden while `Reserved` OR `Activated` OR any other borrow is live or already moved.
        let fire_alias_move =
            and_all(b, &[is_op_alias_move, tp_inactive, shared_zero, no_other_mut, not_moved]);
        let alias_move_ub = or_all(b, &[is_res, is_act, shared_pos, has_other_mut, is_moved]);
        let alias_move_next_ub = b.bv_ite(alias_move_ub, c1, ub_flag);

        // 9. OtherMutStart: forbidden while `Reserved` OR `Activated` OR any other borrow is live or moved.
        let fire_other_mut_start =
            and_all(b, &[is_op_other_mut_start, tp_inactive, shared_zero, no_other_mut, not_moved]);
        let other_mut_ub = or_all(b, &[is_res, is_act, shared_pos, has_other_mut, is_moved]);
        let other_mut_next_ub = b.bv_ite(other_mut_ub, c1, ub_flag);

        // 10. OtherMutEnd: releases the conflicting `&mut` borrow.
        let fire_other_mut_end = b.pred_and(is_op_other_mut_end, has_other_mut);

        // Fold mutually exclusive transitions (stutter on unknown op or unsatisfied guard).
        let mut exp_phase = phase;
        let mut exp_shared = shared_count;
        let mut exp_other_mut = other_mut;
        let mut exp_moved = moved;
        let mut exp_ub = ub_flag;

        exp_other_mut = b.bv_ite(fire_other_mut_end, c0, exp_other_mut);

        exp_other_mut = b.bv_ite(fire_other_mut_start, c1, exp_other_mut);
        exp_ub = b.bv_ite(fire_other_mut_start, other_mut_next_ub, exp_ub);

        exp_moved = b.bv_ite(fire_alias_move, c1, exp_moved);
        exp_ub = b.bv_ite(fire_alias_move, alias_move_next_ub, exp_ub);

        exp_moved = b.bv_ite(fire_alias_write, c0, exp_moved);
        exp_ub = b.bv_ite(fire_alias_write, alias_write_next_ub, exp_ub);

        exp_ub = b.bv_ite(fire_alias_read, alias_read_next_ub, exp_ub);

        exp_shared = b.bv_ite(fire_shared_end, shared_dec, exp_shared);

        exp_shared = b.bv_ite(fire_shared_start, shared_inc, exp_shared);
        exp_ub = b.bv_ite(fire_shared_start, shared_start_next_ub, exp_ub);

        exp_ub = b.bv_ite(fire_write_tp, write_tp_next_ub, exp_ub);

        exp_phase = b.bv_ite(fire_release, c_rel, exp_phase);
        exp_phase = b.bv_ite(fire_activate, c_act, exp_phase);
        exp_phase = b.bv_ite(fire_reserve, c_res, exp_phase);

        let eq_phase = b.cmp(BvCmp::Eq, n_phase, exp_phase);
        let eq_shared = b.cmp(BvCmp::Eq, n_shared, exp_shared);
        let eq_other_mut = b.cmp(BvCmp::Eq, n_other_mut, exp_other_mut);
        let eq_moved = b.cmp(BvCmp::Eq, n_moved, exp_moved);
        let eq_ub = b.cmp(BvCmp::Eq, n_ub, exp_ub);
        and_all(b, &[eq_phase, eq_shared, eq_other_mut, eq_moved, eq_ub])
    }
}

/// Coinductively proves across all unbounded traces that `blaze-flow`'s two-phase borrow rules
/// (`Reserved -> Activated -> Released`) guarantee zero aliasing-mutation UB and full `&mut`
/// exclusivity upon activation, while permitting reads and shared borrows during reservation.
pub fn prove_two_phase_borrow_soundness<'a>(alloc: Alloc<'a>) -> FlowSoundnessReport<'a> {
    let sys = TwoPhaseBorrowMachine { allow_write_while_reserved: false };
    let name = sys.name();

    match prove_coinductive_invariant(&sys, BvOpts::default_fast(), alloc) {
        CoindVerdict::Proved { init_cert, step_cert, envelope, verified, .. } => {
            let wire = serialize_envelope(&envelope, alloc);
            let summary = format_in!(
                alloc,
                "proved coinductive two-phase borrow lifecycle soundness (init={} LRAT steps, step={} LRAT steps, {} audited steps)",
                init_cert.num_proof_steps,
                step_cert.num_proof_steps,
                verified.checked_steps()
            );
            FlowSoundnessReport {
                name: AString::from_str_in(name, alloc),
                kind: FlowSoundnessKind::TwoPhaseBorrowSoundness,
                passed: true,
                summary,
                verified: Some(verified),
                pcc_wire: Some(wire),
                counterexample: None,
            }
        }
        CoindVerdict::InitViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            failed_report(
                name,
                FlowSoundnessKind::TwoPhaseBorrowSoundness,
                format_in!(alloc, "two-phase borrow init violated invariant: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        CoindVerdict::StepViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            failed_report(
                name,
                FlowSoundnessKind::TwoPhaseBorrowSoundness,
                format_in!(alloc, "two-phase borrow step violated invariant: {}", ce_str.as_str()),
                Some(ce_str),
                alloc,
            )
        }
        CoindVerdict::BudgetExceeded { phase, conflicts } => failed_report(
            name,
            FlowSoundnessKind::TwoPhaseBorrowSoundness,
            format_in!(
                alloc,
                "two-phase borrow proof exceeded budget in `{phase}` ({conflicts} conflicts)"
            ),
            None,
            alloc,
        ),
        CoindVerdict::Refused { reason } => {
            failed_report(name, FlowSoundnessKind::TwoPhaseBorrowSoundness, reason, None, alloc)
        }
    }
}

// =================================================================================================
// 3 Causal Planted Soundness-Regression Controls (Rule 23: ALL MUST BE REFUTED)
// =================================================================================================

/// Planted Control 1 (`planted::moves_prefix_only_dave_plummer_uaf`):
/// Replaces `loans::overlap` in `moves::maybe_uninit` with the legacy pre-fix `is_prefix`-only
/// check on `ConstantIndex(offset, min_len, from_end=false)` moved out vs `Index(i)` borrowed.
/// MUST be refuted by the CDCL+LRAT solver with an exact concrete Dave Plummer UAF witness
/// (`len >= 1`, `cell == offset == i < len`, uninitialized cell accepted because `is_prefix == false`).
pub fn verify_planted_moves_prefix_only_uaf<'a>(alloc: Alloc<'a>) -> FlowSoundnessReport<'a> {
    const NAME: &str = "flow_soundness::planted::moves_prefix_only_dave_plummer_uaf";

    let mut b = BvBuilder::new_in(alloc);

    let len = b.add_bv_var("len", 16);
    let cell = b.add_bv_var("cell", 16);
    let c1 = b.bv_const(1, 16);

    let f_pred = b.pred_const(false);
    let t_pred = b.pred_const(true);
    let zero_u16 = b.bv_const(0, 16);

    // Moved-out projection: `ConstantIndex { offset, min_length, from_end: false }` (e.g. `let [row] = arr;`).
    let offset = b.add_bv_var("offset", 16);
    let min_len = b.add_bv_var("min_len", 16);
    let moved_cproj = ConstProjSym { is_sub: f_pred, from_end: f_pred, a: offset, b: min_len };
    let p_moved = MoveProjSym {
        is_whole: f_pred,
        is_index: f_pred,
        idx_var: zero_u16,
        cproj: moved_cproj,
    };

    // Accessed projection: runtime `Index(i)` (e.g. `&mut arr[i]`).
    let acc_idx = b.add_bv_var("i", 16);
    let p_acc = MoveProjSym {
        is_whole: f_pred,
        is_index: t_pred,
        idx_var: acc_idx,
        cproj: moved_cproj,
    };

    let len_ge_1 = b.cmp(BvCmp::Uge, len, c1);
    let cell_lt_len = b.cmp(BvCmp::Ult, cell, len);
    let wf_moved = move_proj_well_formed(&mut b, p_moved, len, c1);
    let wf_acc = move_proj_well_formed(&mut b, p_acc, len, c1);
    let in_moved = move_proj_contains_cell(&mut b, p_moved, len, cell);
    let in_acc = move_proj_contains_cell(&mut b, p_acc, len, cell);

    b.add_assume(len_ge_1);
    b.add_assume(cell_lt_len);
    b.add_assume(wf_moved);
    b.add_assume(wf_acc);
    b.add_assume(in_moved);
    b.add_assume(in_acc);

    // Buggy pre-fix goal: legacy `is_prefix`-only check instead of `loans::overlap`.
    let legacy_prefix = encode_legacy_prefix_only_for_moves(&mut b, p_moved, p_acc);
    b.set_goal(legacy_prefix);

    match prove_bv(&b, BvOpts::default_fast(), alloc) {
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            let len_v = lookup_bv(&ce, "len");
            let cell_v = lookup_bv(&ce, "cell");
            let off_v = lookup_bv(&ce, "offset");
            let min_v = lookup_bv(&ce, "min_len");
            let idx_v = lookup_bv(&ce, "i");
            match (len_v, cell_v, off_v, min_v, idx_v) {
                (Some(lv), Some(cv), Some(ov), Some(mv), Some(iv))
                    if lv >= 1 && cv < lv && ov < mv && mv <= lv && cv == ov && cv == iv =>
                {
                    FlowSoundnessReport {
                        name: AString::from_str_in(NAME, alloc),
                        kind: FlowSoundnessKind::PlantedSoundnessRegressionControl,
                        passed: true,
                        summary: format_in!(
                            alloc,
                            "refuted legacy is_prefix-only moves check and discovered concrete Dave Plummer UAF witness (len={lv}, cell={cv}, ConstantIndex(offset={ov}, min_len={mv}) vs Index(i={iv}))"
                        ),
                        verified: None,
                        pcc_wire: None,
                        counterexample: Some(ce_str),
                    }
                }
                _ => failed_report(
                    NAME,
                    FlowSoundnessKind::PlantedSoundnessRegressionControl,
                    format_in!(
                        alloc,
                        "planted moves_prefix_only counterexample failed UAF witness check: {}",
                        ce_str.as_str()
                    ),
                    Some(ce_str),
                    alloc,
                ),
            }
        }
        BvVerdict::Proved(_) => failed_report(
            NAME,
            FlowSoundnessKind::PlantedSoundnessRegressionControl,
            format_in!(
                alloc,
                "SOUNDNESS ERROR: legacy is_prefix-only moves check was erroneously proved"
            ),
            None,
            alloc,
        ),
        BvVerdict::BudgetExceeded { conflicts } => failed_report(
            NAME,
            FlowSoundnessKind::PlantedSoundnessRegressionControl,
            format_in!(
                alloc,
                "planted moves_prefix_only control exceeded budget ({conflicts} conflicts)"
            ),
            None,
            alloc,
        ),
        BvVerdict::Refused { reason } => failed_report(
            NAME,
            FlowSoundnessKind::PlantedSoundnessRegressionControl,
            reason,
            None,
            alloc,
        ),
    }
}

/// Planted Control 2 (`planted::constant_disjoint_off_by_one`):
/// Plants a 1-character off-by-one bug in Arm 3 of `loans::constant_disjoint`
/// (`offset >= to` weakened to `offset >= to.saturating_sub(1)`).
/// MUST be immediately refuted with a concrete colliding `(len, cell, offset, to)` where
/// `cell == offset == to - 1 < len`.
pub fn verify_planted_constant_disjoint_off_by_one<'a>(
    alloc: Alloc<'a>,
) -> FlowSoundnessReport<'a> {
    const NAME: &str = "flow_soundness::planted::constant_disjoint_off_by_one";

    let bv = build_constant_disjoint_problem(true, alloc);

    match prove_bv(&bv, BvOpts::default_fast(), alloc) {
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            let len_v = lookup_bv(&ce, "len");
            let cell_v = lookup_bv(&ce, "cell");
            let p1_sub = lookup_bool(&ce, "p1_is_sub");
            let p1_end = lookup_bool(&ce, "p1_from_end");
            let p1_a = lookup_bv(&ce, "p1_a");
            let p1_b = lookup_bv(&ce, "p1_b");
            let p2_sub = lookup_bool(&ce, "p2_is_sub");
            let p2_end = lookup_bool(&ce, "p2_from_end");
            let p2_a = lookup_bv(&ce, "p2_a");
            let p2_b = lookup_bv(&ce, "p2_b");

            let extracted = match (
                len_v, cell_v, p1_sub, p1_end, p1_a, p1_b, p2_sub, p2_end, p2_a, p2_b,
            ) {
                (
                    Some(lv),
                    Some(cv),
                    Some(false),
                    Some(false),
                    Some(off),
                    Some(_),
                    Some(true),
                    Some(false),
                    Some(from),
                    Some(to),
                ) => Some((lv, cv, off, from, to)),
                (
                    Some(lv),
                    Some(cv),
                    Some(true),
                    Some(false),
                    Some(from),
                    Some(to),
                    Some(false),
                    Some(false),
                    Some(off),
                    Some(_),
                ) => Some((lv, cv, off, from, to)),
                _ => None,
            };

            match extracted {
                Some((lv, cv, off, from, to))
                    if lv >= 1 && cv < lv && cv == off && from <= cv && cv < to && off + 1 == to =>
                {
                    FlowSoundnessReport {
                        name: AString::from_str_in(NAME, alloc),
                        kind: FlowSoundnessKind::PlantedSoundnessRegressionControl,
                        passed: true,
                        summary: format_in!(
                            alloc,
                            "refuted planted Arm-3 off-by-one constant_disjoint bug with colliding concrete cell (len={lv}, cell={cv}, offset={off}, sub=[{from}..{to}))"
                        ),
                        verified: None,
                        pcc_wire: None,
                        counterexample: Some(ce_str),
                    }
                }
                _ => failed_report(
                    NAME,
                    FlowSoundnessKind::PlantedSoundnessRegressionControl,
                    format_in!(
                        alloc,
                        "planted constant_disjoint off-by-one counterexample failed witness check: {}",
                        ce_str.as_str()
                    ),
                    Some(ce_str),
                    alloc,
                ),
            }
        }
        BvVerdict::Proved(_) => failed_report(
            NAME,
            FlowSoundnessKind::PlantedSoundnessRegressionControl,
            format_in!(
                alloc,
                "SOUNDNESS ERROR: planted Arm-3 off-by-one constant_disjoint bug was erroneously proved"
            ),
            None,
            alloc,
        ),
        BvVerdict::BudgetExceeded { conflicts } => failed_report(
            NAME,
            FlowSoundnessKind::PlantedSoundnessRegressionControl,
            format_in!(
                alloc,
                "planted constant_disjoint off-by-one control exceeded budget ({conflicts} conflicts)"
            ),
            None,
            alloc,
        ),
        BvVerdict::Refused { reason } => failed_report(
            NAME,
            FlowSoundnessKind::PlantedSoundnessRegressionControl,
            reason,
            None,
            alloc,
        ),
    }
}

/// Planted Control 3 (`planted::two_phase_write_while_reserved`):
/// Allows a mutating write through a `Reserved` two-phase borrow alongside an active shared borrow.
/// MUST return `CoindVerdict::StepViolated` exhibiting `phase == Reserved`, `shared_count >= 1`,
/// `ev::op == WriteThroughTwoPhase`, and `next::ub_flag == 1`.
pub fn verify_planted_two_phase_write_while_reserved<'a>(
    alloc: Alloc<'a>,
) -> FlowSoundnessReport<'a> {
    let sys = TwoPhaseBorrowMachine { allow_write_while_reserved: true };
    let name = sys.name();

    match prove_coinductive_invariant(&sys, BvOpts::default_fast(), alloc) {
        CoindVerdict::StepViolated(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            let phase_v = lookup_bv(&ce, "phase");
            let shared_v = lookup_bv(&ce, "shared_count");
            let op_v = lookup_bv(&ce, "ev::op");
            let next_ub_v = lookup_bv(&ce, "next::ub_flag");
            match (phase_v, shared_v, op_v, next_ub_v) {
                (Some(PHASE_RESERVED), Some(sh), Some(TP_OP_WRITE_TWO_PHASE), Some(1))
                    if sh >= 1 =>
                {
                    FlowSoundnessReport {
                        name: AString::from_str_in(name, alloc),
                        kind: FlowSoundnessKind::PlantedSoundnessRegressionControl,
                        passed: true,
                        summary: format_in!(
                            alloc,
                            "caught planted write-while-reserved two-phase borrow bug via StepViolated (phase=Reserved, shared_count={sh}, op=WriteThroughTwoPhase -> ub_flag=1)"
                        ),
                        verified: None,
                        pcc_wire: None,
                        counterexample: Some(ce_str),
                    }
                }
                _ => failed_report(
                    name,
                    FlowSoundnessKind::PlantedSoundnessRegressionControl,
                    format_in!(
                        alloc,
                        "planted two-phase StepViolated counterexample failed witness check: {}",
                        ce_str.as_str()
                    ),
                    Some(ce_str),
                    alloc,
                ),
            }
        }
        other => failed_report(
            name,
            FlowSoundnessKind::PlantedSoundnessRegressionControl,
            format_in!(
                alloc,
                "planted two-phase control expected CoindVerdict::StepViolated, got {other:?}"
            ),
            None,
            alloc,
        ),
    }
}

// =================================================================================================
// Full `blaze-flow` Soundness Proof Suite
// =================================================================================================

/// Execute all 4 formal machine-checked `blaze-flow` soundness theorems (each sealed into a
/// fresh-verified LRAT + `BLAZE-PCC-V1` [`VerifiedArtifact`]) plus all 3 causal planted
/// soundness-regression controls (each refuted with a concrete counterexample).
pub fn verify_flow_soundness_suite<'a>(alloc: Alloc<'a>) -> AVec<'a, FlowSoundnessReport<'a>> {
    let mut reports = AVec::with_capacity_in(7, alloc);
    reports.push(prove_constant_disjoint_soundness(alloc));
    reports.push(prove_move_overlap_soundness(alloc));
    reports.push(prove_nested_index_eval_order_soundness(alloc));
    reports.push(prove_two_phase_borrow_soundness(alloc));
    reports.push(verify_planted_moves_prefix_only_uaf(alloc));
    reports.push(verify_planted_constant_disjoint_off_by_one(alloc));
    reports.push(verify_planted_two_phase_write_while_reserved(alloc));
    reports
}

// =================================================================================================
// Unit Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;

    use super::{FlowSoundnessKind, verify_flow_soundness_suite};
    use crate::pcc::{EffectManifest, verify_pcc_wire};

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn flow_soundness_suite_proves_real_blaze_flow_rules_and_catches_dave_plummer_bug() {
        let alloc = test_alloc();
        let reports = verify_flow_soundness_suite(alloc);
        assert_eq!(
            reports.len(),
            7,
            "expected 4 real blaze-flow soundness theorems + 3 planted soundness-regression controls"
        );

        let manifest = EffectManifest::pure_total();
        let mut positive_count = 0usize;
        let mut control_count = 0usize;
        let mut saw_const_disjoint = false;
        let mut saw_move_overlap = false;
        let mut saw_nested_index = false;
        let mut saw_two_phase = false;

        for report in reports.as_slice() {
            assert!(
                report.passed,
                "flow soundness item `{}` failed: {}",
                report.name.as_str(),
                report.summary.as_str()
            );

            if report.kind == FlowSoundnessKind::PlantedSoundnessRegressionControl {
                control_count += 1;
                assert!(
                    report.counterexample.is_some(),
                    "planted control `{}` must produce a concrete counterexample",
                    report.name.as_str()
                );
                assert!(
                    report.verified.is_none(),
                    "planted control `{}` must not mint a VerifiedArtifact",
                    report.name.as_str()
                );
                assert!(
                    report.pcc_wire.is_none(),
                    "planted control `{}` must not emit a BLAZE-PCC-V1 wire envelope",
                    report.name.as_str()
                );
            } else {
                positive_count += 1;
                match report.kind {
                    FlowSoundnessKind::ConstantDisjointSoundness => saw_const_disjoint = true,
                    FlowSoundnessKind::MoveOverlapSoundness => saw_move_overlap = true,
                    FlowSoundnessKind::NestedIndexEvalOrderSoundness => saw_nested_index = true,
                    FlowSoundnessKind::TwoPhaseBorrowSoundness => saw_two_phase = true,
                    FlowSoundnessKind::PlantedSoundnessRegressionControl => unreachable!(),
                }
                let verified = report
                    .verified
                    .as_ref()
                    .expect("positive flow soundness proof must mint a VerifiedArtifact");
                assert_eq!(verified.item(), report.name.as_str());
                assert!(
                    verified.checked_steps() >= 1,
                    "positive flow soundness proof `{}` must record verified LRAT steps",
                    report.name.as_str()
                );
                let wire = report
                    .pcc_wire
                    .as_ref()
                    .expect("positive flow soundness proof must carry a BLAZE-PCC-V1 wire envelope");
                let rechecked = verify_pcc_wire(wire.as_str(), &manifest, alloc)
                    .expect("BLAZE-PCC-V1 wire envelope must pass fresh zero-trust audit");
                assert_eq!(rechecked.item(), report.name.as_str());
                assert_eq!(rechecked.envelope_blake3(), verified.envelope_blake3());
                assert!(
                    report.counterexample.is_none(),
                    "positive flow soundness proof `{}` must not carry a counterexample",
                    report.name.as_str()
                );
            }
        }

        assert_eq!(positive_count, 4);
        assert_eq!(control_count, 3);
        assert!(saw_const_disjoint, "missing ConstantDisjointSoundness report");
        assert!(saw_move_overlap, "missing MoveOverlapSoundness report");
        assert!(saw_nested_index, "missing NestedIndexEvalOrderSoundness report");
        assert!(saw_two_phase, "missing TwoPhaseBorrowSoundness report");
    }
}
