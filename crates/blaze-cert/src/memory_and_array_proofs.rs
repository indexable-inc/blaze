//! Bitvector + McCarthy Array Theory (`QF_ABV`) & slice bounds-check elimination proofs.
//!
//! This module builds an exact, decision-complete quantifier-free functional array theory
//! ([`ArrayTheory`]) directly on top of Blaze's native fixed-width bitvector CDCL+LRAT solver
//! ([`crate::bv_lrat`]):
//!
//! 1. **McCarthy Read-Over-Write Reduction:** every `select(store(A, i, v), j)` lowers to exact
//!    conditional multiplexing `ite(j == i, v, select(A, j))` with zero approximation across
//!    arbitrary index widths `1..=64` and element widths `1..=64`.
//! 2. **Ackermann Functional Congruence:** every symbolic read on an uninterpreted base array `A`
//!    at a distinct index term `idx` introduces a fresh element variable `v_k` and asserts
//!    `(idx == idx_j) -> (v_k == v_j)` against every prior read `(idx_j, v_j)` on `A`.
//! 3. **Proof-Carrying Code Sealing (Rule 74):** every positive theorem emits an independently
//!    TCB-checked LRAT proof sealed into a canonical `BLAZE-PCC-V1` envelope and audited into a
//!    [`VerifiedArtifact`]. A causal planted off-by-one control (`PlantedOobControl`) MUST be
//!    refuted with an exact `i == len` witness.
//!
//! Everything here is `#![no_std]`, `#![forbid(unsafe_code)]`, sans-IO, and explicitly allocated
//! via [`Alloc`].

use blaze_int::{idx, len32};
use blaze_own::cap::{String, Vec};
use blaze_own::{AString, AVec, Alloc, DropWith, LinearGuard, format_in};

use crate::report::format_counterexample;

use crate::guarded::{Guarded, format_scratch, guard};

use crate::bv_lrat::{
    BvBinOp, BvBuilder, BvCmp, BvCounterexample, BvId, BvOpts, BvVerdict, PredId, prove_bv,
};
use crate::pcc::{
    EffectManifest, VerifiedArtifact, seal_bitvec_lrat, serialize_envelope, verify_pcc_envelope,
};

// =================================================================================================
// Public Functional Array Theory (`QF_ABV` on `BvBuilder`)
// =================================================================================================

/// Handle to a functional bitvector array `Arr(idx_width -> elem_width)` inside [`ArrayTheory`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ArrId(pub u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ArrayNode {
    Base { base_id: u32, idx_width: u8, elem_width: u8 },
    Store { prev: ArrId, store_idx: BvId, store_val: BvId, idx_width: u8, elem_width: u8 },
}

struct BaseArray<'a> {
    name: Guarded<'a, String>,
    elem_width: u8,
    reads: Guarded<'a, Vec<(BvId, BvId)>>,
}

// Bind the element's allocator lifetime in the teardown callback as well.
type BaseArrays<'a> = LinearGuard<
    (Vec<BaseArray<'a>>, Alloc<'a>),
    for<'b> fn((Vec<BaseArray<'b>>, Alloc<'b>)),
>;

fn release_bases<'a>(#[blaze::consumes] (bases, alloc): (Vec<BaseArray<'a>>, Alloc<'a>)) {
    bases.drop_with(alloc);
}

/// Exact McCarthy functional array theory (`select` / `store`) with Ackermann congruence on top
/// of [`BvBuilder`].
///
/// Supports arbitrary index widths `1..=64` and element widths `1..=64`, producing decision-complete
/// `QF_ABV` bitvector problems backed by genuine LRAT proofs and counterexamples.
pub struct ArrayTheory<'a> {
    alloc: Alloc<'a>,
    bases: BaseArrays<'a>,
    nodes: Guarded<'a, Vec<ArrayNode>>,
    ackermann_axioms: u32,
}

impl<'a> ArrayTheory<'a> {
    /// Create a fresh functional array context backed by `alloc`.
    #[must_use]
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self {
            alloc,
            bases: LinearGuard::new(
                (Vec::new(), alloc),
                release_bases as for<'b> fn((Vec<BaseArray<'b>>, Alloc<'b>)),
            ),
            nodes: guard(Vec::new(), alloc),
            ackermann_axioms: 0,
        }
    }

    /// Introduce an uninterpreted base array `A_0 : bv<idx_width> -> bv<elem_width>`.
    pub fn fresh_array(&mut self, name: &str, idx_width: u8, elem_width: u8) -> ArrId {
        assert!(
            (1..=64).contains(&idx_width),
            "ArrayTheory::fresh_array: idx_width must be in 1..=64"
        );
        assert!(
            (1..=64).contains(&elem_width),
            "ArrayTheory::fresh_array: elem_width must be in 1..=64"
        );
        let base_id = count32(self.bases.0.len());
        let node_id = count32(self.nodes.0.len());
        with alloc = self.alloc {
            self.bases.0.push(BaseArray {
                name: guard(String::from_str(name), alloc),
                elem_width,
                reads: guard(Vec::new(), alloc),
            });
            self.nodes.0.push(ArrayNode::Base { base_id, idx_width, elem_width });
        }
        ArrId(node_id)
    }

    /// Return the updated functional array `store(arr, store_idx, store_val)`.
    pub fn store(&mut self, arr: ArrId, store_idx: BvId, store_val: BvId) -> ArrId {
        let (idx_width, elem_width) = self.widths(arr);
        let node_id = count32(self.nodes.0.len());
        with alloc = self.alloc {
            self.nodes.0.push(ArrayNode::Store { prev: arr, store_idx, store_val, idx_width, elem_width });
        }
        ArrId(node_id)
    }

    /// Lower `select(arr, query_idx)` to an exact bitvector term in `bv`:
    /// - For each enclosing `Store(prev, s_idx, s_val)`, emits
    ///   `bv_ite(query_idx == s_idx, s_val, select(prev, query_idx))`.
    /// - At the root `Base(base_id)`, reuses the read variable for an identical index term `BvId`
    ///   or introduces a fresh element variable `v_k` and adds Ackermann congruence
    ///   `(query_idx == idx_j) -> (v_k == v_j)` to `bv` for every prior read `(idx_j, v_j)`.
    pub fn select(&mut self, bv: &mut BvBuilder<'_>, arr: ArrId, query_idx: BvId) -> BvId {
        let mut layers = guard(Vec::new(), self.alloc);
        let mut cur = arr;
        let base_id = loop {
            match self.nodes.0[idx(cur.0)] {
                ArrayNode::Base { base_id, idx_width, .. } => {
                    assert_eq!(
                        bv.term_width(query_idx),
                        idx_width,
                        "ArrayTheory::select: query index width mismatch"
                    );
                    break base_id;
                }
                ArrayNode::Store { prev, store_idx, store_val, idx_width, elem_width } => {
                    assert_eq!(
                        bv.term_width(query_idx),
                        idx_width,
                        "ArrayTheory::select: query index width mismatch"
                    );
                    assert_eq!(
                        bv.term_width(store_idx),
                        idx_width,
                        "ArrayTheory::select: store index width mismatch"
                    );
                    assert_eq!(
                        bv.term_width(store_val),
                        elem_width,
                        "ArrayTheory::select: store element width mismatch"
                    );
                    with alloc = self.alloc {
                        layers.0.push((store_idx, store_val));
                    }
                    cur = prev;
                }
            }
        };

        let mut acc = self.select_base(bv, base_id, query_idx);
        let mut layer_i = layers.0.len();
        while layer_i > 0 {
            layer_i -= 1;
            let (store_idx, store_val) = layers.0[layer_i];
            let hit = bv.cmp(BvCmp::Eq, query_idx, store_idx);
            acc = bv.bv_ite(hit, store_val, acc);
        }
        acc
    }

    /// Return the index bitwidth (`1..=64`) of `arr`.
    #[must_use]
    pub fn idx_width(&self, arr: ArrId) -> u8 {
        self.widths(arr).0
    }

    /// Return the element bitwidth (`1..=64`) of `arr`.
    #[must_use]
    pub fn elem_width(&self, arr: ArrId) -> u8 {
        self.widths(arr).1
    }

    /// Total number of Ackermann functional-congruence axioms emitted so far.
    #[must_use]
    pub fn ackermann_axioms_emitted(&self) -> u32 {
        self.ackermann_axioms
    }

    fn widths(&self, arr: ArrId) -> (u8, u8) {
        match self.nodes.0[idx(arr.0)] {
            ArrayNode::Base { idx_width, elem_width, .. }
            | ArrayNode::Store { idx_width, elem_width, .. } => (idx_width, elem_width),
        }
    }

    fn select_base(&mut self, bv: &mut BvBuilder<'_>, base_id: u32, query_idx: BvId) -> BvId {
        let base_slot = idx(base_id);
        for &(prev_idx, prev_val) in self.bases.0[base_slot].reads.0.as_slice() {
            if prev_idx == query_idx {
                return prev_val;
            }
        }

        let prev_count = self.bases.0[base_slot].reads.0.len();
        let read_ordinal = count32(prev_count);
        let elem_width = self.bases.0[base_slot].elem_width;
        let var_name = format_scratch(
            self.alloc,
            format_args!("{}__read_{}", self.bases.0[base_slot].name.0.as_str(), read_ordinal),
        );
        let fresh_val = bv.add_bv_var(var_name.0.as_str(), elem_width);

        let mut j = 0usize;
        while j < prev_count {
            let (prev_idx, prev_val) = self.bases.0[base_slot].reads.0[j];
            let same_idx = bv.cmp(BvCmp::Eq, query_idx, prev_idx);
            let same_val = bv.cmp(BvCmp::Eq, fresh_val, prev_val);
            let ack = bv.pred_implies(same_idx, same_val);
            bv.add_assume(ack);
            self.ackermann_axioms += 1;
            j += 1;
        }

        with alloc = self.alloc {
            self.bases.0[base_slot].reads.0.push((query_idx, fresh_val));
        }
        fresh_val
    }
}

// =================================================================================================
// Public Report Types
// =================================================================================================

/// Category of a machine-checked memory/array theorem or planted out-of-bounds control.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemoryArrayKind {
    McCarthyReadOverWrite,
    SwapInvolutionWithAliasing,
    ZipExactBoundsElimination,
    FrameRegionSliceBounds,
    PlantedOobControl,
}

/// Outcome of verifying one `QF_ABV` memory/array theorem or planted OOB control.
#[derive(Debug)]
pub struct MemoryArrayReport<'a> {
    pub name: AString<'a>,
    pub kind: MemoryArrayKind,
    pub passed: bool,
    pub summary: AString<'a>,
    pub verified: Option<VerifiedArtifact<'a>>,
    pub pcc_wire: Option<AString<'a>>,
    pub counterexample: Option<AString<'a>>,
}

// =================================================================================================
// Internal Helpers
// =================================================================================================

#[inline]
fn count32(len: usize) -> u32 {
    match len32(len) {
        Ok(n) => n,
        Err(e) => e.stop(),
    }
}

const fn array_proof_opts() -> BvOpts {
    BvOpts { max_conflicts: 200_000, max_vars: 250_000, verify_fresh: true }
}

#[inline]
fn and_all(bv: &mut BvBuilder<'_>, preds: &[PredId]) -> PredId {
    if preds.is_empty() {
        return bv.pred_const(true);
    }
    let mut acc = preds[0];
    let mut i = 1usize;
    while i < preds.len() {
        let next = preds[i];
        acc = bv.pred_and(acc, next);
        i += 1;
    }
    acc
}

fn lookup_bv_value(ce: &BvCounterexample<'_>, name: &str) -> Option<u64> {
    for entry in ce.bv_values.as_slice() {
        if entry.0.as_str() == name {
            return Some(entry.2);
        }
    }
    None
}

fn failed_report<'a>(
    name: &str,
    kind: MemoryArrayKind,
    summary: AString<'a>,
    counterexample: Option<AString<'a>>,
    alloc: Alloc<'a>,
) -> MemoryArrayReport<'a> {
    MemoryArrayReport {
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
    kind: MemoryArrayKind,
    spec_bytes: &[u8],
    impl_bytes: &[u8],
    bv: &BvBuilder<'a>,
    opts: BvOpts,
    detail: &str,
    alloc: Alloc<'a>,
) -> MemoryArrayReport<'a> {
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

    MemoryArrayReport {
        name: AString::from_str_in(name, alloc),
        kind,
        passed: true,
        summary,
        verified: Some(verified),
        pcc_wire: Some(wire),
        counterexample: None,
    }
}

fn swap_array(
    arrs: &mut ArrayTheory<'_>,
    bv: &mut BvBuilder<'_>,
    arr: ArrId,
    i: BvId,
    j: BvId,
) -> ArrId {
    let vi = arrs.select(bv, arr, i);
    let vj = arrs.select(bv, arr, j);
    let after_i = arrs.store(arr, i, vj);
    arrs.store(after_i, j, vi)
}

// =================================================================================================
// 1. McCarthy Read-Over-Write & Overwrite Shadow Laws (64-bit)
// =================================================================================================

/// Proves all three McCarthy functional array axioms universally across all 64-bit indices
/// `i, j, k: u64`, all 64-bit values `v1, v2: u64`, and any uninterpreted base array `A`:
/// 1. `select(store(A, i, v1), i) == v1`
/// 2. `i != j -> select(store(A, i, v1), j) == select(A, j)`
/// 3. `select(store(store(A, i, v1), i, v2), k) == select(store(A, i, v2), k)`
pub fn prove_mccarthy_read_over_write<'a>(alloc: Alloc<'a>) -> MemoryArrayReport<'a> {
    const NAME: &str = "memory_and_array::mccarthy_read_over_write_u64";

    let mut bv = BvBuilder::new_in(alloc);
    let mut arrs = ArrayTheory::new_in(alloc);

    let a = arrs.fresh_array("A", 64, 64);
    let i = bv.add_bv_var("i", 64);
    let j = bv.add_bv_var("j", 64);
    let k = bv.add_bv_var("k", 64);
    let v1 = bv.add_bv_var("v1", 64);
    let v2 = bv.add_bv_var("v2", 64);

    let a_i_v1 = arrs.store(a, i, v1);
    let a_i_v1_v2 = arrs.store(a_i_v1, i, v2);
    let a_i_v2 = arrs.store(a, i, v2);

    // Law 1: select(store(A, i, v1), i) == v1
    let sel_same = arrs.select(&mut bv, a_i_v1, i);
    let law1 = bv.cmp(BvCmp::Eq, sel_same, v1);

    // Law 2: i != j -> select(store(A, i, v1), j) == select(A, j)
    let i_ne_j = bv.cmp(BvCmp::Ne, i, j);
    let sel_other = arrs.select(&mut bv, a_i_v1, j);
    let sel_base_j = arrs.select(&mut bv, a, j);
    let other_eq = bv.cmp(BvCmp::Eq, sel_other, sel_base_j);
    let law2 = bv.pred_implies(i_ne_j, other_eq);

    // Law 3: overwrite shadow law:
    // select(store(store(A, i, v1), i, v2), k) == select(store(A, i, v2), k)
    let sel_shadow_lhs = arrs.select(&mut bv, a_i_v1_v2, k);
    let sel_shadow_rhs = arrs.select(&mut bv, a_i_v2, k);
    let law3 = bv.cmp(BvCmp::Eq, sel_shadow_lhs, sel_shadow_rhs);

    let goal = and_all(&mut bv, &[law1, law2, law3]);
    bv.set_goal(goal);

    let detail = format_scratch(
        alloc,
        format_args!(
            "64-bit McCarthy read-over-write + overwrite-shadow laws ({} Ackermann axioms)",
            arrs.ackermann_axioms_emitted(),
        ),
    );
    seal_and_audit_bv_proof(
        NAME,
        MemoryArrayKind::McCarthyReadOverWrite,
        b"qf_abv:u64:row_same/\\row_diff/\\overwrite_shadow",
        b"ArrayTheory::select+store(McCarthy+Ackermann)",
        &bv,
        array_proof_opts(),
        detail.0.as_str(),
        alloc,
    )
}

// =================================================================================================
// 2. Swap Involution with Aliasing (`i == j` included) (32-bit)
// =================================================================================================

/// Proves universally across all 32-bit indices `i, j, k: u32` (including the aliasing case
/// `i == j`) and all 32-bit array contents `A` that swapping twice is the identity:
/// `select(swap(swap(A, i, j), i, j), k) == select(A, k)`.
pub fn prove_swap_involution_with_aliasing<'a>(alloc: Alloc<'a>) -> MemoryArrayReport<'a> {
    const NAME: &str = "memory_and_array::swap_involution_with_aliasing_u32";

    let mut bv = BvBuilder::new_in(alloc);
    let mut arrs = ArrayTheory::new_in(alloc);

    let a = arrs.fresh_array("A", 32, 32);
    let i = bv.add_bv_var("i", 32);
    let j = bv.add_bv_var("j", 32);
    let k = bv.add_bv_var("k", 32);

    let swapped_once = swap_array(&mut arrs, &mut bv, a, i, j);
    let swapped_twice = swap_array(&mut arrs, &mut bv, swapped_once, i, j);

    let lhs = arrs.select(&mut bv, swapped_twice, k);
    let rhs = arrs.select(&mut bv, a, k);
    let goal = bv.cmp(BvCmp::Eq, lhs, rhs);
    bv.set_goal(goal);

    let detail = format_scratch(
        alloc,
        format_args!(
            "32-bit swap(swap(A, i, j), i, j)[k] == A[k] including i == j aliasing ({} Ackermann axioms)",
            arrs.ackermann_axioms_emitted(),
        ),
    );
    seal_and_audit_bv_proof(
        NAME,
        MemoryArrayKind::SwapInvolutionWithAliasing,
        b"qf_abv:u32:forall A,i,j,k. select(swap(swap(A,i,j),i,j),k)==select(A,k)",
        b"swap(A,i,j)=store(store(A,i,select(A,j)),j,select(A,i))",
        &bv,
        array_proof_opts(),
        detail.0.as_str(),
        alloc,
    )
}

// =================================================================================================
// 3. `zip_exact(a, b)` Lockstep Bounds-Check Elimination (64-bit)
// =================================================================================================

/// Models Blaze's `zip_exact(a, b)` lockstep slice invariant:
/// given `a_len == b_len` (`u64`) and loop induction variable `i <u a_len`, proves:
/// - `i <u a_len`
/// - `i <u b_len`
/// - `i + 1 >u i` (zero unsigned wraparound on loop increment)
/// - `i + 1 <=u a_len`
/// - after `out1 = store(out, i, select(a, i) ^ select(b, i))`,
///   `select(out1, i) == select(a, i) ^ select(b, i)`
pub fn prove_zip_exact_bounds_elimination<'a>(alloc: Alloc<'a>) -> MemoryArrayReport<'a> {
    const NAME: &str = "memory_and_array::zip_exact_bounds_elimination_u64";

    let mut bv = BvBuilder::new_in(alloc);
    let mut arrs = ArrayTheory::new_in(alloc);

    let a_len = bv.add_bv_var("a_len", 64);
    let b_len = bv.add_bv_var("b_len", 64);
    let i = bv.add_bv_var("i", 64);
    let one = bv.bv_const(1, 64);

    let a = arrs.fresh_array("a", 64, 64);
    let b = arrs.fresh_array("b", 64, 64);
    let out = arrs.fresh_array("out", 64, 64);

    // Preconditions: `a_len == b_len` and `i <u a_len`.
    let same_len = bv.cmp(BvCmp::Eq, a_len, b_len);
    let i_lt_a = bv.cmp(BvCmp::Ult, i, a_len);
    bv.add_assume(same_len);
    bv.add_assume(i_lt_a);

    // Proof obligations:
    // 1. Both slice accesses are in bounds (`i <u a_len` and `i <u b_len`).
    let i_lt_b = bv.cmp(BvCmp::Ult, i, b_len);
    // 2. Induction step `i + 1` does not wrap and stays `<=u a_len`.
    let i_next = bv.bv_bin(BvBinOp::Add, i, one);
    let no_wrap = bv.cmp(BvCmp::Ugt, i_next, i);
    let next_le_a = bv.cmp(BvCmp::Ule, i_next, a_len);
    // 3. Functional store/select coherence for `out[i] = a[i] ^ b[i]`.
    let ai = arrs.select(&mut bv, a, i);
    let bi = arrs.select(&mut bv, b, i);
    let xored = bv.bv_bin(BvBinOp::BitXor, ai, bi);
    let out1 = arrs.store(out, i, xored);
    let out_i = arrs.select(&mut bv, out1, i);
    let elem_eq = bv.cmp(BvCmp::Eq, out_i, xored);

    let goal = and_all(&mut bv, &[i_lt_a, i_lt_b, no_wrap, next_le_a, elem_eq]);
    bv.set_goal(goal);

    seal_and_audit_bv_proof(
        NAME,
        MemoryArrayKind::ZipExactBoundsElimination,
        b"qf_abv:u64:zip_exact(a_len==b_len/\\i<a_len)=>i<a_len/\\i<b_len/\\i+1>i/\\i+1<=a_len/\\out'[i]==a[i]^b[i]",
        b"zip_exact_lockstep_xor_kernel_u64",
        &bv,
        array_proof_opts(),
        "64-bit zip_exact lockstep bounds-check elimination + XOR store coherence",
        alloc,
    )
}

// =================================================================================================
// 4. `Frame` Bump-Allocator Subslice Carving Bounds (64-bit)
// =================================================================================================

/// Models Blaze's `Frame` bump-allocator subslice carving across all 64-bit offsets/capacities:
/// given `base <=u start <=u end <=u cap` and `offset <u (end - start)`, proves:
/// - `start + offset >=u start` (zero unsigned overflow)
/// - `start + offset >=u base`
/// - `start + offset <u end`
/// - `start + offset <u cap`
pub fn prove_frame_slice_subslice_bounds<'a>(alloc: Alloc<'a>) -> MemoryArrayReport<'a> {
    const NAME: &str = "memory_and_array::frame_region_subslice_bounds_u64";

    let mut bv = BvBuilder::new_in(alloc);

    let start = bv.add_bv_var("start", 64);
    let end = bv.add_bv_var("end", 64);
    let offset = bv.add_bv_var("offset", 64);
    let base = bv.add_bv_var("base", 64);
    let cap = bv.add_bv_var("cap", 64);

    // Preconditions: `base <=u start <=u end <=u cap` and `offset <u end - start`.
    let base_le_start = bv.cmp(BvCmp::Ule, base, start);
    let start_le_end = bv.cmp(BvCmp::Ule, start, end);
    let end_le_cap = bv.cmp(BvCmp::Ule, end, cap);
    let sub_len = bv.bv_bin(BvBinOp::Sub, end, start);
    let off_lt_sub = bv.cmp(BvCmp::Ult, offset, sub_len);

    bv.add_assume(base_le_start);
    bv.add_assume(start_le_end);
    bv.add_assume(end_le_cap);
    bv.add_assume(off_lt_sub);

    // Proof obligations: `addr = start + offset` never overflows and stays within `[base, end)` and `< cap`.
    let addr = bv.bv_bin(BvBinOp::Add, start, offset);
    let ge_start = bv.cmp(BvCmp::Uge, addr, start);
    let ge_base = bv.cmp(BvCmp::Uge, addr, base);
    let lt_end = bv.cmp(BvCmp::Ult, addr, end);
    let lt_cap = bv.cmp(BvCmp::Ult, addr, cap);

    let goal = and_all(&mut bv, &[ge_start, ge_base, lt_end, lt_cap]);
    bv.set_goal(goal);

    seal_and_audit_bv_proof(
        NAME,
        MemoryArrayKind::FrameRegionSliceBounds,
        b"bv64:base<=start<=end<=cap/\\offset<end-start=>start+offset>=start/\\start+offset>=base/\\start+offset<end/\\start+offset<cap",
        b"Frame::subslice_index_bounds_elimination_u64",
        &bv,
        array_proof_opts(),
        "64-bit Frame subslice carving overflow-free & bounds-check-free indexing",
        alloc,
    )
}

// =================================================================================================
// 5. Causal Planted Out-of-Bounds Control (Off-By-One `i <= len`)
// =================================================================================================

/// Causal planted-bug control: assumes the off-by-one guard `i <=u len` (with `len > 0`) instead
/// of `i <u len` and attempts to prove `i <u len`. MUST be refuted with an exact `i == len`
/// counterexample.
pub fn verify_planted_oob_control<'a>(alloc: Alloc<'a>) -> MemoryArrayReport<'a> {
    const NAME: &str = "memory_and_array::planted_oob_off_by_one_u64";

    let mut bv = BvBuilder::new_in(alloc);

    let len = bv.add_bv_var("len", 64);
    let i = bv.add_bv_var("i", 64);
    let zero = bv.bv_const(0, 64);

    let len_pos = bv.cmp(BvCmp::Ugt, len, zero);
    let off_by_one = bv.cmp(BvCmp::Ule, i, len);
    bv.add_assume(len_pos);
    bv.add_assume(off_by_one);

    let in_bounds = bv.cmp(BvCmp::Ult, i, len);
    bv.set_goal(in_bounds);

    match prove_bv(&bv, BvOpts::default_fast(), alloc) {
        BvVerdict::Refuted(ce) => {
            let ce_str = format_counterexample(&ce, alloc);
            let len_val = lookup_bv_value(&ce, "len");
            let i_val = lookup_bv_value(&ce, "i");
            match (len_val, i_val) {
                (Some(lv), Some(iv)) if lv > 0 && iv == lv => MemoryArrayReport {
                    name: AString::from_str_in(NAME, alloc),
                    kind: MemoryArrayKind::PlantedOobControl,
                    passed: true,
                    summary: format_in!(
                        alloc,
                        "refuted planted off-by-one `i <= len` guard with exact boundary witness i == len == {lv} ({})",
                        ce_str.as_str()
                    ),
                    verified: None,
                    pcc_wire: None,
                    counterexample: Some(ce_str),
                },
                _ => failed_report(
                    NAME,
                    MemoryArrayKind::PlantedOobControl,
                    format_in!(
                        alloc,
                        "planted OOB counterexample did not satisfy len > 0 && i == len: {}",
                        ce_str.as_str()
                    ),
                    Some(ce_str),
                    alloc,
                ),
            }
        }
        BvVerdict::Proved(_) => failed_report(
            NAME,
            MemoryArrayKind::PlantedOobControl,
            format_in!(alloc, "SOUNDNESS ERROR: planted off-by-one `i <= len` was erroneously proved"),
            None,
            alloc,
        ),
        BvVerdict::BudgetExceeded { conflicts } => failed_report(
            NAME,
            MemoryArrayKind::PlantedOobControl,
            format_in!(alloc, "planted OOB control exceeded budget ({conflicts} conflicts)"),
            None,
            alloc,
        ),
        BvVerdict::Refused { reason } => {
            failed_report(NAME, MemoryArrayKind::PlantedOobControl, reason, None, alloc)
        }
    }
}

// =================================================================================================
// Full Memory & Array Proof Suite
// =================================================================================================

/// Execute all 4 `QF_ABV` memory/array proofs and the planted out-of-bounds off-by-one control,
/// returning a structured [`MemoryArrayReport`] for each item.
pub fn verify_memory_and_array_suite<'a>(alloc: Alloc<'a>) -> AVec<'a, MemoryArrayReport<'a>> {
    let mut reports = AVec::with_capacity_in(5, alloc);
    reports.push(prove_mccarthy_read_over_write(alloc));
    reports.push(prove_swap_involution_with_aliasing(alloc));
    reports.push(prove_zip_exact_bounds_elimination(alloc));
    reports.push(prove_frame_slice_subslice_bounds(alloc));
    reports.push(verify_planted_oob_control(alloc));
    reports
}

// =================================================================================================
// Unit Tests
// =================================================================================================

#[cfg(test)]
mod tests {
    use blaze_own::Alloc;

    use crate::bv_lrat::{BvBuilder, BvCmp, BvOpts, BvVerdict, prove_bv};
    use crate::memory_and_array_proofs::{
        ArrayTheory, MemoryArrayKind, verify_memory_and_array_suite,
    };
    use crate::pcc::{EffectManifest, verify_pcc_wire};

    fn test_alloc() -> Alloc<'static> {
        blaze_own::testing::heap().alloc()
    }

    #[test]
    fn memory_and_array_suite_all_proofs_and_control_pass() {
        let alloc = test_alloc();
        let reports = verify_memory_and_array_suite(alloc);
        assert_eq!(reports.len(), 5, "expected 4 QF_ABV positive proofs + 1 planted OOB control");

        let manifest = EffectManifest::pure_total();
        let mut positive_count = 0usize;
        let mut control_count = 0usize;

        for report in reports.as_slice() {
            assert!(
                report.passed,
                "memory/array proof `{}` failed: {}",
                report.name.as_str(),
                report.summary.as_str()
            );

            if report.kind == MemoryArrayKind::PlantedOobControl {
                control_count += 1;
                assert!(
                    report.counterexample.is_some(),
                    "planted OOB control `{}` must produce a concrete i == len counterexample",
                    report.name.as_str()
                );
                assert!(
                    report.verified.is_none(),
                    "planted OOB control `{}` must not mint a VerifiedArtifact",
                    report.name.as_str()
                );
                assert!(
                    report.pcc_wire.is_none(),
                    "planted OOB control `{}` must not emit a BLAZE-PCC-V1 wire envelope",
                    report.name.as_str()
                );
            } else {
                positive_count += 1;
                let verified = report
                    .verified
                    .as_ref()
                    .expect("positive QF_ABV proof must mint a VerifiedArtifact");
                assert_eq!(verified.item(), report.name.as_str());
                assert!(
                    verified.checked_steps() >= 1,
                    "positive QF_ABV proof `{}` must record verified LRAT steps",
                    report.name.as_str()
                );
                let wire = report
                    .pcc_wire
                    .as_ref()
                    .expect("positive QF_ABV proof must carry a BLAZE-PCC-V1 wire envelope");
                let rechecked = verify_pcc_wire(wire.as_str(), &manifest, alloc)
                    .expect("BLAZE-PCC-V1 wire envelope must pass fresh zero-trust audit");
                assert_eq!(rechecked.item(), report.name.as_str());
                assert_eq!(rechecked.envelope_blake3(), verified.envelope_blake3());
                assert!(
                    report.counterexample.is_none(),
                    "positive QF_ABV proof `{}` must not carry a counterexample",
                    report.name.as_str()
                );
            }
        }

        assert_eq!(positive_count, 4);
        assert_eq!(control_count, 1);
    }

    #[test]
    fn array_theory_ackermann_congruence_and_non_aliasing_refutation() {
        let alloc = test_alloc();

        // 1. Mixed-width (16-bit index -> 8-bit element) Ackermann functional congruence:
        //    `i == j -> select(A, i) == select(A, j)` MUST be proved.
        {
            let mut bv = BvBuilder::new_in(alloc);
            let mut arrs = ArrayTheory::new_in(alloc);
            let a = arrs.fresh_array("bytes", 16, 8);
            assert_eq!(arrs.idx_width(a), 16);
            assert_eq!(arrs.elem_width(a), 8);

            let i = bv.add_bv_var("i", 16);
            let j = bv.add_bv_var("j", 16);
            let ai = arrs.select(&mut bv, a, i);
            let aj = arrs.select(&mut bv, a, j);
            assert_eq!(arrs.ackermann_axioms_emitted(), 1);

            let idx_eq = bv.cmp(BvCmp::Eq, i, j);
            let val_eq = bv.cmp(BvCmp::Eq, ai, aj);
            let goal = bv.pred_implies(idx_eq, val_eq);
            bv.set_goal(goal);

            match prove_bv(&bv, BvOpts::default_fast(), alloc) {
                BvVerdict::Proved(cert) => assert!(cert.fresh_verified),
                other => panic!("expected Ackermann congruence proved, got {other:?}"),
            }
        }

        // 2. False read-over-write claim without `i == j`:
        //    `select(store(A, i, v), j) == v` MUST be refuted with `i != j`.
        {
            let mut bv = BvBuilder::new_in(alloc);
            let mut arrs = ArrayTheory::new_in(alloc);
            let a = arrs.fresh_array("bytes", 16, 8);

            let i = bv.add_bv_var("i", 16);
            let j = bv.add_bv_var("j", 16);
            let v = bv.add_bv_var("v", 8);
            let a1 = arrs.store(a, i, v);
            let sel = arrs.select(&mut bv, a1, j);
            let goal = bv.cmp(BvCmp::Eq, sel, v);
            bv.set_goal(goal);

            match prove_bv(&bv, BvOpts::default_fast(), alloc) {
                BvVerdict::Refuted(ce) => {
                    let mut i_val = None;
                    let mut j_val = None;
                    for entry in ce.bv_values.as_slice() {
                        if entry.0.as_str() == "i" {
                            i_val = Some(entry.2);
                        } else if entry.0.as_str() == "j" {
                            j_val = Some(entry.2);
                        }
                    }
                    assert_ne!(i_val, j_val, "refutation witness must separate i and j");
                }
                other => panic!("expected unguarded read-over-write refuted, got {other:?}"),
            }
        }
    }
}
