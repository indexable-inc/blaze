//! Inner-Loop & Straight-Line SLP CPU Auto-Vectorizer (`NEON` 128-bit & `AVX2` 256-bit)
//! on Stage B AIR/LIR.
//!
//! Features:
//! - Presburger loop-carried dependence proofs for each vector group.
//! - Countable inner-loop auto-vectorization for contiguous stride-1 loads/stores, elementwise
//!   integer/float/bitwise ops, and horizontal reductions (`+`, `*`, `min`, `max`, `&`, `|`, `^`)
//!   with overflow-free vector trip bounds, minimal runtime alias checks only when pointers may
//!   overlap, and clean scalar tail epilogues.
//! - Straight-line SLP packing for isomorphic chains (`4× i32/f32`, `2× i64/f64` on NEON;
//!   `8×/4× i32/f32`, `4×/2× i64/f64` on AVX2).
#![blaze::sans_io]

use blaze_lir::cfg::CfgAnalysis;
use blaze_lir::func::BlockKind;
use blaze_lir::{Block, Flags, Func, IntCond, Op, Scalar, Ty, Value, View, verify_in};
use blaze_own::cap::Vec;
use blaze_own::Alloc;
use blaze_tier::Arch;

use crate::polyhedral::{self, AffineExpr, LoopDomain};

use super::{
    FixupSite, FuncWriter, NONE_U32, StageBOptError, const_int_of, guard_vec, sign_extend, width_mask,
};

/// Target CPU SIMD register width for Stage B auto-vectorization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetSimdWidth {
    /// AArch64 NEON / x86-64 SSE: 128-bit vectors (`4× i32/f32`, `2× i64/f64`).
    Neon128,
    /// x86-64 AVX2: 256-bit vectors (`8× i32/f32`, `4× i64/f64`).
    Avx2_256,
}

impl TargetSimdWidth {
    #[inline]
    pub const fn for_arch(arch: Arch) -> Self {
        match arch {
            Arch::X86_64 => Self::Avx2_256,
            _ => Self::Neon128,
        }
    }

    #[inline]
    pub const fn bits(self) -> u32 {
        match self {
            Self::Neon128 => 128,
            Self::Avx2_256 => 256,
        }
    }

    /// Lane count for scalar element type `elem` (`2`, `4`, or `8`), or `None` if unsupported.
    #[inline]
    pub const fn lanes_for(self, elem: Scalar) -> Option<u32> {
        let elem_bits = match elem {
            Scalar::I32 | Scalar::F32 => 32,
            Scalar::I64 | Scalar::F64 => 64,
            _ => return None,
        };
        let lanes = self.bits() / elem_bits;
        if lanes >= 2 && lanes.is_power_of_two() { Some(lanes) } else { None }
    }
}

/// Deterministic O(N) caps for [`vectorize_stage_b`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AutovecFuel {
    pub max_loops_per_func: u32,
    pub max_body_insts: usize,
    pub max_slp_packs_per_block: u32,
}

impl Default for AutovecFuel {
    fn default() -> Self {
        Self { max_loops_per_func: 32, max_body_insts: 96, max_slp_packs_per_block: 16 }
    }
}

/// Telemetry counters returned by [`vectorize_stage_b`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct AutovecStats {
    pub autovec_loops_vectorized: u32,
    pub autovec_slp_packs: u32,
}

/// Output of [`vectorize_stage_b`].
pub struct AutovecOutput<'a> {
    pub func: Func<Alloc<'a>>,
    pub stats: AutovecStats,
    pub changed: bool,
}

/// Zero-cost strategy trait for DST planted-bug controls (Rule 78).
pub(crate) trait AutovecPlantPolicy {
    /// When `true` (test-only control), intentionally ignores loop-carried RAW dependence.
    #[cfg(test)]
    const PLANT_IGNORE_RAW_DEPENDENCE: bool;
}

/// Production policy: zero planted bugs.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct NoAutovecPlant;

impl AutovecPlantPolicy for NoAutovecPlant {
    #[cfg(test)]
    const PLANT_IGNORE_RAW_DEPENDENCE: bool = false;
}

/// Test-only planted-bug control: vectorizes loops despite true loop-carried RAW dependence.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct IgnoreRawDependencePlant;

#[cfg(test)]
impl AutovecPlantPolicy for IgnoreRawDependencePlant {
    const PLANT_IGNORE_RAW_DEPENDENCE: bool = true;
}

// ---------------------------------------------------------------------------
// Loop dependence and pointer provenance
// ---------------------------------------------------------------------------

/// Provenance class of a loop memory base pointer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BasePtrKind {
    /// Stack slot `Op::SlotAddr(slot_id)`: provably disjoint from other slots and caller params.
    Slot(u32),
    /// Entry block parameter pointer `Op::Param` at index `param_idx`.
    Param(u32),
    /// Unclassified pointer base (may alias arbitrarily).
    Other,
}

/// Affine memory access `base_ptr + iv * stride_bytes + const_offset` inside a countable loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AffineAccess {
    pub inst: u32,
    pub base_ptr: u32,
    pub base_kind: BasePtrKind,
    pub is_write: bool,
    pub elem_ty: Ty,
    pub stride_bytes: i64,
    pub const_offset: i64,
}

/// Result of loop-carried dependence analysis for vectorization width `vector_factor`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DependenceVerdict {
    /// Provably zero loop-carried backward dependence across `vector_factor` lanes.
    Independent,
    /// Safe if runtime alias check proves `(lhs_base, rhs_base)` do not overlap over the loop span.
    NeedsRuntimeAliasCheck { lhs_base: u32, rhs_base: u32 },
    /// True loop-carried dependence (e.g. `a[i] = a[i - 1] + 1`) or unanalyzable alias.
    Dependent { distance: Option<i64> },
}

/// Proves memory independence within a vector group or requests a runtime alias check.
pub trait LoopDependenceOracle {
    fn analyze_loop_dependence(
        &self,
        accesses: &[AffineAccess],
        vector_factor: u32,
        known_trip_count: Option<u64>,
        ptr_bits: u32,
    ) -> DependenceVerdict using alloc: Alloc<'_>;
}

/// Models uniform contiguous accesses in F3's integer affine domains.
#[derive(Clone, Copy, Debug, Default)]
pub struct PresburgerDependenceOracle;

impl LoopDependenceOracle for PresburgerDependenceOracle {
    fn analyze_loop_dependence(
        &self,
        accesses: &[AffineAccess],
        vector_factor: u32,
        known_trip_count: Option<u64>,
        ptr_bits: u32,
    ) -> DependenceVerdict using alloc: Alloc<'_> {
        let dependent = DependenceVerdict::Dependent { distance: None };
        let Some(first) = accesses.first() else {
            return DependenceVerdict::Independent;
        };
        let stride = first.stride_bytes;
        if !matches!(ptr_bits, 32 | 64)
            || !is_vectorizable_elem_ty(first.elem_ty)
            || stride != i64::from(first.elem_ty.bits(ptr_bits) / 8)
            || i128::from(stride) * i128::from(vector_factor) >= (1i128 << (ptr_bits - 1))
            || accesses.iter().any(|a| a.stride_bytes != stride || a.elem_ty != first.elem_ty)
        {
            return dependent;
        }
        let lanes = known_trip_count.map_or(u64::from(vector_factor), |trip| {
            trip.min(u64::from(vector_factor))
        });
        if lanes < 2 {
            return DependenceVerdict::Independent;
        }
        let Ok(mut domain) = LoopDomain::new(1, 0) else {
            return dependent;
        };
        if domain.add_rect_bound(0, 0, lanes as i64).is_err() {
            return dependent;
        }

        let mut alias_pair: Option<(u32, u32)> = None;

        for i in 0..accesses.len() {
            let a = accesses[i];
            for j in (i + 1)..accesses.len() {
                let b = accesses[j];
                if !a.is_write && !b.is_write {
                    continue;
                }
                let same_base = a.base_ptr == b.base_ptr
                    || matches!(
                        (a.base_kind, b.base_kind),
                        (BasePtrKind::Slot(s1), BasePtrKind::Slot(s2)) if s1 == s2
                    );
                if same_base {
                    // The common group start cancels because the strides match. Normalize the
                    // relative address modulo the pointer width. The group span was bounded
                    // below half the address space, so only this signed representative can collide.
                    let delta = sign_extend(
                        b.const_offset.wrapping_sub(a.const_offset) as u128,
                        ptr_bits,
                    ) as i64;
                    let cell = delta.div_euclid(stride);
                    let last_cell = cell + i64::from(delta.rem_euclid(stride) != 0);
                    // A stride-sized access intersects at most two cells of a's byte grid.
                    // Prove each separately so two pieces of b do not look like distinct writes.
                    for shift in cell..=last_cell {
                        let at = AffineExpr::var(0);
                        let mut shifted = at;
                        shifted.constant = shift;
                        let modeled = [
                            if a.is_write {
                                polyhedral::AffineAccess::write_1d(0, at)
                            } else {
                                polyhedral::AffineAccess::read_1d(0, at)
                            },
                            if b.is_write {
                                polyhedral::AffineAccess::write_1d(0, shifted)
                            } else {
                                polyhedral::AffineAccess::read_1d(0, shifted)
                            },
                        ];
                        if !polyhedral::prove_loop_independence(&domain, &modeled)
                            .is_ok_and(|proof| proof.can_vectorize(0))
                        {
                            return dependent;
                        }
                    }
                    continue;
                }

                // Different base pointers.
                match (a.base_kind, b.base_kind) {
                    // Distinct local stack slots never alias each other or caller param pointers.
                    (BasePtrKind::Slot(_), BasePtrKind::Slot(_))
                    | (BasePtrKind::Slot(_), BasePtrKind::Param(_))
                    | (BasePtrKind::Param(_), BasePtrKind::Slot(_)) => {}
                    // Distinct caller pointer parameters may alias at runtime unless checked.
                    (BasePtrKind::Param(_), BasePtrKind::Param(_)) => {
                        if alias_pair.is_none() {
                            alias_pair = Some((a.base_ptr, b.base_ptr));
                        }
                    }
                    _ => return dependent,
                }
            }
        }

        match alias_pair {
            Some((lhs_base, rhs_base)) => {
                DependenceVerdict::NeedsRuntimeAliasCheck { lhs_base, rhs_base }
            }
            None => DependenceVerdict::Independent,
        }
    }
}

// ---------------------------------------------------------------------------
// Affine Address & Reduction Recognition Helpers
// ---------------------------------------------------------------------------

#[inline]
fn classify_base_ptr(view: View<'_>, ptr: u32) -> BasePtrKind {
    match view.op(ptr as usize) {
        Op::SlotAddr => BasePtrKind::Slot(view.data[ptr as usize]),
        Op::Param => {
            let entry_params = view.params(Block(0));
            if (ptr as usize) >= entry_params.start && (ptr as usize) < entry_params.end {
                BasePtrKind::Param(ptr - entry_params.start as u32)
            } else {
                BasePtrKind::Other
            }
        }
        _ => BasePtrKind::Other,
    }
}

/// Decomposes a pointer-width integer index expression into `(scale_on_iv, const_offset)`
/// relative to `iv`.
///
/// Soundness against narrower-width modular wraparound:
/// - All arithmetic (`Add`, `Sub`, `Mul`, `Shl`) MUST execute at `ptr_bits` width so modular
///   wrapping is exact in `Z / 2^ptr_bits Z` (never wrapping inside a narrower `i32` before
///   zero/sign extension, which would break contiguity across `2^32`).
/// - `Zext(iv)` is accepted ONLY directly on `iv` in an unsigned (`Ult`) loop (where `iv`
///   never wraps mod `2^w`), and `Sext(iv)` ONLY directly on `iv` in a signed (`Slt`) loop
///   (where `iv` never wraps across the sign boundary).
fn decompose_affine_index(
    view: View<'_>,
    val: u32,
    iv: u32,
    is_signed_cmp: bool,
    depth: u32,
) -> Option<(i64, i64)> {
    let ptr_bits = view.head.ptr_bits;
    let ty = view.ty(Value(val));
    let width = ty.bits(ptr_bits);
    if val == iv {
        return (width == ptr_bits).then_some((1, 0));
    }
    if depth == 0 {
        return None;
    }
    if let Some((c, w)) = const_int_of(view, val as usize) {
        let s = super::sign_extend(c, w);
        return i64::try_from(s).ok().map(|v| (0, v));
    }
    let op = view.op(val as usize);
    let mut o = view.operands(val as usize);
    match op {
        Op::Zext => {
            let inner = o.value().0;
            (width == ptr_bits && inner == iv && !is_signed_cmp).then_some((1, 0))
        }
        Op::Sext => {
            let inner = o.value().0;
            (width == ptr_bits && inner == iv && is_signed_cmp).then_some((1, 0))
        }
        Op::Add => {
            if width != ptr_bits {
                return None;
            }
            let (s1, c1) = decompose_affine_index(view, o.value().0, iv, is_signed_cmp, depth - 1)?;
            let (s2, c2) = decompose_affine_index(view, o.value().0, iv, is_signed_cmp, depth - 1)?;
            Some((s1.checked_add(s2)?, c1.checked_add(c2)?))
        }
        Op::Sub => {
            if width != ptr_bits {
                return None;
            }
            let (s1, c1) = decompose_affine_index(view, o.value().0, iv, is_signed_cmp, depth - 1)?;
            let (s2, c2) = decompose_affine_index(view, o.value().0, iv, is_signed_cmp, depth - 1)?;
            Some((s1.checked_sub(s2)?, c1.checked_sub(c2)?))
        }
        Op::Mul => {
            if width != ptr_bits {
                return None;
            }
            let (s1, c1) = decompose_affine_index(view, o.value().0, iv, is_signed_cmp, depth - 1)?;
            let (s2, c2) = decompose_affine_index(view, o.value().0, iv, is_signed_cmp, depth - 1)?;
            if s1 == 0 {
                Some((s2.checked_mul(c1)?, c2.checked_mul(c1)?))
            } else if s2 == 0 {
                Some((s1.checked_mul(c2)?, c1.checked_mul(c2)?))
            } else {
                None
            }
        }
        Op::Shl => {
            if width != ptr_bits {
                return None;
            }
            let (s1, c1) = decompose_affine_index(view, o.value().0, iv, is_signed_cmp, depth - 1)?;
            let (s2, c2) = decompose_affine_index(view, o.value().0, iv, is_signed_cmp, depth - 1)?;
            if s2 == 0 && c2 >= 0 && (c2 as u32) < width && c2 < 62 {
                let factor = 1i64 << (c2 as u32);
                Some((s1.checked_mul(factor)?, c1.checked_mul(factor)?))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Decomposes a pointer expression `ptr` + `mem_offset` into `(base_ptr, stride_bytes, const_offset)`
/// where `base_ptr` is loop-invariant (outside `body_block`).
fn decompose_affine_ptr(
    view: View<'_>,
    ptr: u32,
    mem_offset: i32,
    iv: u32,
    is_signed_cmp: bool,
    body_range: core::ops::Range<usize>,
) -> Option<(u32, i64, i64)> {
    let mut cur = ptr;
    let mut stride = 0i64;
    let mut offset = i64::from(mem_offset);

    for _ in 0..8 {
        if !body_range.contains(&(cur as usize)) {
            return Some((cur, stride, offset));
        }
        if view.op(cur as usize) == Op::PtrAdd {
            let mut o = view.operands(cur as usize);
            let base = o.value().0;
            let idx = o.value().0;
            let (s, c) = decompose_affine_index(view, idx, iv, is_signed_cmp, 6)?;
            stride = stride.checked_add(s)?;
            offset = offset.checked_add(c)?;
            cur = base;
        } else {
            return None;
        }
    }
    None
}

#[inline]
const fn is_vectorizable_elem_ty(ty: Ty) -> bool {
    ty.0 == Ty::I32.0 || ty.0 == Ty::I64.0 || ty.0 == Ty::F32.0 || ty.0 == Ty::F64.0
}

#[inline]
const fn is_vectorizable_binop(op: Op, elem_ty: Ty) -> bool {
    if elem_ty.is_int() {
        matches!(
            op,
            Op::Add
                | Op::Sub
                | Op::Mul
                | Op::And
                | Op::Or
                | Op::Xor
                | Op::Smin
                | Op::Smax
                | Op::Umin
                | Op::Umax
        )
    } else if elem_ty.is_float() {
        matches!(op, Op::Fadd | Op::Fsub | Op::Fmul | Op::FminNum | Op::FmaxNum)
    } else {
        false
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ReductionInfo {
    /// Instruction index of the accumulator block param in `header`.
    acc_param: u32,
    /// Instruction index of the reduction update `red_op(acc_param, rhs)` in `body`.
    update_inst: u32,
    /// Reduction binary op (`Add`, `Mul`, `And`, `Or`, `Xor`, `Smin`, `Smax`, `Umin`, `Umax`,
    /// or `Fadd`/`Fmul` with `Flags::REASSOC | Flags::NSZ`).
    op: Op,
    flags: Flags,
    elem_ty: Ty,
    /// Incoming initial accumulator value from preheader.
    init_val: u32,
}

impl ReductionInfo {
    fn reduce_op(self) -> Op {
        match self.op {
            Op::Add => Op::ReduceAdd,
            Op::Mul => Op::ReduceMul,
            Op::And => Op::ReduceAnd,
            Op::Or => Op::ReduceOr,
            Op::Xor => Op::ReduceXor,
            Op::Umin => Op::ReduceUmin,
            Op::Umax => Op::ReduceUmax,
            Op::Smin => Op::ReduceSmin,
            Op::Smax => Op::ReduceSmax,
            Op::Fadd => Op::ReduceFadd,
            Op::Fmul => Op::ReduceFmul,
            _ => Op::ReduceAdd,
        }
    }

    fn identity_bits(self) -> u128 {
        let w = self.elem_ty.bits(64);
        let m = width_mask(w);
        match self.op {
            Op::Add | Op::Or | Op::Xor | Op::Umax => 0,
            Op::Mul => 1,
            Op::And | Op::Umin => m,
            Op::Smin => (1u128 << (w - 1)) - 1,
            Op::Smax => 1u128 << (w - 1),
            Op::Fadd => 0,
            Op::Fmul => {
                if self.elem_ty == Ty::F32 {
                    u128::from(1.0f32.to_bits())
                } else {
                    u128::from(1.0f64.to_bits())
                }
            }
            _ => 0,
        }
    }
}

/// Validated candidate single-header/single-body countable inner loop ready for vectorization.
struct VectorLoopPlan {
    preheader: u32,
    header: u32,
    body: u32,
    iv_param_idx: usize,
    iv_param: u32,
    iv_ty: Ty,
    iv_init: u32,
    iv_step_inst: u32,
    limit: u32,
    cond: IntCond,
    elem_ty: Ty,
    vf: u32,
    reduction: Option<ReductionInfo>,
    /// Potentially aliasing `(base_a, min_off_a, max_off_a, base_b, min_off_b, max_off_b)` checks.
    alias_checks: [(u32, i64, i64, u32, i64, i64); 4],
    alias_check_count: usize,
}

/// Checks if a loop with header `header` is a clean countable stride-1 vectorizable loop.
fn analyze_inner_loop<D: LoopDependenceOracle, P: AutovecPlantPolicy>(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    header: u32,
    width: TargetSimdWidth,
    oracle: &D,
    fuel: AutovecFuel,
    alloc: Alloc<'_>,
) -> Option<VectorLoopPlan> {
    // Require exactly 2 predecessors of `header`: one preheader (not dominated by `header`)
    // and one latch/body (dominated by `header`).
    let preds = cfg.preds(header);
    if preds.len() != 2 {
        return None;
    }
    let (preheader, body) = if cfg.dominates(header, preds[0]) && !cfg.dominates(header, preds[1]) {
        (preds[1], preds[0])
    } else if cfg.dominates(header, preds[1]) && !cfg.dominates(header, preds[0]) {
        (preds[0], preds[1])
    } else {
        return None;
    };

    // Require `body` to be a single basic block whose only predecessor is `header` and whose
    // terminator unconditionally jumps back to `header`.
    if body == header || cfg.preds(body).len() != 1 || cfg.preds(body)[0] != header {
        return None;
    }
    let body_range = view.block(Block(body));
    if body_range.len() > fuel.max_body_insts || !view.params(Block(body)).is_empty() {
        return None;
    }
    let body_term = view.terminator(Block(body));
    if view.op(body_term) != Op::Jump {
        return None;
    }
    let mut bo = view.operands(body_term);
    let back_target = bo.target();
    if back_target.block.0 != header {
        return None;
    }

    // Require `preheader` to end in an unconditional `Jump` to `header` (so we can cleanly
    // insert the vector preheader / runtime alias check without splitting multi-way edges).
    let pre_term = view.terminator(Block(preheader));
    if view.op(pre_term) != Op::Jump {
        return None;
    }
    let mut po = view.operands(pre_term);
    let pre_target = po.target();
    if pre_target.block.0 != header {
        return None;
    }

    // Header must contain ONLY params, one `Icmp(Ult|Slt, iv, limit)`, and `Br(cmp, body, exit)`.
    let h_range = view.block(Block(header));
    let h_params = view.params(Block(header));
    if h_params.is_empty() || h_params.len() > 2 {
        return None;
    }
    let h_term = view.terminator(Block(header));
    if view.op(h_term) != Op::Br {
        return None;
    }
    let mut ho = view.operands(h_term);
    let cmp_v = ho.value();
    let then_t = ho.target();
    let else_t = ho.target();
    if then_t.block.0 != body || !then_t.args.is_empty() {
        return None;
    }
    let exit = else_t.block.0;
    if view.op(cmp_v.index()) != Op::Icmp {
        return None;
    }
    // Ensure no side-effecting instructions live in `header`.
    for inst in h_params.end..h_term {
        if inst != cmp_v.index() {
            return None;
        }
    }
    let mut co = view.operands(cmp_v.index());
    let cond = co.int_cond();
    if !matches!(cond, IntCond::Ult | IntCond::Slt) {
        return None;
    }
    let iv_param = co.value().0;
    let limit = co.value().0;
    if !(iv_param as usize >= h_params.start && (iv_param as usize) < h_params.end) {
        return None;
    }
    // `limit` must be loop-invariant (defined outside header & body).
    if h_range.contains(&(limit as usize)) || body_range.contains(&(limit as usize)) {
        return None;
    }
    let iv_param_idx = iv_param as usize - h_params.start;
    let iv_ty = view.ty(Value(iv_param));
    if !matches!(iv_ty, Ty::I32 | Ty::I64) {
        return None;
    }
    if pre_target.args.len() != h_params.len() || back_target.args.len() != h_params.len() {
        return None;
    }
    let iv_init = pre_target.args.get(iv_param_idx).0;
    let iv_step_inst = back_target.args.get(iv_param_idx).0;

    // Verify `iv_step_inst == Add(iv_param, 1)` inside `body` and has NO other uses in `body`.
    if !body_range.contains(&(iv_step_inst as usize)) || view.op(iv_step_inst as usize) != Op::Add {
        return None;
    }
    let mut so = view.operands(iv_step_inst as usize);
    let s0 = so.value().0;
    let s1 = so.value().0;
    let step_is_one = (s0 == iv_param && const_int_of(view, s1 as usize).is_some_and(|(c, _)| c == 1))
        || (s1 == iv_param && const_int_of(view, s0 as usize).is_some_and(|(c, _)| c == 1));
    if !step_is_one {
        return None;
    }
    for inst in body_range.start..body_term {
        let mut uses_step = false;
        view.each_value(inst, |v| {
            if v == iv_step_inst {
                uses_step = true;
            }
        });
        if uses_step {
            return None;
        }
    }

    // Check optional reduction parameter (if header has 2 params).
    let mut reduction: Option<ReductionInfo> = None;
    if h_params.len() == 2 {
        let acc_idx = 1 - iv_param_idx;
        let acc_param = (h_params.start + acc_idx) as u32;
        let acc_ty = view.ty(Value(acc_param));
        if !is_vectorizable_elem_ty(acc_ty) {
            return None;
        }
        let acc_init = pre_target.args.get(acc_idx).0;
        let acc_next = back_target.args.get(acc_idx).0;
        if !body_range.contains(&(acc_next as usize)) {
            return None;
        }
        let rop = view.op(acc_next as usize);
        let rflags = view.flags(acc_next as usize);
        let valid_red = match rop {
            Op::Add
            | Op::Mul
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Umin
            | Op::Umax
            | Op::Smin
            | Op::Smax => acc_ty.is_int(),
            // Float additive reduction with +0.0 lane seeds requires both REASSOC and NSZ.
            Op::Fadd => acc_ty.is_float() && rflags.contains(Flags::REASSOC) && rflags.contains(Flags::NSZ),
            Op::Fmul => acc_ty.is_float() && rflags.contains(Flags::REASSOC),
            _ => false,
        };
        if !valid_red {
            return None;
        }
        let mut ro = view.operands(acc_next as usize);
        let r0 = ro.value().0;
        let r1 = ro.value().0;
        // Require EXACTLY one operand to be `acc_param` (reject `acc + acc` recurrence).
        if (r0 == acc_param) == (r1 == acc_param) {
            return None;
        }
        // Require `acc_param` and `acc_next` to have NO other uses in `body` (reject prefix scans).
        for inst in body_range.start..body_term {
            let mut bad_use = false;
            view.each_value(inst, |v| {
                if (v == acc_param && inst as u32 != acc_next) || v == acc_next {
                    bad_use = true;
                }
            });
            if bad_use {
                return None;
            }
        }
        // Strip speculative NNAN/NINF flags when reassociating vector reductions.
        let safe_flags = Flags(rflags.0 & !(Flags::NNAN.0 | Flags::NINF.0));
        reduction = Some(ReductionInfo {
            acc_param,
            update_inst: acc_next,
            op: rop,
            flags: safe_flags,
            elem_ty: acc_ty,
            init_val: acc_init,
        });
    }

    // Build explicit address-computation set: mark `PtrAdd` and all body instructions feeding
    // `PtrAdd` offsets; reject if any address-only instruction (or `iv_param`) is used as data!
    let mut is_addr_inst = guard_vec(
        with alloc = alloc { Vec::from_elem(false, body_range.len()) },
        alloc,
    );
    for inst in (body_range.start..body_term).rev() {
        let local = inst - body_range.start;
        let op = view.op(inst);
        if op == Op::PtrAdd {
            is_addr_inst[local] = true;
        }
        if is_addr_inst[local] {
            let mut o = view.operands(inst);
            let a = o.value().0;
            if body_range.contains(&(a as usize))
                && !matches!(view.op(a as usize), Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide)
            {
                is_addr_inst[a as usize - body_range.start] = true;
            }
            if matches!(op, Op::PtrAdd | Op::Add | Op::Sub | Op::Mul | Op::Shl) {
                let b = o.value().0;
                if body_range.contains(&(b as usize))
                    && !matches!(view.op(b as usize), Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide)
                {
                    is_addr_inst[b as usize - body_range.start] = true;
                }
            }
        }
    }
    // Reject if `iv_param` or any `is_addr_inst` value feeds a data operand (`Store` value or
    // non-address arithmetic), preventing silent lane-0 splat miscompiles like `a[i] = i`.
    for inst in body_range.start..body_term {
        let local = inst - body_range.start;
        if inst as u32 == iv_step_inst || is_addr_inst[local] {
            continue;
        }
        let op = view.op(inst);
        if op == Op::Load {
            continue;
        }
        if op == Op::Store {
            let mut o = view.operands(inst);
            let stored = o.value().0;
            if stored == iv_param
                || (body_range.contains(&(stored as usize))
                    && is_addr_inst[stored as usize - body_range.start])
            {
                return None;
            }
            continue;
        }
        let mut uses_iv_or_addr = false;
        view.each_value(inst, |v| {
            if v == iv_param
                || (body_range.contains(&(v as usize))
                    && is_addr_inst[v as usize - body_range.start])
            {
                uses_iv_or_addr = true;
            }
        });
        if uses_iv_or_addr {
            return None;
        }
    }

    // Walk all body instructions: verify every instruction is vectorizable or address arithmetic,
    // collect every memory access as an `AffineAccess`, and determine uniform `elem_ty`.
    let mut accesses = guard_vec(with alloc = alloc { Vec::new() }, alloc);
    let mut elem_ty: Option<Ty> = reduction.map(|r| r.elem_ty);
    let mut has_store = false;

    let is_signed_cmp = cond == IntCond::Slt;
    for inst in body_range.start..body_term {
        let op = view.op(inst);
        let ty = view.ty(Value(inst as u32));
        if inst as u32 == iv_step_inst {
            continue;
        }
        match op {
            // Address arithmetic & constants: scalar-only, recomputed in vector loop.
            Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::PtrAdd => {}
            Op::Zext | Op::Sext => {
                // Only allowed as wrap-free direct widening of `iv` to `ptr_bits`.
                if decompose_affine_index(view, inst as u32, iv_param, is_signed_cmp, 4).is_none() {
                    return None;
                }
            }
            Op::Load => {
                if view.flags(inst).contains(Flags::VOLATILE) || !is_vectorizable_elem_ty(ty) {
                    return None;
                }
                if let Some(et) = elem_ty {
                    if et != ty {
                        return None;
                    }
                } else {
                    elem_ty = Some(ty);
                }
                let mut o = view.operands(inst);
                let ptr = o.value().0;
                let off = o.offset();
                let (base_ptr, stride, const_off) = decompose_affine_ptr(
                    view,
                    ptr,
                    off,
                    iv_param,
                    is_signed_cmp,
                    body_range.clone(),
                )?;
                let elem_bytes = i64::from(ty.bits(view.head.ptr_bits) / 8);
                if stride != elem_bytes {
                    return None;
                }
                with alloc = alloc {
                    accesses.push(AffineAccess {
                        inst: inst as u32,
                        base_ptr,
                        base_kind: classify_base_ptr(view, base_ptr),
                        is_write: false,
                        elem_ty: ty,
                        stride_bytes: stride,
                        const_offset: const_off,
                    });
                }
            }
            Op::Store => {
                if view.flags(inst).contains(Flags::VOLATILE) {
                    return None;
                }
                let mut o = view.operands(inst);
                let stored = o.value();
                let ptr = o.value().0;
                let off = o.offset();
                let sty = view.ty(stored);
                if !is_vectorizable_elem_ty(sty) {
                    return None;
                }
                if let Some(et) = elem_ty {
                    if et != sty {
                        return None;
                    }
                } else {
                    elem_ty = Some(sty);
                }
                let (base_ptr, stride, const_off) = decompose_affine_ptr(
                    view,
                    ptr,
                    off,
                    iv_param,
                    is_signed_cmp,
                    body_range.clone(),
                )?;
                let elem_bytes = i64::from(sty.bits(view.head.ptr_bits) / 8);
                if stride != elem_bytes {
                    return None;
                }
                has_store = true;
                with alloc = alloc {
                    accesses.push(AffineAccess {
                        inst: inst as u32,
                        base_ptr,
                        base_kind: classify_base_ptr(view, base_ptr),
                        is_write: true,
                        elem_ty: sty,
                        stride_bytes: stride,
                        const_offset: const_off,
                    });
                }
            }
            op if is_vectorizable_binop(op, ty) => {
                // Allow either address calculation on `iv` OR elementwise vectorizable op.
                let is_addr_calc = is_addr_inst[inst - body_range.start]
                    && decompose_affine_index(view, inst as u32, iv_param, is_signed_cmp, 6)
                        .is_some();
                if !is_addr_calc {
                    if !is_vectorizable_elem_ty(ty) {
                        return None;
                    }
                    if let Some(et) = elem_ty {
                        if et != ty {
                            return None;
                        }
                    } else {
                        elem_ty = Some(ty);
                    }
                }
            }
            Op::Shl => {
                // Allowed for stride scaling in address calculation (`iv << 2`).
                if !is_addr_inst[inst - body_range.start]
                    || decompose_affine_index(view, inst as u32, iv_param, is_signed_cmp, 6)
                        .is_none()
                {
                    return None;
                }
            }
            _ => return None,
        }
    }

    // Must have at least one memory access and either a store or a reduction.
    let elem_ty = elem_ty?;
    if accesses.is_empty() || (!has_store && reduction.is_none()) {
        return None;
    }

    let vf = width.lanes_for(elem_ty.elem())?;
    let known_trip = const_int_of(view, limit as usize)
        .zip(const_int_of(view, iv_init as usize))
        .and_then(|((l, _), (i, _))| l.checked_sub(i))
        .and_then(|d| u64::try_from(d).ok());

    if let Some(trip) = known_trip {
        if trip < u64::from(vf) {
            return None;
        }
    }

    // Query the plug-in `LoopDependenceOracle` (and pairwise for multi-source alias checks).
    let mut alias_checks = [(0u32, 0i64, 0i64, 0u32, 0i64, 0i64); 4];
    let mut alias_check_count = 0usize;
    let verdict = with alloc = alloc {
        oracle.analyze_loop_dependence(accesses.as_slice(), vf, known_trip, view.head.ptr_bits)
    };
    let allow_raw_plant: bool = {
        #[cfg(test)]
        {
            P::PLANT_IGNORE_RAW_DEPENDENCE
        }
        #[cfg(not(test))]
        {
            false
        }
    };
    let offset_bounds_for = |base: u32| -> Option<(i64, i64)> {
        let mut min_o = i64::MAX;
        let mut max_o = i64::MIN;
        let mut found = false;
        for acc in accesses.as_slice() {
            if acc.base_ptr == base {
                min_o = min_o.min(acc.const_offset);
                max_o = max_o.max(acc.const_offset);
                found = true;
            }
        }
        found.then_some((min_o, max_o))
    };

    match verdict {
        DependenceVerdict::Independent => {}
        DependenceVerdict::Dependent { .. } => {
            if !allow_raw_plant {
                return None;
            }
        }
        DependenceVerdict::NeedsRuntimeAliasCheck { .. } => {
            // Require IV width <= ptr_bits so alias span conversion widens or stays equal.
            if iv_ty.bits(view.head.ptr_bits) > view.head.ptr_bits {
                return None;
            }
            for i in 0..accesses.len() {
                for j in (i + 1)..accesses.len() {
                    if !accesses[i].is_write && !accesses[j].is_write {
                        continue;
                    }
                    let pair = [accesses[i], accesses[j]];
                    let verdict = with alloc = alloc {
                        oracle.analyze_loop_dependence(&pair, vf, known_trip, view.head.ptr_bits)
                    };
                    match verdict {
                        DependenceVerdict::Independent => {}
                        DependenceVerdict::Dependent { .. } => {
                            if !allow_raw_plant {
                                return None;
                            }
                        }
                        DependenceVerdict::NeedsRuntimeAliasCheck { lhs_base, rhs_base } => {
                            let (lb, rb) = if lhs_base < rhs_base {
                                (lhs_base, rhs_base)
                            } else {
                                (rhs_base, lhs_base)
                            };
                            let (min_l, max_l) = offset_bounds_for(lb)?;
                            let (min_r, max_r) = offset_bounds_for(rb)?;
                            let max_span = width_mask(view.head.ptr_bits);
                            if (i128::from(max_l) - i128::from(min_l)) as u128 > max_span
                                || (i128::from(max_r) - i128::from(min_r)) as u128 > max_span
                            {
                                return None;
                            }
                            let already = alias_checks[..alias_check_count]
                                .iter()
                                .any(|&(a, _, _, b, _, _)| a == lb && b == rb);
                            if !already {
                                if alias_check_count >= alias_checks.len() {
                                    return None;
                                }
                                alias_checks[alias_check_count] =
                                    (lb, min_l, max_l, rb, min_r, max_r);
                                alias_check_count += 1;
                            }
                        }
                    }
                }
            }
        }
    }

    // Verify no body instruction escapes directly to outside blocks (only `iv_param` / `acc_param`
    // in `header` may flow to `exit`).
    for inst in 0..view.len() {
        if body_range.contains(&inst) {
            continue;
        }
        let mut escapes = false;
        view.each_value(inst, |v| {
            if body_range.contains(&(v as usize)) {
                escapes = true;
            }
        });
        if escapes {
            return None;
        }
    }

    // Ensure if `exit` has arguments on `else_t`, they only reference `header` params or invariants.
    for arg in else_t.args.iter() {
        if body_range.contains(&arg.index()) {
            return None;
        }
    }

    Some(VectorLoopPlan {
        preheader,
        header,
        body,
        iv_param_idx,
        iv_param,
        iv_ty,
        iv_init,
        iv_step_inst,
        limit,
        cond,
        elem_ty,
        vf,
        reduction,
        alias_checks,
        alias_check_count,
    })
}

/// Emits a vectorized version of `plan` + runtime alias guard (if needed) + scalar tail epilogue.
/// Returns `(new_func, new_scalar_header, new_vec_header, block_map_snapshot)`.
fn apply_loop_vectorization<'a>(
    view: View<'_>,
    plan: &VectorLoopPlan,
    tracked_headers: &mut Vec<u32>,
    alloc: Alloc<'a>,
) -> Result<(Func<Alloc<'a>>, u32, u32), StageBOptError> {
    let n_blocks = view.blocks();
    let n_insts = view.len();
    let vec_ty = Ty::vector(plan.elem_ty.elem(), plan.vf).ok_or(StageBOptError::Malformed {
        pass: "cpu_autovec",
        detail: "invalid target vector type",
    })?;
    let elem_bytes = i64::from(plan.elem_ty.bits(view.head.ptr_bits) / 8);

    let cfg = CfgAnalysis::build(&view, alloc);
    let mut writer = FuncWriter::from_tables(view, alloc);
    let mut block_map = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_blocks) },
        alloc,
    );
    let mut val_map = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_insts) },
        alloc,
    );
    let mut val_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_insts / 4 + 8) }, alloc);
    let mut blk_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_blocks + 8) }, alloc);

    // Track fixup locations for newly synthesized vector blocks.
    let mut patch_to_scalar_header = guard_vec(with alloc = alloc { Vec::with_capacity(4) }, alloc);
    let mut patch_to_vec_header = guard_vec(with alloc = alloc { Vec::with_capacity(4) }, alloc);
    let mut patch_to_vec_body = guard_vec(with alloc = alloc { Vec::with_capacity(4) }, alloc);
    let mut patch_to_vec_exit = guard_vec(with alloc = alloc { Vec::with_capacity(4) }, alloc);

    // Emit reachable original blocks in RPO dominator order so every dominator of `preheader`
    // is already mapped in `val_map` before splicing in the vector preheader guard.
    let mut vec_pre_iv_init = Value(0);
    let mut vec_pre_limit = Value(0);
    let mut vec_pre_acc_init = Value(0);
    let mut vec_limit_val = Value(0);
    let mut vec_acc_init_vec = Value(0);
    let vec_header_block: Block;
    let vec_body_block: Block;
    let vec_exit_block: Block;

    for &b_u32 in &cfg.rpo {
        let b = b_u32 as usize;
        let new_b = writer.begin_block(view.block_kind(Block(b_u32)));
        block_map[b] = new_b.0;

        let range = view.block(Block(b_u32));
        if b_u32 == plan.preheader {
            // Copy all non-terminator instructions of preheader.
            for inst in range.start..(range.end - 1) {
                let v = writer.copy_inst_remapped(
                    view,
                    inst,
                    None,
                    |ov| val_map[ov as usize],
                    |ob| block_map[ob as usize],
                    |s| s,
                    |r| r,
                    |s| s,
                    |a| a,
                    |site, ov| with alloc = alloc { val_fixups.push((site, ov)) },
                    |site, ob| with alloc = alloc { blk_fixups.push((site, ob)) },
                );
                val_map[inst] = v.0;
            }
            let loc = view.locs[range.end - 1];
            let init_v = Value(val_map[plan.iv_init as usize]);
            let limit_v = Value(val_map[plan.limit as usize]);
            vec_pre_iv_init = init_v;
            vec_pre_limit = limit_v;
            if let Some(red) = plan.reduction {
                vec_pre_acc_init = Value(val_map[red.init_val as usize]);
            }

            // Compute overflow-free vector trip limit:
            //   has_iters = icmp(cond, init, limit)
            //   total = sub(limit, init)
            //   vec_count = and(total, !(vf - 1))
            //   vec_limit = add(init, vec_count)
            //   run_vec = has_iters & (vec_count >= vf) [& runtime_alias_disjoint]
            let has_iters = writer.icmp(plan.cond, init_v, limit_v, loc);
            let total = writer.binary(Op::Sub, Flags::NONE, plan.iv_ty, limit_v, init_v, loc);
            let vf_mask = writer.iconst(
                plan.iv_ty,
                (!u128::from(plan.vf - 1)) & width_mask(plan.iv_ty.bits(view.head.ptr_bits)),
                loc,
            );
            let vec_count = writer.binary(Op::And, Flags::NONE, plan.iv_ty, total, vf_mask, loc);
            let vf_c = writer.iconst(plan.iv_ty, u128::from(plan.vf), loc);
            let has_vec_trip = writer.icmp(IntCond::Uge, vec_count, vf_c, loc);
            let mut enter_vec = writer.binary(Op::And, Flags::NONE, Ty::I1, has_iters, has_vec_trip, loc);
            vec_limit_val = writer.binary(Op::Add, Flags::NONE, plan.iv_ty, init_v, vec_count, loc);

            // Runtime alias check ONLY when `LoopDependenceOracle` reported `NeedsRuntimeAliasCheck`.
            // Checks exact half-open byte intervals over `[init, init + vec_count)` including
            // each base's `(min_off, max_off)` and element width, plus overflow protection.
            if plan.alias_check_count > 0 {
                let ptr_int = Ty::int(view.head.ptr_bits).unwrap_or(Ty::I64);
                let init_ptr = if plan.iv_ty == ptr_int {
                    init_v
                } else {
                    let extend = if plan.cond == IntCond::Slt { Op::Sext } else { Op::Zext };
                    writer.push_raw(extend, Flags::NONE, ptr_int, init_v.0, 0, loc)
                };
                let count_ptr = if plan.iv_ty == ptr_int {
                    vec_count
                } else {
                    writer.push_raw(Op::Zext, Flags::NONE, ptr_int, vec_count.0, 0, loc)
                };
                let stride_u = elem_bytes as u128;
                let max_safe_elems = width_mask(view.head.ptr_bits) / stride_u.max(1);
                let max_elems_c = writer.iconst(ptr_int, max_safe_elems, loc);
                let safe_count = writer.icmp(IntCond::Ule, count_ptr, max_elems_c, loc);
                let safe_init = writer.icmp(IntCond::Ule, init_ptr, max_elems_c, loc);
                let safe_mul = writer.binary(Op::And, Flags::NONE, Ty::I1, safe_count, safe_init, loc);
                enter_vec = writer.binary(Op::And, Flags::NONE, Ty::I1, enter_vec, safe_mul, loc);

                let stride_c = writer.iconst(ptr_int, stride_u, loc);
                let init_bytes = writer.binary(Op::Mul, Flags::NONE, ptr_int, init_ptr, stride_c, loc);
                let span_bytes = writer.binary(Op::Mul, Flags::NONE, ptr_int, count_ptr, stride_c, loc);
                for &(lhs_base, min_l, max_l, rhs_base, min_r, max_r) in
                    &plan.alias_checks[..plan.alias_check_count]
                {
                    let pa0 = writer.ptr_addr(Value(val_map[lhs_base as usize]), loc);
                    let pb0 = writer.ptr_addr(Value(val_map[rhs_base as usize]), loc);
                    let pa_init = writer.binary(Op::Add, Flags::NONE, ptr_int, pa0, init_bytes, loc);
                    let pb_init = writer.binary(Op::Add, Flags::NONE, ptr_int, pb0, init_bytes, loc);
                    let min_lc = writer.iconst(ptr_int, min_l as u64 as u128, loc);
                    let min_rc = writer.iconst(ptr_int, min_r as u64 as u128, loc);
                    let pa = writer.binary(Op::Add, Flags::NONE, ptr_int, pa_init, min_lc, loc);
                    let pb = writer.binary(Op::Add, Flags::NONE, ptr_int, pb_init, min_rc, loc);
                    let extra_l = (i128::from(max_l) - i128::from(min_l)) as u128;
                    let extra_r = (i128::from(max_r) - i128::from(min_r)) as u128;
                    let span_l = if extra_l == 0 {
                        span_bytes
                    } else {
                        let ec = writer.iconst(ptr_int, extra_l, loc);
                        writer.binary(Op::Add, Flags::NONE, ptr_int, span_bytes, ec, loc)
                    };
                    let span_r = if extra_r == 0 {
                        span_bytes
                    } else {
                        let ec = writer.iconst(ptr_int, extra_r, loc);
                        writer.binary(Op::Add, Flags::NONE, ptr_int, span_bytes, ec, loc)
                    };
                    let ea = writer.binary(Op::Add, Flags::NONE, ptr_int, pa, span_l, loc);
                    let eb = writer.binary(Op::Add, Flags::NONE, ptr_int, pb, span_r, loc);
                    let no_wrap_a = writer.icmp(IntCond::Uge, ea, pa, loc);
                    let no_wrap_b = writer.icmp(IntCond::Uge, eb, pb, loc);
                    let no_wrap = writer.binary(Op::And, Flags::NONE, Ty::I1, no_wrap_a, no_wrap_b, loc);
                    let span_l_fits = writer.icmp(IntCond::Uge, span_l, span_bytes, loc);
                    let span_r_fits = writer.icmp(IntCond::Uge, span_r, span_bytes, loc);
                    let spans_fit = writer.binary(Op::And, Flags::NONE, Ty::I1, span_l_fits, span_r_fits, loc);
                    let no_wrap = writer.binary(Op::And, Flags::NONE, Ty::I1, no_wrap, spans_fit, loc);
                    let a_before_b = writer.icmp(IntCond::Ule, ea, pb, loc);
                    let b_before_a = writer.icmp(IntCond::Ule, eb, pa, loc);
                    let disjoint = writer.binary(Op::Or, Flags::NONE, Ty::I1, a_before_b, b_before_a, loc);
                    let ok = writer.binary(Op::And, Flags::NONE, Ty::I1, no_wrap, disjoint, loc);
                    enter_vec = writer.binary(Op::And, Flags::NONE, Ty::I1, enter_vec, ok, loc);
                }
            }

            // Initialize vector reduction accumulator to reduction identity if needed.
            if let Some(red) = plan.reduction {
                let id_scalar = if red.elem_ty.is_int() {
                    writer.iconst(red.elem_ty, red.identity_bits(), loc)
                } else {
                    writer.fconst(red.elem_ty, red.identity_bits(), loc)
                };
                vec_acc_init_vec = writer.splat(vec_ty, id_scalar, loc);
            }

            let scalar_args: [Value; 2];
            let scalar_slice: &[Value] = if let Some(red) = plan.reduction {
                scalar_args = if plan.iv_param_idx == 0 {
                    [init_v, vec_pre_acc_init]
                } else {
                    [vec_pre_acc_init, init_v]
                };
                let _ = red;
                &scalar_args[..2]
            } else {
                scalar_args = [init_v, init_v];
                &scalar_args[..1]
            };

            let vec_args: [Value; 2];
            let vec_slice: &[Value] = if plan.reduction.is_some() {
                vec_args = [init_v, vec_acc_init_vec];
                &vec_args[..2]
            } else {
                vec_args = [init_v, init_v];
                &vec_args[..1]
            };

            let (then_at, else_at) = writer.br(
                Flags::EXPECT_TRUE,
                enter_vec,
                Block(NONE_U32),
                vec_slice,
                Block(NONE_U32),
                scalar_slice,
                loc,
            );
            with alloc = alloc {
                patch_to_vec_header.push(FixupSite::Extra(then_at));
                patch_to_scalar_header.push(FixupSite::Extra(else_at));
            }
            continue;
        }

        // Regular block copy.
        for inst in range.start..range.end {
            let v = writer.copy_inst_remapped(
                view,
                inst,
                None,
                |ov| val_map[ov as usize],
                |ob| block_map[ob as usize],
                |s| s,
                |r| r,
                |s| s,
                |a| a,
                |site, ov| with alloc = alloc { val_fixups.push((site, ov)) },
                |site, ob| with alloc = alloc { blk_fixups.push((site, ob)) },
            );
            val_map[inst] = v.0;
        }
    }

    // Now emit the 3 synthesized vector loop blocks (`vec_header`, `vec_body`, `vec_exit`)!
    let body_range = view.block(Block(plan.body));
    let body_term = view.terminator(Block(plan.body));
    let loc = view.locs[body_range.start];

    // 1. `vec_header(v_iv, [v_acc])`
    vec_header_block = writer.begin_block(BlockKind::Normal);
    let v_iv = writer.param(plan.iv_ty, loc);
    let v_acc = plan.reduction.map(|_| writer.param(vec_ty, loc));
    let vec_cmp = writer.icmp(plan.cond, v_iv, vec_limit_val, loc);
    let exit_args: [Value; 2];
    let exit_slice: &[Value] = if let Some(va) = v_acc {
        exit_args = [v_iv, va];
        &exit_args[..2]
    } else {
        exit_args = [v_iv, v_iv];
        &exit_args[..1]
    };
    let (tb, eb) = writer.br(
        Flags::EXPECT_TRUE,
        vec_cmp,
        Block(NONE_U32),
        &[],
        Block(NONE_U32),
        exit_slice,
        loc,
    );
    with alloc = alloc {
        patch_to_vec_body.push(FixupSite::Extra(tb));
        patch_to_vec_exit.push(FixupSite::Extra(eb));
    }

    // 2. `vec_body`: vectorize every body instruction!
    vec_body_block = writer.begin_block(BlockKind::Normal);
    let mut vec_val_map = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_insts) },
        alloc,
    );
    let mut scalar_in_body_map = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_insts) },
        alloc,
    );
    scalar_in_body_map[plan.iv_param as usize] = v_iv.0;
    if let (Some(red), Some(va)) = (plan.reduction, v_acc) {
        vec_val_map[red.acc_param as usize] = va.0;
    }

    let resolve_vec_operand = |w: &mut FuncWriter<'a>,
                               old_v: u32,
                               vmap: &[u32],
                               smap: &[u32],
                               outer_map: &[u32]|
     -> Value {
        if vmap[old_v as usize] != NONE_U32 {
            Value(vmap[old_v as usize])
        } else {
            let scalar = if smap[old_v as usize] != NONE_U32 {
                Value(smap[old_v as usize])
            } else {
                Value(outer_map[old_v as usize])
            };
            w.splat(vec_ty, scalar, loc)
        }
    };

    let mut v_acc_next = v_acc;
    for inst in body_range.start..body_term {
        if inst as u32 == plan.iv_step_inst {
            continue;
        }
        let op = view.op(inst);
        let ty = view.ty(Value(inst as u32));
        let iloc = view.locs[inst];

        match op {
            Op::Iconst | Op::IconstWide => {
                if let Some((c, _)) = const_int_of(view, inst) {
                    let sv = writer.iconst(ty, c, iloc);
                    scalar_in_body_map[inst] = sv.0;
                }
            }
            Op::Fconst | Op::FconstWide => {
                if let Some((bits, fty)) = super::const_float_of(view, inst) {
                    let sv = writer.fconst(fty, bits, iloc);
                    scalar_in_body_map[inst] = sv.0;
                }
            }
            Op::Zext | Op::Sext | Op::Trunc => {
                let mut o = view.operands(inst);
                let src = o.value().0;
                let mapped = if scalar_in_body_map[src as usize] != NONE_U32 {
                    Value(scalar_in_body_map[src as usize])
                } else {
                    Value(val_map[src as usize])
                };
                let sv = writer.unary(op, Flags::NONE, ty, mapped, iloc);
                scalar_in_body_map[inst] = sv.0;
            }
            Op::PtrAdd => {
                let mut o = view.operands(inst);
                let base = o.value().0;
                let off = o.value().0;
                let mb = if scalar_in_body_map[base as usize] != NONE_U32 {
                    Value(scalar_in_body_map[base as usize])
                } else {
                    Value(val_map[base as usize])
                };
                let mo = if scalar_in_body_map[off as usize] != NONE_U32 {
                    Value(scalar_in_body_map[off as usize])
                } else {
                    Value(val_map[off as usize])
                };
                let sv = writer.ptr_add(Flags::NONE, mb, mo, iloc);
                scalar_in_body_map[inst] = sv.0;
            }
            Op::Load => {
                let mut o = view.operands(inst);
                let ptr = o.value().0;
                let off = o.offset();
                let mptr = if scalar_in_body_map[ptr as usize] != NONE_U32 {
                    Value(scalar_in_body_map[ptr as usize])
                } else {
                    Value(val_map[ptr as usize])
                };
                // Use attrs = 0 (1-byte safe alignment) so unaligned slices never violate
                // vector alignment promises in verification or codegen.
                let lv = writer.load(vec_ty, Flags::NONE, mptr, off, 0, iloc);
                vec_val_map[inst] = lv.0;
            }
            Op::Store => {
                let mut o = view.operands(inst);
                let stored = o.value().0;
                let ptr = o.value().0;
                let off = o.offset();
                let vstored = resolve_vec_operand(
                    &mut writer,
                    stored,
                    &vec_val_map,
                    &scalar_in_body_map,
                    &val_map,
                );
                let mptr = if scalar_in_body_map[ptr as usize] != NONE_U32 {
                    Value(scalar_in_body_map[ptr as usize])
                } else {
                    Value(val_map[ptr as usize])
                };
                writer.store(Flags::NONE, vstored, mptr, off, 0, iloc);
            }
            op if is_vectorizable_binop(op, ty) || op == Op::Shl => {
                let mut o = view.operands(inst);
                let a = o.value().0;
                let b = o.value().0;
                let is_signed_cmp = plan.cond == IntCond::Slt;
                let is_addr = decompose_affine_index(view, inst as u32, plan.iv_param, is_signed_cmp, 6)
                    .is_some()
                    && ty.bits(view.head.ptr_bits) == view.head.ptr_bits
                    && vec_val_map[a as usize] == NONE_U32
                    && vec_val_map[b as usize] == NONE_U32;
                if is_addr {
                    let ma = if scalar_in_body_map[a as usize] != NONE_U32 {
                        Value(scalar_in_body_map[a as usize])
                    } else {
                        Value(val_map[a as usize])
                    };
                    let mb = if scalar_in_body_map[b as usize] != NONE_U32 {
                        Value(scalar_in_body_map[b as usize])
                    } else {
                        Value(val_map[b as usize])
                    };
                    let sv = writer.binary(op, Flags::NONE, ty, ma, mb, iloc);
                    scalar_in_body_map[inst] = sv.0;
                } else {
                    let va = resolve_vec_operand(
                        &mut writer,
                        a,
                        &vec_val_map,
                        &scalar_in_body_map,
                        &val_map,
                    );
                    let vb = resolve_vec_operand(
                        &mut writer,
                        b,
                        &vec_val_map,
                        &scalar_in_body_map,
                        &val_map,
                    );
                    let keep_flags = if ty.is_float() { view.flags(inst) } else { Flags::NONE };
                    let res = writer.binary(op, keep_flags, vec_ty, va, vb, iloc);
                    vec_val_map[inst] = res.0;
                    if let Some(red) = plan.reduction {
                        if inst as u32 == red.update_inst {
                            v_acc_next = Some(res);
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let vf_step = writer.iconst(plan.iv_ty, u128::from(plan.vf), loc);
    let v_iv_next = writer.binary(Op::Add, Flags::NONE, plan.iv_ty, v_iv, vf_step, loc);
    let back_args: [Value; 2];
    let back_slice: &[Value] = if let Some(va_next) = v_acc_next {
        back_args = [v_iv_next, va_next];
        &back_args[..2]
    } else {
        back_args = [v_iv_next, v_iv_next];
        &back_args[..1]
    };
    let back_at = writer.jump(vec_header_block, back_slice, loc);
    let _ = back_at;

    // 3. `vec_exit(exit_iv, [exit_v_acc])`: horizontal reduction -> jump to scalar tail header!
    vec_exit_block = writer.begin_block(BlockKind::Normal);
    let exit_iv = writer.param(plan.iv_ty, loc);
    let tail_args: [Value; 2];
    let tail_slice: &[Value] = if let Some(red) = plan.reduction {
        let exit_vacc = writer.param(vec_ty, loc);
        let combined = if red.elem_ty.is_int() {
            let reduced = writer.reduce_int(red.reduce_op(), exit_vacc, loc);
            writer.binary(red.op, Flags::NONE, red.elem_ty, vec_pre_acc_init, reduced, loc)
        } else {
            writer.reduce_float(red.reduce_op(), red.flags, vec_pre_acc_init, exit_vacc, loc)
        };
        tail_args = if plan.iv_param_idx == 0 {
            [exit_iv, combined]
        } else {
            [combined, exit_iv]
        };
        &tail_args[..2]
    } else {
        tail_args = [exit_iv, exit_iv];
        &tail_args[..1]
    };
    let tail_at = writer.jump(Block(block_map[plan.header as usize]), tail_slice, loc);
    let _ = (tail_at, vec_pre_iv_init, vec_pre_limit);

    // Patch all forward fixups.
    for &(site, old_v) in val_fixups.as_slice() {
        writer.patch(site, val_map[old_v as usize]);
    }
    for &(site, old_b) in blk_fixups.as_slice() {
        writer.patch(site, block_map[old_b as usize]);
    }
    let scalar_header_new = block_map[plan.header as usize];
    for &site in patch_to_scalar_header.as_slice() {
        writer.patch(site, scalar_header_new);
    }
    for &site in patch_to_vec_header.as_slice() {
        writer.patch(site, vec_header_block.0);
    }
    for &site in patch_to_vec_body.as_slice() {
        writer.patch(site, vec_body_block.0);
    }
    for &site in patch_to_vec_exit.as_slice() {
        writer.patch(site, vec_exit_block.0);
    }

    // Remap previously tracked loop header indices through `block_map` so RPO renumbering
    // never collides with an unrelated loop.
    for slot in tracked_headers.as_mut_slice() {
        if (*slot as usize) < block_map.len() {
            *slot = block_map[*slot as usize];
        }
    }

    let new_func = writer.finish_verified("cpu_autovec_loop")?;
    Ok((new_func, scalar_header_new, vec_header_block.0))
}

// ---------------------------------------------------------------------------
// Straight-Line SLP Vectorizer (4× i32/f32 or 2× i64/f64; 8×/4× on AVX2)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct SlpPack {
    lanes: usize,
    elem_ty: Ty,
    binop: Op,
    flags: Flags,
    dst_ptr: u32,
    dst_base_off: i32,
    store_insts: [usize; 8],
    op_insts: [usize; 8],
    lhs_vals: [u32; 8],
    rhs_vals: [u32; 8],
    /// If contiguous loads feed LHS: `(src_ptr, base_off)`.
    lhs_contig_load: Option<(u32, i32)>,
    /// If contiguous loads feed RHS: `(src_ptr, base_off)`.
    rhs_contig_load: Option<(u32, i32)>,
}

fn check_contiguous_loads(
    view: View<'_>,
    vals: &[u32],
    elem_ty: Ty,
    block_range: core::ops::Range<usize>,
) -> Option<(u32, i32)> {
    let elem_bytes = (elem_ty.bits(view.head.ptr_bits) / 8) as i32;
    let first = vals[0] as usize;
    if !block_range.contains(&first)
        || view.op(first) != Op::Load
        || view.flags(first).contains(Flags::VOLATILE)
        || view.ty(Value(first as u32)) != elem_ty
    {
        return None;
    }
    let mut o0 = view.operands(first);
    let base_ptr = o0.value().0;
    let base_off = o0.offset();
    for (k, &v) in vals.iter().enumerate().skip(1) {
        let vi = v as usize;
        if !block_range.contains(&vi)
            || view.op(vi) != Op::Load
            || view.flags(vi).contains(Flags::VOLATILE)
            || view.ty(Value(vi as u32)) != elem_ty
        {
            return None;
        }
        let mut ok = view.operands(vi);
        let p = ok.value().0;
        let off = ok.offset();
        if p != base_ptr || off != base_off.checked_add((k as i32).checked_mul(elem_bytes)?)? {
            return None;
        }
    }
    Some((base_ptr, base_off))
}

/// Returns `true` ONLY for strictly pure, non-trapping, non-memory instructions that can be
/// crossed safely when coalescing a contiguous pack of scalar stores to the last store site.
#[inline]
fn is_pure_slp_crossable(op: Op) -> bool {
    matches!(
        op,
        Op::Iconst
            | Op::IconstWide
            | Op::Fconst
            | Op::FconstWide
            | Op::Vconst
            | Op::Null
            | Op::Uninit
            | Op::Add
            | Op::Sub
            | Op::Mul
            | Op::Neg
            | Op::And
            | Op::Or
            | Op::Xor
            | Op::Not
            | Op::Shl
            | Op::Lshr
            | Op::Ashr
            | Op::Rotl
            | Op::Rotr
            | Op::Umin
            | Op::Umax
            | Op::Smin
            | Op::Smax
            | Op::Icmp
            | Op::Fcmp
            | Op::Select
            | Op::Zext
            | Op::Sext
            | Op::Trunc
            | Op::Fpext
            | Op::Fptrunc
            | Op::Fadd
            | Op::Fsub
            | Op::Fmul
            | Op::FminNum
            | Op::FmaxNum
            | Op::Fneg
            | Op::Fabs
            | Op::PtrAdd
            | Op::SlotAddr
            | Op::Freeze
    )
}

#[inline]
fn is_mem_barrier_or_write(op: Op) -> bool {
    !is_pure_slp_crossable(op) && op != Op::Load
}

/// Searches one basic block for straight-line isomorphic store chains (`4× i32/f32`, `2× i64/f64`,
/// or `8×/4×` on AVX2) and packs them into vector SIMD loads + ops + stores.
fn slp_vectorize_func<'a>(
    view: View<'_>,
    width: TargetSimdWidth,
    fuel: AutovecFuel,
    alloc: Alloc<'a>,
) -> Result<Option<(Func<Alloc<'a>>, u32)>, StageBOptError> {
    let n_insts = view.len();
    let n_blocks = view.blocks();
    let mut packs = guard_vec(with alloc = alloc { Vec::new() }, alloc);
    let mut consumed_store = guard_vec(
        with alloc = alloc { Vec::from_elem(false, n_insts) },
        alloc,
    );

    // Count uses of each instruction so we know whether scalar ops have external uses.
    let mut use_count = guard_vec(with alloc = alloc { Vec::from_elem(0u32, n_insts) }, alloc);
    for inst in 0..n_insts {
        view.each_value(inst, |v| {
            use_count[v as usize] = use_count[v as usize].saturating_add(1);
        });
    }

    for b in 0..n_blocks {
        let range = view.block(Block(b as u32));
        let mut block_packs = 0u32;
        let mut i = range.start;
        while i < range.end && block_packs < fuel.max_slp_packs_per_block {
            if consumed_store[i]
                || view.op(i) != Op::Store
                || view.flags(i).contains(Flags::VOLATILE)
            {
                i += 1;
                continue;
            }
            let mut o0 = view.operands(i);
            let v0 = o0.value().0;
            let dst_ptr = o0.value().0;
            let base_off = o0.offset();
            let elem_ty = view.ty(Value(v0));
            if !is_vectorizable_elem_ty(elem_ty) || !range.contains(&(v0 as usize)) {
                i += 1;
                continue;
            }
            let binop = view.op(v0 as usize);
            if !is_vectorizable_binop(binop, elem_ty) {
                i += 1;
                continue;
            }
            let elem_bytes = (elem_ty.bits(view.head.ptr_bits) / 8) as i32;
            let max_lanes = width.lanes_for(elem_ty.elem()).unwrap_or(2) as usize;
            let preferred_widths: &[usize] = match (max_lanes, elem_bytes) {
                (8, 4) => &[8, 4],
                (4, 8) => &[4, 2],
                (4, 4) => &[4],
                _ => &[2],
            };

            let mut matched: Option<SlpPack> = None;
            for &lanes in preferred_widths {
                let mut store_insts = [0usize; 8];
                let mut op_insts = [0usize; 8];
                let mut lhs_vals = [0u32; 8];
                let mut rhs_vals = [0u32; 8];
                let mut ok = true;
                let mut cursor = i;
                for lane in 0..lanes {
                    // Advance to next store: allow ONLY strictly pure, non-trapping, non-memory
                    // instructions between stores so delaying stores to the pack end never
                    // alters observable memory state or traps.
                    while cursor < range.end && view.op(cursor) != Op::Store {
                        if !is_pure_slp_crossable(view.op(cursor)) {
                            ok = false;
                            break;
                        }
                        cursor += 1;
                    }
                    if !ok || cursor >= range.end || consumed_store[cursor] {
                        ok = false;
                        break;
                    }
                    if view.flags(cursor).contains(Flags::VOLATILE) {
                        ok = false;
                        break;
                    }
                    let mut ok_s = view.operands(cursor);
                    let sv = ok_s.value().0;
                    let sp = ok_s.value().0;
                    let soff = ok_s.offset();
                    let Some(expected_off) = base_off.checked_add((lane as i32) * elem_bytes)
                    else {
                        ok = false;
                        break;
                    };
                    if sp != dst_ptr
                        || soff != expected_off
                        || view.ty(Value(sv)) != elem_ty
                        || !range.contains(&(sv as usize))
                        || view.op(sv as usize) != binop
                        || view.flags(sv as usize) != view.flags(v0 as usize)
                    {
                        ok = false;
                        break;
                    }
                    let mut op_o = view.operands(sv as usize);
                    let la = op_o.value().0;
                    let lb = op_o.value().0;
                    // Require all operands to precede the first packed store `i` (guaranteeing
                    // zero RAW/WAR memory hazards across packed stores).
                    if (la as usize) >= i || (lb as usize) >= i {
                        ok = false;
                        break;
                    }
                    store_insts[lane] = cursor;
                    op_insts[lane] = sv as usize;
                    lhs_vals[lane] = la;
                    rhs_vals[lane] = lb;
                    cursor += 1;
                }
                if ok {
                    // Ensure no intervening write between any contiguous load and the first store `i`.
                    let lhs_load =
                        check_contiguous_loads(view, &lhs_vals[..lanes], elem_ty, range.clone())
                            .filter(|_| {
                                let earliest = lhs_vals[..lanes]
                                    .iter()
                                    .copied()
                                    .min()
                                    .unwrap_or(0) as usize;
                                !(earliest..i).any(|k| is_mem_barrier_or_write(view.op(k)))
                            });
                    let rhs_load =
                        check_contiguous_loads(view, &rhs_vals[..lanes], elem_ty, range.clone())
                            .filter(|_| {
                                let earliest = rhs_vals[..lanes]
                                    .iter()
                                    .copied()
                                    .min()
                                    .unwrap_or(0) as usize;
                                !(earliest..i).any(|k| is_mem_barrier_or_write(view.op(k)))
                            });
                    matched = Some(SlpPack {
                        lanes,
                        elem_ty,
                        binop,
                        flags: view.flags(v0 as usize),
                        dst_ptr,
                        dst_base_off: base_off,
                        store_insts,
                        op_insts,
                        lhs_vals,
                        rhs_vals,
                        lhs_contig_load: lhs_load,
                        rhs_contig_load: rhs_load,
                    });
                    break;
                }
            }

            if let Some(pack) = matched {
                for &si in &pack.store_insts[..pack.lanes] {
                    consumed_store[si] = true;
                }
                let next_i = pack.store_insts[pack.lanes - 1] + 1;
                with alloc = alloc {
                    packs.push(pack);
                }
                block_packs += 1;
                i = next_i;
            } else {
                i += 1;
            }
        }
    }

    if packs.is_empty() {
        return Ok(None);
    }

    // Map the last store of each pack to its pack index so we emit the packed SIMD ops there
    // and drop all `lanes` scalar stores.
    let mut emit_pack_at = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_insts) },
        alloc,
    );
    let mut skip_inst = guard_vec(with alloc = alloc { Vec::from_elem(false, n_insts) }, alloc);
    for (p_idx, pack) in packs.as_slice().iter().enumerate() {
        emit_pack_at[pack.store_insts[pack.lanes - 1]] = p_idx as u32;
        for &si in &pack.store_insts[..pack.lanes] {
            skip_inst[si] = true;
        }
        // Drop scalar binary ops whose sole use was the packed store.
        for &oi in &pack.op_insts[..pack.lanes] {
            if use_count[oi] == 1 {
                skip_inst[oi] = true;
            }
        }
    }

    let mut writer = FuncWriter::from_tables(view, alloc);
    let mut block_map = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_blocks) },
        alloc,
    );
    let mut val_map = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, n_insts) },
        alloc,
    );
    let mut val_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_insts / 4 + 8) }, alloc);
    let mut blk_fixups = guard_vec(with alloc = alloc { Vec::with_capacity(n_blocks + 8) }, alloc);

    for b in 0..n_blocks {
        let new_b = writer.begin_block(view.block_kind(Block(b as u32)));
        block_map[b] = new_b.0;
        let range = view.block(Block(b as u32));
        for inst in range.start..range.end {
            if emit_pack_at[inst] != NONE_U32 {
                let pack = packs[emit_pack_at[inst] as usize];
                let vec_ty = Ty::vector(pack.elem_ty.elem(), pack.lanes as u32).ok_or(
                    StageBOptError::Malformed {
                        pass: "cpu_autovec_slp",
                        detail: "invalid SLP vector type",
                    },
                )?;
                let loc = view.locs[inst];
                let build_vec = |w: &mut FuncWriter<'a>,
                                 vals: &[u32],
                                 contig: Option<(u32, i32)>,
                                 vmap: &[u32]|
                 -> Value {
                    if let Some((ptr, off)) = contig {
                        return w.load(vec_ty, Flags::NONE, Value(vmap[ptr as usize]), off, 0, loc);
                    }
                    if vals.iter().all(|&v| v == vals[0]) {
                        return w.splat(vec_ty, Value(vmap[vals[0] as usize]), loc);
                    }
                    let mut vec_v = w.uninit(vec_ty, loc);
                    for (lane, &v) in vals.iter().enumerate() {
                        vec_v = w.insert(vec_v, Value(vmap[v as usize]), lane as u32, loc);
                    }
                    vec_v
                };
                let vl = build_vec(
                    &mut writer,
                    &pack.lhs_vals[..pack.lanes],
                    pack.lhs_contig_load,
                    &val_map,
                );
                let vr = build_vec(
                    &mut writer,
                    &pack.rhs_vals[..pack.lanes],
                    pack.rhs_contig_load,
                    &val_map,
                );
                let vres = writer.binary(pack.binop, pack.flags, vec_ty, vl, vr, loc);
                writer.store(
                    Flags::NONE,
                    vres,
                    Value(val_map[pack.dst_ptr as usize]),
                    pack.dst_base_off,
                    0,
                    loc,
                );
                continue;
            }
            if skip_inst[inst] {
                continue;
            }
            let v = writer.copy_inst_remapped(
                view,
                inst,
                None,
                |ov| val_map[ov as usize],
                |ob| block_map[ob as usize],
                |s| s,
                |r| r,
                |s| s,
                |a| a,
                |site, ov| with alloc = alloc { val_fixups.push((site, ov)) },
                |site, ob| with alloc = alloc { blk_fixups.push((site, ob)) },
            );
            val_map[inst] = v.0;
        }
    }

    for &(site, old_v) in val_fixups.as_slice() {
        writer.patch(site, val_map[old_v as usize]);
    }
    for &(site, old_b) in blk_fixups.as_slice() {
        writer.patch(site, block_map[old_b as usize]);
    }

    let count = packs.len() as u32;
    let func = writer.finish_verified("cpu_autovec_slp")?;
    Ok(Some((func, count)))
}

/// Runs the Stage B inner-loop + straight-line SLP CPU auto-vectorizer (production policy).
pub fn vectorize_stage_b<'a, D: LoopDependenceOracle>(
    view: View<'_>,
    width: TargetSimdWidth,
    oracle: &D,
    fuel: AutovecFuel,
    alloc: Alloc<'a>,
) -> Result<AutovecOutput<'a>, StageBOptError> {
    vectorize_stage_b_with_policy::<D, NoAutovecPlant>(view, width, oracle, fuel, alloc)
}

/// Parameterized entry point allowing DST planted-bug controls (`NoAutovecPlant` vs
/// `IgnoreRawDependencePlant`).
pub(crate) fn vectorize_stage_b_with_policy<'a, D: LoopDependenceOracle, P: AutovecPlantPolicy>(
    view: View<'_>,
    width: TargetSimdWidth,
    oracle: &D,
    fuel: AutovecFuel,
    alloc: Alloc<'a>,
) -> Result<AutovecOutput<'a>, StageBOptError> {
    let (output, stats) = vectorize_changes::<D, P>(view, width, oracle, fuel, alloc)?;
    Ok(AutovecOutput {
        changed: output.is_some(),
        func: output.unwrap_or_else(|| view.to_func_in(alloc)),
        stats,
    })
}

pub(super) fn vectorize_changes<'a, D: LoopDependenceOracle, P: AutovecPlantPolicy>(
    view: View<'_>,
    width: TargetSimdWidth,
    oracle: &D,
    fuel: AutovecFuel,
    alloc: Alloc<'a>,
) -> super::PassResult<'a, AutovecStats> {
    verify_in(view, alloc).map_err(|error| StageBOptError::Verify {
        pass: "cpu_autovec_entry",
        error,
    })?;

    let mut current: Option<Func<Alloc<'a>>> = None;
    let mut stats = AutovecStats::default();

    // 1. Inner-loop auto-vectorization (up to `max_loops_per_func` countable loops).
    let mut vectorized_headers = guard_vec(with alloc = alloc { Vec::new() }, alloc);
    for _ in 0..fuel.max_loops_per_func {
        let cur_view = current.as_ref().map_or(view, Func::view);
        let cfg = CfgAnalysis::build(&cur_view, alloc);
        let loops = cfg.loops(alloc);

        let mut next_plan: Option<VectorLoopPlan> = None;
        for &h in &cfg.rpo {
            if !loops.is_header(h) {
                continue;
            }
            if vectorized_headers.as_slice().contains(&h) {
                continue;
            }
            if let Some(plan) =
                analyze_inner_loop::<D, P>(cur_view, &cfg, h, width, oracle, fuel, alloc)
            {
                next_plan = Some(plan);
                break;
            }
        }
        let Some(plan) = next_plan else {
            break;
        };
        let (next_func, scalar_header_new, new_vec_header) =
            apply_loop_vectorization(cur_view, &plan, &mut vectorized_headers, alloc)?;
        current = Some(next_func);
        // Mark both the original scalar tail header and the newly appended vector header so
        // neither is re-vectorized on subsequent iterations.
        with alloc = alloc {
            vectorized_headers.push(scalar_header_new);
            vectorized_headers.push(new_vec_header);
        }
        stats.autovec_loops_vectorized = stats.autovec_loops_vectorized.saturating_add(1);
    }

    // 2. Straight-line SLP packing on straight-line basic blocks.
    let active = current.as_ref().map_or(view, Func::view);
    if let Some((after_slp, slp_packs)) = slp_vectorize_func(active, width, fuel, alloc)? {
        current = Some(after_slp);
        stats.autovec_slp_packs = slp_packs;
    }

    Ok((current, stats))
}
