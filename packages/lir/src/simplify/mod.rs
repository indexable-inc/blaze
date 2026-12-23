//! The linear simplify stage (docs/plan/design/backend-next.md, D100 point 1): blaze's own
//! LIR-to-LIR passes in front of the Fast tier, each one walk. After the trivial inliner has
//! spliced `next` or `deref` in, the `Option`, the range and the iterator still live in stack
//! slots; these passes put them in values, propagate copies and constants, and drop dead code,
//! so the Fast tier's code keeps them in registers. Each pass is validated as a tier is:
//! evaluator equality on generated programs, and a planted wrong rewrite caught.
//!
//! - [`stack_promo()`]: bounded heap-to-stack promotion in the symbol-aware Opt pipeline.
//! - [`sroa`]: scalar replacement of slots whose address does not escape.
//! - `prop`: copy and constant propagation, folding by the evaluator's arithmetic ([`propagate`]).
//! - `dce`: dead code and trivial branches ([`dead`]), and the rewrite every pass makes its output with.
//! - `stage`: [`simplify`], the inliner, `scalar_replace`, `propagate` and `dead`, once each.

use core::fmt;

use crate::{AlgebraicLaws, BuildError, Flags, Op, Ty, VerifyError, View};
use blaze_ids::ContentId;
use crate::body::{Bodies, BodyId};
use crate::func::{ParamKind, RefId, RefKind, RefRec, SigId};
use crate::{guard_filled as scratch_filled, scratch_vec};

#[cfg(test)]
use crate::tests::must_ok;

/// Domain for the versioned encoding of an algebraic law certificate.
pub const ALGEBRAIC_LAW_CERT_DOMAIN: &str = "blaze v1 algebraic-law-cert";

/// Bind a verifier's witness to the exact call subject, law bits and optional identity.
pub fn algebraic_law_cert_digest(
    callee: ContentId,
    laws: AlgebraicLaws,
    identity_const: Option<u64>,
    witness_digest: [u8; 32],
) -> [u8; 32] {
    let mut hasher = blaze_blake3::Hasher::new_derive_key(ALGEBRAIC_LAW_CERT_DOMAIN);
    hasher.update(&callee.0);
    hasher.update(&[laws.bits()]);
    if let Some(value) = identity_const {
        hasher.update(&[1]);
        hasher.update(&value.to_le_bytes());
    } else {
        hasher.update(&[0]);
    }
    hasher.update(&witness_digest);
    hasher.finalize()
}

/// Evidence for one verified function and the exact identity bit pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallAlgebraicSpec {
    callee: ContentId,
    laws: AlgebraicLaws,
    identity_const: Option<u64>,
    proof_digest: [u8; 32],
}

impl CallAlgebraicSpec {
    /// Validate the structural binding of the witness to the callee, laws and identity.
    ///
    /// `blaze-lir` has no Cargo dependency on `blaze-verify`. The trusted verifier
    /// `blaze-verify::VerifiedLawSet::algebraic_law_cert` mints the
    /// `(witness_digest, cert_digest)` pair using the shared [`ALGEBRAIC_LAW_CERT_DOMAIN`].
    /// The verifier remains responsible for proving the laws.
    pub fn verified(
        callee: ContentId,
        laws: AlgebraicLaws,
        identity_const: Option<u64>,
        witness_digest: [u8; 32],
        cert_digest: [u8; 32],
    ) -> Option<Self> {
        if (!laws.is_empty() && witness_digest == [0; 32])
            || cert_digest != algebraic_law_cert_digest(callee, laws, identity_const, witness_digest)
        {
            return None;
        }
        Some(Self { callee, laws, identity_const, proof_digest: witness_digest })
    }

    pub const fn callee(self) -> ContentId { self.callee }
    pub const fn laws(self) -> AlgebraicLaws { self.laws }

    /// Derive usable identity sides without changing the certified bits.
    fn rewrite_laws(self) -> AlgebraicLaws {
        let laws = self.laws;
        if self.identity_const.is_none() {
            return laws.without(AlgebraicLaws::IDENTITY);
        }
        if laws.contains(AlgebraicLaws::COMMUTATIVE)
            && (laws.contains(AlgebraicLaws::LEFT_IDENTITY) || laws.contains(AlgebraicLaws::RIGHT_IDENTITY))
        {
            return laws | AlgebraicLaws::IDENTITY;
        }
        laws
    }

    pub const fn identity_const(self) -> Option<u64> { self.identity_const }
    pub const fn proof_digest(self) -> [u8; 32] { self.proof_digest }
}

#[derive(Clone, Copy)]
struct CallScope<'a> {
    ops: &'a [u8],
    refs: &'a [RefRec],
    root: BodyId,
    bodies: &'a dyn Bodies,
}

/// Keep rows in content order for logarithmic lookup. Duplicate subjects
/// grant no laws. Bind the table with [`Self::for_body`] for standalone passes.
#[derive(Clone, Copy)]
pub struct AlgebraicLawTable<'a> {
    rows: &'a [CallAlgebraicSpec],
    sorted: bool,
    scope: Option<CallScope<'a>>,
}

impl fmt::Debug for AlgebraicLawTable<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("AlgebraicLawTable")
            .field("rows", &self.rows)
            .field("root", &self.scope.map(|scope| scope.root))
            .finish()
    }
}

impl<'a> AlgebraicLawTable<'a> {
    pub const EMPTY: Self = Self { rows: &[], sorted: true, scope: None };

    pub fn new(rows: &'a [CallAlgebraicSpec]) -> Self {
        let sorted = rows.iter().zip(rows.iter().skip(1)).all(|(a, b)| a.callee <= b.callee);
        Self { rows, sorted, scope: None }
    }

    /// Bind the caller's identity to the borrowed code and reference columns.
    /// Rebind for each root. Two roots can share the exact same LIR storage,
    /// in which case only the caller can distinguish them.
    pub fn for_body<'b>(
        self, view: View<'b>, root: BodyId, bodies: &'b dyn Bodies,
    ) -> AlgebraicLawTable<'b> where 'a: 'b {
        AlgebraicLawTable {
            rows: self.rows, sorted: self.sorted,
            scope: Some(CallScope { ops: view.ops, refs: view.refs, root, bodies }),
        }
    }

    pub const fn is_empty(self) -> bool {
        self.rows.is_empty()
    }

    pub fn lookup(self, callee: ContentId) -> Option<CallAlgebraicSpec> {
        if self.sorted {
            let first = self.rows.partition_point(|row| row.callee < callee);
            let (row, rest) = self.rows.get(first..)?.split_first()?;
            return (row.callee == callee && !rest.first().is_some_and(|r| r.callee == callee))
                .then_some(*row);
        }
        let mut rows = self.rows.iter().filter(|row| row.callee == callee);
        let row = *rows.next()?;
        rows.next().is_none().then_some(row)
    }

    /// Shared gate for graph rewrites, tree formation and reduction planning.
    fn binary(self, view: &View<'_>, inst: usize) -> Option<(CallAlgebraicSpec, RefId, [u32; 2])> {
        if self.is_empty() || view.op(inst) != Op::Call || !view.flags(inst).contains(Flags::PURE) {
            return None;
        }
        let at = to_idx(*view.data.get(inst)?);
        let &[callee, sig, 2, left, right, ..] = view.extra.get(at..)? else { return None };
        let scope = self.scope?;
        let reference = RefId(callee);
        if !core::ptr::eq(scope.ops, view.ops) || !core::ptr::eq(scope.refs, view.refs)
            || RefKind::from_word(view.try_reference(reference)?.kind) != Some(RefKind::Func)
        {
            return None;
        }
        let spec = self.lookup(scope.bodies.callee_content(scope.root, reference)?)?;
        let sig = view.try_sig(SigId(sig))?;
        let ty = Ty(*view.tys.get(inst)?);
        if spec.laws.is_empty() || sig.bits != 0 || sig.params.len() != 2 || sig.rets.len() != 1
            || !ty.is_scalar() || !(ty.is_int() || ty.is_float())
            || !sig.params.iter().chain(sig.rets).all(|p| p.kind == ParamKind::Value.to_byte() && p.ty == ty.0)
            // A new intermediate might violate a narrower argument domain.
            || sig.params.iter().any(|p| view.facts(p).is_some_and(|facts| facts.range != 0))
            || view.tys.get(to_idx(left)) != Some(&ty.0) || view.tys.get(to_idx(right)) != Some(&ty.0)
        {
            return None;
        }
        Some((spec, reference, [left, right]))
    }
}

impl Default for AlgebraicLawTable<'_> {
    fn default() -> Self {
        Self::EMPTY
    }
}

impl<T> AsMut<[T]> for crate::GuardedVec<'_, T> {
    fn as_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

#[cfg(any(test, feature = "cert"))]
use blaze_own::{Alloc, DropWith, cap, replace_linear};

/// Bridge the explicit allocator to the capability-free `fmt::Write` trait.
#[cfg(any(test, feature = "cert"))]
struct CapStrWriter<'a>(cap::String, Alloc<'a>);

#[cfg(any(test, feature = "cert"))]
impl CapStrWriter<'_> {
    fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

#[cfg(any(test, feature = "cert"))]
impl fmt::Write for CapStrWriter<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        with alloc = self.1 { self.0.push_str(s) };
        Ok(())
    }
}

#[cfg(any(test, feature = "cert"))]
impl Drop for CapStrWriter<'_> {
    fn drop(&mut self) {
        replace_linear(&mut self.0, cap::String::new()).drop_with(self.1);
    }
}

#[cfg(any(test, feature = "cert"))]
fn cap_str_writer<'a>(alloc: Alloc<'a>, capacity: usize) -> CapStrWriter<'a> {
    let buf = with alloc = alloc { cap::String::with_capacity(capacity) };
    CapStrWriter(buf, alloc)
}

#[cfg(any(test, feature = "cert"))]
fn cert_text<'a>(alloc: Alloc<'a>, args: fmt::Arguments<'_>) -> blaze_cert::Guarded<'a, cap::String> {
    let mut text = with alloc = alloc { blaze_cert::Guarded::from_str("") };
    blaze_own::text::format_into(&mut text, args);
    text
}

pub mod aegraph;
pub mod alias;
pub mod amac;
pub mod bce;
pub mod bce_hoist;
#[cfg(any(test, feature = "cert"))]
pub mod cert_validate;
#[cfg(any(test, feature = "cert"))]
pub mod certified_opt;
pub mod coldsplit;
pub mod coro_opt;
mod counted;
pub(crate) mod dce;
mod decode;
pub mod devirt;
#[path = "escape.rs"]
mod escape_analysis;

/// The Opt emitter resolves external names before bulk-memory scalarization and SROA.
/// A bare LIR view only carries reference indices, so the linear stage cannot
/// distinguish an allocation from an arbitrary pointer-returning call.
pub mod escape {
    use core::alloc::Allocator;

    use super::SimplifyError;
    pub(crate) use super::escape_analysis::escape_sources;
    pub use super::escape_analysis::{
        AllocRole, EscapeOutput, EscapeStats, EscapeSummary, summarize_escape,
    };
    use super::stack_promo::{StackAllocRole, stack_promo};
    use crate::View;

    /// Preserve the emitter's counters. For zeroing allocators or per-reason
    /// refusal counts, use [`super::stack_promo::stack_promo`] directly.
    pub fn promote_heap_to_stack<A: Allocator + Copy>(
        view: View<'_>,
        classify_ref: impl Fn(u32) -> AllocRole,
        alloc: A,
    ) -> Result<EscapeOutput<A>, SimplifyError> {
        // Callers can explicitly classify a size-only allocator. The symbol
        // classifier does not grant that role to malloc by name.
        // Reject extra allocator or context arguments for either ABI.
        let classify = |id, arity| {
            let role = classify_ref(id);
            let expected = match role {
                AllocRole::Alloc { size_arg: 0, align_arg: None } => arity == 1,
                AllocRole::Alloc { size_arg: 0, align_arg: Some(1) } => arity == 2,
                AllocRole::Dealloc { ptr_arg: 0 } => arity == 1 || arity == 3,
                AllocRole::Alloc { .. } | AllocRole::Dealloc { .. }
                | AllocRole::EscapingCall | AllocRole::NonEscapingCall => false,
            };
            StackAllocRole::Ordinary(if expected { role } else { AllocRole::EscapingCall })
        };
        let out = stack_promo(view, classify, alloc)?;
        Ok(EscapeOutput {
            func: out.func,
            stats: EscapeStats {
                allocations_analyzed: out.stats.candidates,
                promoted_to_stack: out.stats.promoted,
                deallocs_elided: out.stats.deallocs_elided,
            },
        })
    }
}
pub mod gemm;
pub mod heapfwd;
pub mod ifconv;
pub mod jump_thread;
pub mod licm;
pub mod loopnest;
pub mod mach_egraph;
pub mod memssa;
pub mod modiv;
pub mod modulo_sched;
pub mod prefetch;
mod prop;
mod reassoc;
pub mod reg_budget;
pub mod rules;
pub mod rvsdg;
pub mod sched;
pub mod semproof;
pub mod simd_idioms;
pub mod slp;
pub mod soa;
pub mod sroa;
pub mod stack_color;
pub mod stack_promo;
mod stage;
pub mod stream_fusion;
pub mod superopt;
pub mod taildup;
pub mod unroll;
pub mod unswitch;
#[cfg(any(test, feature = "eval"))]
pub mod validate;
pub mod value_info;
pub mod vectorize;

pub use aegraph::{AegraphOpts, AegraphOutput, AegraphStats, EClassId, aegraph_optimize, aegraph_optimize_with_laws};
pub use alias::{
    BaseObj, LoopExtent, LoopMemAccess, SlabPtr, base_obj_of, decompose_slab_ptr,
    may_alias_base_objs, provably_noalias_bases, provably_noalias_bases_with_escape,
    provably_noalias_loop_accesses, provably_noalias_loop_accesses_with_escape, ptr_root,
};
pub use amac::{AmacOpts, AmacOutput, AmacStats, interleave_amac_loops};
pub use bce::{BceOutput, BceStats, eliminate_redundant_checks};
pub use bce_hoist::{BceHoistOpts, BceHoistOutput, BceHoistStats, hoist_loop_bounds_checks};
#[cfg(any(test, feature = "cert"))]
pub use cert_validate::{
    BvTranslationCert, BvTranslationVerdict, CertLowerError, CertValidateOpts, LirCertOutcome,
    LirProofCert, certify_lir_equivalence, lower_lir_to_cic, validate_pass_bv_lrat,
};
#[cfg(any(test, feature = "cert"))]
pub use certified_opt::{RewriteRuleReport, verify_optimizer_rewrite_suite};
pub use coldsplit::{ColdSplitOutput, ColdSplitStats, RpoOrderOutput, partition_cold_blocks, reorder_blocks_rpo};
pub use coro_opt::{
    CoroFramePlan, CoroFrameSlot, CoroFrameStats, pack_coroutine_frame_colored,
};
pub use dce::{coalesce_cfg, dead, dead_strip_assumes};
pub use devirt::{
    DevirtOutput, DevirtStats, IndirectTarget, VtableMethodOffset, VtableSlotOffset,
    find_vtable_load_slot, speculative_devirt,
};
// LTO has its own interprocedural escape summaries and larger layout budget.
pub use escape_analysis::{
    AllocRole, EscapeOutput, EscapeStats, EscapeSummary, promote_heap_to_stack, summarize_escape,
};
pub use gemm::{
    GemmOpts, GemmOutput, GemmStats, SME2_GEMM_F32_INTRINSIC, SME2_GEMM_F64_INTRINSIC,
    SME2_GEMM_I8_I32_INTRINSIC, SME2_GEMM_U8_U32_INTRINSIC, optimize_gemm_loops,
};
pub use heapfwd::{HeapFwdCallRole, HeapFwdOutput, HeapFwdStats, forward_readonly_heap_clones};
pub use ifconv::{IfConvOutput, IfConvStats, if_convert};
pub use jump_thread::thread_jumps;
pub use licm::hoist_loop_invariants;
pub use modiv::{ModIvOutput, ModIvStats, reduce_mod_ivs};
pub use loopnest::{LoopNestOutput, LoopNestStats, fuse_adjacent_loops, interchange_and_tile_loops};
pub use mach_egraph::{
    AppleM5PortModel, CacheDecodeError, CacheEncodeError, CachedRewrite, MachEGraphOpts, MachEGraphOutput, MachEGraphStats,
    SuperoptCache, optimize_mach_egraph,
};
pub use memssa::{
    AliasAnalysis, MemLoc, MemNodeKind, MemSsaGraph, MemSsaOutput, MemSsaStats, MemVersion,
    SlotEscape, optimize_memssa,
};
pub use modulo_sched::{ModuloSchedOpts, ModuloSchedOutput, ModuloSchedStats, NotPipelined, swing_modulo_schedule};
pub use prefetch::{
    PREFETCH_READ_L1_INTRINSIC, PrefetchOutput, PrefetchStats, build_fast_utoa_u64, build_swisstable_probe_16b,
    insert_software_prefetch,
};
pub use prop::{Plant, propagate, propagate_planted};
pub use reassoc::{reassociate, reassociate_with_laws};
pub use reg_budget::{
    OpportunisticInlineSite, RegBudget, SsaRegPlan, op_latency_cycles, plan_ssa_regalloc,
    visit_opportunistic_inline_sites,
};
pub use rvsdg::{PortCostModel, RegionCost, RvsdgOutput, RvsdgStats, co_optimize_regions};
pub use sched::{SchedOutput, SchedStats, schedule_dag};
#[cfg(any(test, feature = "cert"))]
pub use semproof::CertifiedParamProof;
pub use semproof::{
    ParamProof, SemProofOutput, SemProofStats, apply_semantic_proofs,
    apply_semantic_proofs_auto, extract_param_proofs_from_view,
};
pub use simd_idioms::{
    A64_CRC32B_INTRINSIC, A64_CRC32CB_INTRINSIC, A64_CRC32CX_INTRINSIC, A64_CRC32X_INTRINSIC, NEON_SDOT_INTRINSIC,
    NEON_TBL16_INTRINSIC, NEON_TBL64_INTRINSIC, NEON_UDOT_INTRINSIC, SimdIdiomOpts, SimdIdiomOutput, SimdIdiomStats,
    emit_sort4_network, emit_sort4_values, emit_sort8_network, emit_sort8_values, lower_byte_lut_loops,
    lower_crc32_table_loops, lower_dotprod_loops, lower_simd_idioms, lower_sorting_networks,
};
pub use slp::{MemchrOutput, MemchrStats, SlpOutput, SlpStats, slp_vectorize, vectorize_memchr_loops};
pub use soa::{SoaOutput, SoaStats, rewrite_local_aos_to_soa};
pub use sroa::scalar_replace;
pub use stack_promo::{StackAllocRole, StackPromoOutput, StackPromoStats, stack_promo};
pub use stage::{TrapOrigin, bind_traps, restore_traps, simplify, simplify_linear, simplify_with_laws};
pub use stream_fusion::{StreamFusionOutput, StreamFusionStats, fuse_streams};
pub use superopt::{AArch64MicroArch, SuperoptOpts, SuperoptOutput, SuperoptStats, superopt_a64};
pub use taildup::{TailDupOutput, TailDupStats, tail_duplicate_dispatch};
pub use unroll::{
    NotRotated, RotateDeclines, RotateOutput, RotateStats, UnrollOutput, UnrollStats, rotate_loops,
    unroll_scalar_loops,
};
pub use unswitch::{UnswitchOutput, UnswitchStats, unswitch_loops};
#[cfg(any(test, feature = "eval"))]
pub use validate::{
    Counterexample, OutcomeSummary, ValidationOpts, ValidationReport, prove_i8_rewrite_exact, validate_equivalence,
};
pub use vectorize::{
    ParallelCallReduction, ReductionOrder, VectorizeOutput, VectorizeStats,
    auto_vectorize_loops, auto_vectorize_loops_with_width, recognize_parallel_call_reductions,
    vectorize_iv_div_loops,
};

#[cfg(test)]
mod diff_fuzz_tests;
#[cfg(test)]
mod functional_opt_tests;
#[cfg(test)]
mod heapfwd_tests;
#[cfg(test)]
mod modiv_tests;
#[cfg(test)]
mod prop_tests;
#[cfg(test)]
mod reassoc_tests;
#[cfg(test)]
mod sound_tests;
#[cfg(test)]
mod sroa_tests;

#[cfg(test)]
fn defined_param(ty: crate::Ty) -> crate::builder::Param {
    let mut param = crate::builder::Param::of(ty);
    param.facts.bits = crate::func::ParamFactsRec::NOUNDEF;
    param
}

#[inline]
fn to_idx(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

/// Passes that use zero as the sentinel for a non-representable index.
#[inline]
fn idx_or_zero(v: u32) -> usize {
    usize::try_from(v).unwrap_or(0)
}

#[inline]
fn to_u32(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
const fn trunc_u32(v: u64) -> u32 {
    let [b0, b1, b2, b3, ..] = v.to_le_bytes();
    u32::from_le_bytes([b0, b1, b2, b3])
}

#[inline]
fn trunc_u64(v: u128) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = v.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])
}

#[inline]
fn at<T: Copy + Default>(s: &[T], i: usize) -> T {
    s.get(i).copied().unwrap_or_default()
}

#[inline]
fn at_u32(s: &[u32], i: usize) -> u32 {
    at(s, i)
}

#[inline]
fn at_u16(s: &[u16], i: usize) -> u16 {
    at(s, i)
}

#[inline]
fn set_at<T>(s: &mut [T], i: usize, v: T) {
    if let Some(slot) = s.get_mut(i) {
        *slot = v;
    }
}

/// Why a simplify pass made no function. Every variant is a failure (a bug of the pass, or a form
/// or size it does not take); "the pass does not apply" is never an `Err`: a pass says it with
/// `Ok` and its stats at zero. `Copy`, so the tiers' errors can carry it whole (blaze-emit
/// `EmitError::Pass`, blaze-tier `TierError::Pass`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SimplifyError {
    /// A builder the pass drove refused what it was given.
    Build(BuildError),
    /// The pass's output is not LIR: a bug of the pass, named by the verifier's rule.
    Verify(VerifyError),
    /// Instruction `inst` of the input is a form the pass does not take, or the output would
    /// not fit LIR's columns: `what` says which.
    Refused { inst: usize, what: &'static str },
}

impl fmt::Display for SimplifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SimplifyError::Build(error) => write!(f, "the simplified function: {error}"),
            SimplifyError::Verify(error) => write!(f, "the simplified function is not LIR: {error}"),
            SimplifyError::Refused { inst, what } => {
                write!(f, "instruction {inst}: the simplify stage refuses {what}")
            }
        }
    }
}

impl SimplifyError {
    pub(super) fn allocation(inst: usize, table: &'static str, cause: blaze_own::AllocFailure) -> Self {
        Self::Build(BuildError::Allocation { inst, table, cause })
    }
}

// Stable TryReserveError is opaque and not Copy. Choose the geometric growth
// target here so the exact failed layout survives in the tier error.
#[inline]
pub(super) fn reserve_column<T, A: core::alloc::Allocator>(
    column: &mut alloc::vec::Vec<T, A>,
    count: usize,
    inst: usize,
    table: &'static str,
) -> Result<(), SimplifyError> {
    let len = column.len();
    if count <= column.capacity() - len {
        return Ok(());
    }
    let what = core::any::type_name::<T>();
    let overflow = || SimplifyError::allocation(inst, table, blaze_own::AllocFailure::CapacityOverflow {
        what, len, additional: count,
    });
    let minimum = if core::mem::size_of::<T>() == 1 { 8 } else { 4 };
    let target = len.checked_add(count).ok_or_else(overflow)?.max(column.capacity().saturating_mul(2)).max(minimum);
    let Ok(layout) = core::alloc::Layout::array::<T>(target) else {
        return Err(overflow());
    };
    if column.try_reserve_exact(target - len).is_err() {
        return Err(SimplifyError::allocation(inst, table, blaze_own::AllocFailure::Refused { what, layout }));
    }
    Ok(())
}

impl core::error::Error for SimplifyError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Build(error) => Some(error),
            Self::Verify(error) => Some(error),
            Self::Refused { .. } => None,
        }
    }
}
