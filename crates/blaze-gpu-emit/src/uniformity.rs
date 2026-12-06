//! WGSL-grade GPU uniformity and convergence analysis (`uniformity.rs`).
//!
//! Prevents GPU warp / SIMD-group / workgroup barrier deadlocks by proving that every convergent
//! operation (`Op::GpuBarrier`, `Op::SubgroupOp`, `Op::GpuDeriv`, implicit-LOD `Op::TexSample`,
//! and convergent `Op::Call` / `Op::CallIndirect`) executes only in sufficiently uniform control
//! flow.
//!
//! Closes key soundness gaps beyond basic CFG convergence:
//! 1. **Non-terminating / exit-less branch post-dominator soundness:** if a divergent branch `B`
//!    is itself unreachable from `virtual_exit` or has ANY successor with
//!    `!postdom.is_reachable(succ)` (reaches an exit-less loop/SCC), its reconvergence point is
//!    treated as `virtual_exit` (`NONE`), tainting every block reachable from any successor of `B`.
//! 2. **Direct branch-to-merge block-parameter tainting:** outgoing edges of `Op::Br` and
//!    `Op::Switch` propagate `val_u[arg].join(branch_lvl)` (not merely `b_lvl`) onto target block
//!    parameters.
//! 3. **Mutable memory & `AddrSpaceCast` provenance tainting:** loads/atomics from mutable memory
//!    (`AddrSpace::Global`, `AddrSpace::Shared`, `AddrSpace::Local`, `AddrSpace::Generic`) — or
//!    through any `Op::AddrSpaceCast` / `Op::PtrAdd` / `Op::Select` / block-param provenance chain
//!    originating in a mutable address space — are conservatively tainted [`Uniformity::Varying`],
//!    while loads from pure `AddrSpace::Constant` / `AddrSpace::Param` at a uniform address remain
//!    [`Uniformity::Uniform`].
//! 4. **Interprocedural RPO uniformity ([`analyze_module_uniformity`]):** computes bottom-up
//!    [`CalleeUniformitySummary`] records over `Conv::GpuDevice` helpers (handling cycles
//!    conservatively via Tarjan SCC fixed-point), enabling precise `required_cf`,
//!    `param_required[0..8]`, and return-uniformity checking at `Op::Call` sites.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators.

use core::alloc::Allocator;

use blaze_fixed::planted::{NoPlant, Planted};
use blaze_lir::{
    AddrSpace, Block, GpuBuiltinKind, Op, SubgroupKind, TexSampleKind, Ty, View,
    cfg::CfgAnalysis,
    func::{Conv, FnAttrs, NONE, SigId},
    gpu_barrier,
    op::{Field, Layout, Word, walk},
};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

use crate::{
    plant::SafetyPlant,
    safe_kernel::{GpuSafetyError, GpuSafetyPolicy},
};

/// 3-level GPU uniformity lattice ordered `Uniform < SubgroupUniform < Varying`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
#[repr(u8)]
pub enum Uniformity {
    /// Identical across every invocation in the workgroup.
    #[default]
    Uniform = 0,
    /// Identical across every invocation in a subgroup / warp / SIMD-group, may vary across subgroups.
    SubgroupUniform = 1,
    /// May vary per invocation (thread-ID builtins, mutable buffer loads, divergent branches).
    Varying = 2,
}

impl Uniformity {
    /// Lattice join (least upper bound).
    #[inline]
    pub const fn join(self, other: Self) -> Self {
        if (self as u8) >= (other as u8) { self } else { other }
    }

    #[inline]
    pub const fn is_uniform(self) -> bool {
        matches!(self, Self::Uniform)
    }

    #[inline]
    pub const fn is_subgroup_uniform(self) -> bool {
        matches!(self, Self::Uniform | Self::SubgroupUniform)
    }

    #[inline]
    pub const fn is_varying(self) -> bool {
        matches!(self, Self::Varying)
    }
}

/// Combines two convergence requirements by taking the stricter (more uniform) requirement:
/// `Some(Uniform)` is stricter than `Some(SubgroupUniform)`, which is stricter than `None`.
#[inline]
pub const fn tighten_requirement(
    a: Option<Uniformity>,
    b: Option<Uniformity>,
) -> Option<Uniformity> {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(x), Some(y)) => {
            if (x as u8) <= (y as u8) { Some(x) } else { Some(y) }
        }
    }
}

/// Zero-allocation, `Copy` interprocedural uniformity summary for one `Conv::GpuDevice` callee.
///
/// Computed bottom-up by [`analyze_module_uniformity`] and supplied via
/// [`GpuSafetyPolicy::callee_summaries`] so [`verify_uniformity`] checks `Op::Call` sites
/// precisely instead of conservatively assuming every callee is workgroup-convergent and returns
/// `Varying`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CalleeUniformitySummary {
    /// Function reference id (`RefId.0`) matching the callee operand of `Op::Call`.
    pub callee: u32,
    /// Minimum control-flow uniformity required at every call site (`None` = non-convergent).
    pub required_cf: Option<Uniformity>,
    /// Per-parameter uniformity requirements for parameters `0..8` (`Some(u)` requires
    /// `arg_u.join(call_cf) <= u`).
    pub param_required: [Option<Uniformity>; 8],
    /// Intrinsic (argument-independent) uniformity of the callee's return value.
    pub ret_base: Uniformity,
    /// Bitmask over parameters `0..8` whose uniformity flows into the return value.
    pub ret_param_dep_mask: u8,
}

impl CalleeUniformitySummary {
    /// Bottom summary for a pure, non-convergent callee before analysis.
    #[inline]
    pub const fn pure(callee: u32) -> Self {
        Self {
            callee,
            required_cf: None,
            param_required: [None; 8],
            ret_base: Uniformity::Uniform,
            ret_param_dep_mask: 0,
        }
    }

    /// Conservative summary for an opaque or cyclic callee.
    #[inline]
    pub const fn conservative(callee: u32) -> Self {
        Self {
            callee,
            required_cf: Some(Uniformity::Uniform),
            param_required: [None; 8],
            ret_base: Uniformity::Varying,
            ret_param_dep_mask: 0,
        }
    }

    /// Monotone lattice join of two summaries for the same callee.
    #[inline]
    pub const fn merge(self, other: Self) -> Self {
        let mut param_required = [None; 8];
        let mut i = 0;
        while i < 8 {
            param_required[i] = tighten_requirement(self.param_required[i], other.param_required[i]);
            i += 1;
        }
        Self {
            callee: self.callee,
            required_cf: tighten_requirement(self.required_cf, other.required_cf),
            param_required,
            ret_base: self.ret_base.join(other.ret_base),
            ret_param_dep_mask: self.ret_param_dep_mask | other.ret_param_dep_mask,
        }
    }
}

#[inline]
fn find_callee_summary(
    summaries: &[CalleeUniformitySummary],
    callee: u32,
) -> Option<CalleeUniformitySummary> {
    summaries.iter().copied().find(|s| s.callee == callee)
}

#[inline]
fn is_readonly_space(space: AddrSpace) -> bool {
    matches!(space, AddrSpace::Constant | AddrSpace::Param)
}

#[inline]
fn is_subgroup_collapsing_op(view: View<'_>, at: usize, op: Op) -> bool {
    op == Op::SubgroupOp && {
        let mut o = view.operands(at);
        matches!(
            SubgroupKind::from_word(o.imm()),
            Some(
                SubgroupKind::Ballot
                    | SubgroupKind::BroadcastFirst
                    | SubgroupKind::ReduceAdd
                    | SubgroupKind::ReduceMin
                    | SubgroupKind::ReduceMax
            )
        )
    }
}

/// Computes per-instruction mutable-address-space pointer provenance via a bounded RPO fixpoint.
///
/// Returns `ptr_mut[v] == true` whenever pointer SSA value `v` is in a mutable address space
/// (`Global`/`Shared`/`Local`/`Generic`), originates from an opaque/exposed pointer source, or
/// derives from a mutable pointer via `AddrSpaceCast`, `PtrAdd`, `Freeze`, `PtrWithAddr`,
/// `Select`, or CFG block-parameter edges.
fn compute_mutable_ptr_provenance<'id, A: Allocator>(
    view: View<'_>,
    cfg: &CfgAnalysis<&A>,
    alloc: &BrandedAlloc<'id, A>,
) -> UnmanagedVec<'id, bool> {
    let n_insts = view.len();
    let mut ptr_mut =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, bool>| v.free(alloc));
    ptr_mut.resize(alloc, n_insts, false);

    // 1. Seed directly mutable or opaque pointer definitions.
    for at in 0..n_insts {
        let ty = Ty(view.tys[at]);
        if !ty.is_ptr() {
            continue;
        }
        let op = view.op(at);
        let seed_mut = !is_readonly_space(ty.addr_space())
            || matches!(
                op,
                Op::FromExposed
                    | Op::Call
                    | Op::CallIndirect
                    | Op::Load
                    | Op::AtomicLoad
                    | Op::AtomicRmw
                    | Op::Cmpxchg
                    | Op::MaskedLoad
                    | Op::Gather
            );
        if seed_mut {
            ptr_mut.as_mut_slice()[at] = true;
        }
    }

    // 2. Monotone RPO fixpoint propagating mutable provenance through casts, GEPs, selects, and edges.
    let max_rounds = n_insts.saturating_add(4);
    for _ in 0..max_rounds {
        let mut changed = false;
        for &b_u32 in &cfg.rpo {
            let range = view.block(Block(b_u32));
            for at in range.start..range.end {
                let ty = Ty(view.tys[at]);
                if !ty.is_ptr() || ptr_mut.as_slice()[at] {
                    continue;
                }
                let op = view.op(at);
                let derived_mut = match op {
                    Op::AddrSpaceCast | Op::PtrAdd | Op::Freeze | Op::PtrWithAddr => {
                        let mut o = view.operands(at);
                        let src = o.value();
                        ptr_mut.as_slice()[src.index()]
                            || !is_readonly_space(view.ty(src).addr_space())
                    }
                    Op::Select => {
                        let mut o = view.operands(at);
                        let _cond = o.value();
                        let a = o.value();
                        let b = o.value();
                        ptr_mut.as_slice()[a.index()]
                            || ptr_mut.as_slice()[b.index()]
                            || !is_readonly_space(view.ty(a).addr_space())
                            || !is_readonly_space(view.ty(b).addr_space())
                    }
                    _ => false,
                };
                if derived_mut {
                    ptr_mut.as_mut_slice()[at] = true;
                    changed = true;
                }
            }

            let term = range.end.saturating_sub(1);
            let term_op = view.op(term);
            let mut propagate_ptr_edge = |target: blaze_lir::op::Target<'_>| {
                let params = view.params(target.block);
                for (arg, param_at) in target.args.iter().zip(params) {
                    if ptr_mut.as_slice()[arg.index()] && !ptr_mut.as_slice()[param_at] {
                        ptr_mut.as_mut_slice()[param_at] = true;
                        changed = true;
                    }
                }
            };
            match term_op {
                Op::Jump => {
                    let mut o = view.operands(term);
                    propagate_ptr_edge(o.target());
                }
                Op::Br => {
                    let mut o = view.operands(term);
                    let _cond = o.value();
                    propagate_ptr_edge(o.target());
                    propagate_ptr_edge(o.target());
                }
                Op::Switch => {
                    let mut o = view.operands(term);
                    let scr = o.value();
                    propagate_ptr_edge(o.target());
                    for (_words, t) in o.cases(scr) {
                        propagate_ptr_edge(t);
                    }
                }
                _ => {}
            }
        }
        if !changed {
            break;
        }
    }

    LinearGuard::dismiss(ptr_mut)
}

/// Zero-stored-allocator uniformity proof report for one GPU function.
#[blaze::linear]
pub struct UniformityReport<'id> {
    /// Proven uniformity of every LIR instruction / SSA value (`0..view.len()`).
    pub val_uniformity: UnmanagedVec<'id, Uniformity>,
    /// Proven control-flow uniformity of every basic block (`0..view.blocks()`).
    pub block_uniformity: UnmanagedVec<'id, Uniformity>,
    /// Number of convergent operations checked (`GpuBarrier`, `SubgroupOp`, `GpuDeriv`,
    /// implicit-LOD `TexSample`, convergent `Call`).
    pub convergent_ops_checked: u32,
    /// Number of verified workgroup/subgroup barriers (`Op::GpuBarrier`).
    pub uniform_barriers: u32,
}

impl<'id> UniformityReport<'id> {
    #[inline]
    pub fn value_uniformity(&self, inst: usize) -> Uniformity {
        self.val_uniformity.as_slice().get(inst).copied().unwrap_or(Uniformity::Varying)
    }

    #[inline]
    pub fn block_uniformity(&self, block: Block) -> Uniformity {
        self.block_uniformity.as_slice().get(block.index()).copied().unwrap_or(Uniformity::Varying)
    }

    /// Releases flat proof buffers back into `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.val_uniformity.free(alloc);
        self.block_uniformity.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for UniformityReport<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl core::fmt::Debug for UniformityReport<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("UniformityReport")
            .field("convergent_ops_checked", &self.convergent_ops_checked)
            .field("uniform_barriers", &self.uniform_barriers)
            .finish()
    }
}

/// Runs WGSL-grade uniformity and convergence verification on `view`.
pub fn verify_uniformity<'id, A: Allocator>(
    view: View<'_>,
    policy: GpuSafetyPolicy<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UniformityReport<'id>, GpuSafetyError> {
    verify_uniformity_planted(view, policy, NoPlant, alloc)
}

/// Planted-bug seam of [`verify_uniformity`] for negative control tests (Rule 43).
pub fn verify_uniformity_planted<'id, A: Allocator, P: Planted<SafetyPlant>>(
    view: View<'_>,
    policy: GpuSafetyPolicy<'_>,
    plant: P,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UniformityReport<'id>, GpuSafetyError> {
    let n_insts = view.len();
    let n_blocks = view.blocks();

    let mut val_u = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, Uniformity>| v.free(alloc));
    val_u.resize(alloc, n_insts, Uniformity::Uniform);
    let mut blk_u = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, Uniformity>| v.free(alloc));
    blk_u.resize(alloc, n_blocks, Uniformity::Uniform);

    if n_blocks == 0 || plant.has(SafetyPlant::SkipUniformityCheck) {
        return Ok(UniformityReport {
            val_uniformity: LinearGuard::dismiss(val_u),
            block_uniformity: LinearGuard::dismiss(blk_u),
            convergent_ops_checked: 0,
            uniform_barriers: 0,
        });
    }

    let sig = view.sig(SigId(view.head.sig));
    let conv = Conv::from_byte(sig.conv).ok_or(GpuSafetyError::UnsupportedConv(Conv::C))?;

    let raw_alloc = alloc.alloc();
    let cfg = CfgAnalysis::build(&view, raw_alloc);
    let postdom = CfgAnalysis::build_postdom(&view, raw_alloc);

    // Map each instruction to its owning block.
    let mut inst_block = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    inst_block.resize(alloc, n_insts, 0);
    for b in 0..n_blocks {
        let range = view.block(Block(b as u32));
        for at in range.start..range.end {
            inst_block.as_mut_slice()[at] = b as u32;
        }
    }

    let skip_mutable_taint = plant.has(SafetyPlant::SkipMutableLoadTaint);
    let skip_inf_loop_postdom_fix = plant.has(SafetyPlant::SkipInfiniteLoopPostdomFix);
    let skip_branch_edge_taint = plant.has(SafetyPlant::SkipBranchEdgeTaint);

    // Track mutable pointer provenance through `Op::AddrSpaceCast` / `Op::PtrAdd` / `Op::Select` / phis.
    let ptr_mut = LinearGuard::new(
        if skip_mutable_taint {
            UnmanagedVec::new()
        } else {
            compute_mutable_ptr_provenance(view, &cfg, alloc)
        },
        |v: UnmanagedVec<'id, bool>| v.free(alloc),
    );

    // 1. Seed initial value uniformities from entry params, GPU builtins, mutable loads, calls, and ray queries.
    let entry_params = view.params(Block(0));
    if matches!(conv, Conv::GpuVertex | Conv::GpuFragment) {
        // Per-vertex / per-fragment interpolated stage inputs (`@location(...)`) vary per invocation.
        for p_inst in entry_params {
            let p_ty = Ty(view.tys[p_inst]);
            if !p_ty.is_ptr() && !p_ty.elem().is_handle() {
                val_u.as_mut_slice()[p_inst] = Uniformity::Varying;
            }
        }
    }

    for at in 0..n_insts {
        let op = view.op(at);
        match op {
            Op::GpuBuiltin => {
                let mut o = view.operands(at);
                let u = match GpuBuiltinKind::from_word(o.imm()) {
                    Some(k) if k.is_workgroup_uniform() => Uniformity::Uniform,
                    Some(k) if k.is_subgroup_uniform() => Uniformity::SubgroupUniform,
                    _ => Uniformity::Varying,
                };
                val_u.as_mut_slice()[at] = u;
            }
            Op::Load | Op::AtomicLoad | Op::AtomicRmw | Op::Cmpxchg | Op::MaskedLoad | Op::Gather => {
                if !skip_mutable_taint {
                    let ptr_val = match op {
                        Op::AtomicRmw => {
                            let mut o = view.operands(at);
                            let _rmw = o.rmw();
                            o.value()
                        }
                        _ => {
                            let mut o = view.operands(at);
                            o.value()
                        }
                    };
                    let space = view.ty(ptr_val).addr_space();
                    let from_mutable = ptr_mut.as_slice().get(ptr_val.index()).copied().unwrap_or(false)
                        || !is_readonly_space(space);
                    if from_mutable {
                        // Mutable storage/shared/local/generic memory (or AddrSpaceCast thereof)
                        // can differ per thread/lane!
                        val_u.as_mut_slice()[at] = Uniformity::Varying;
                    }
                }
            }
            Op::SubgroupOp => {
                let mut o = view.operands(at);
                let kind = SubgroupKind::from_word(o.imm());
                let base = match kind {
                    Some(
                        SubgroupKind::Ballot
                        | SubgroupKind::BroadcastFirst
                        | SubgroupKind::ReduceAdd
                        | SubgroupKind::ReduceMin
                        | SubgroupKind::ReduceMax,
                    ) => Uniformity::SubgroupUniform,
                    _ => Uniformity::Varying,
                };
                val_u.as_mut_slice()[at] = base;
            }
            Op::Call => {
                if !Ty(view.tys[at]).is_none() {
                    let mut o = view.operands(at);
                    let callee = o.reference().0;
                    if let Some(summary) = find_callee_summary(policy.callee_summaries, callee) {
                        val_u.as_mut_slice()[at] = summary.ret_base;
                    } else {
                        val_u.as_mut_slice()[at] = Uniformity::Varying;
                    }
                }
            }
            Op::RayQuery | Op::CallIndirect => {
                if !Ty(view.tys[at]).is_none() {
                    val_u.as_mut_slice()[at] = Uniformity::Varying;
                }
            }
            _ => {}
        }
    }

    // 2. Bounded monotone RPO fixpoint (Rule 18): each value and block can rise at most twice (0 -> 1 -> 2).
    let max_rounds = (n_blocks + n_insts).saturating_mul(3).saturating_add(8);
    let mut work = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut visited = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    visited.resize(alloc, n_blocks, 0);
    let mut stamp = 0u32;
    let mut settled = false;

    for _round in 0..max_rounds {
        let mut changed = false;

        for &b_u32 in &cfg.rpo {
            let b = b_u32 as usize;
            let b_lvl = blk_u.as_slice()[b];
            let range = view.block(Block(b_u32));

            // 2a. Propagate SSA operand uniformities.
            for at in range.start..range.end {
                let op = view.op(at);
                if matches!(
                    op,
                    Op::Param
                        | Op::Iconst
                        | Op::IconstWide
                        | Op::Fconst
                        | Op::FconstWide
                        | Op::Vconst
                        | Op::Null
                        | Op::Uninit
                        | Op::GpuBuiltin
                ) {
                    continue;
                }
                let ty = Ty(view.tys[at]);
                if ty.is_none() {
                    continue;
                }

                let cur = val_u.as_slice()[at];
                let mut next = cur;

                if op == Op::Call {
                    let mut o = view.operands(at);
                    let callee = o.reference().0;
                    let _sig = o.sig();
                    let args = o.values();
                    if let Some(summary) = find_callee_summary(policy.callee_summaries, callee) {
                        next = next.join(summary.ret_base);
                        for (i, arg) in args.iter().enumerate() {
                            if i < 8 && (summary.ret_param_dep_mask & (1u8 << i)) != 0 {
                                next = next.join(val_u.as_slice()[arg.index()]);
                            }
                        }
                    } else {
                        next = Uniformity::Varying;
                    }
                } else if is_subgroup_collapsing_op(view, at, op) {
                    // Subgroup reductions / broadcasts in a uniform/subgroup-uniform block produce
                    // `SubgroupUniform` even from `Varying` lane inputs (all active lanes get the same result).
                    next = next.join(Uniformity::SubgroupUniform).join(b_lvl);
                } else {
                    let info = op.info();
                    match info.layout {
                        Layout::None => {}
                        Layout::Data(Field::Value) => {
                            let v = view.data[at] as usize;
                            if v < n_insts {
                                next = next.join(val_u.as_slice()[v]);
                            }
                        }
                        Layout::Data(_) => {}
                        Layout::Extra(fields) => {
                            let words = &view.extra[view.data[at] as usize..];
                            let vu_slice = val_u.as_slice();
                            let _ = walk::<()>(words, fields, ty, view.tys, &mut |w| {
                                if let Word::Value(v) = w
                                    && (v as usize) < vu_slice.len()
                                {
                                    next = next.join(vu_slice[v as usize]);
                                }
                                Ok(())
                            });
                        }
                    }
                }

                if next > cur {
                    val_u.as_mut_slice()[at] = next;
                    changed = true;
                }
            }

            // 2b. Propagate edge-argument uniformities into target block parameters.
            // For `Op::Br` and `Op::Switch`, include `branch_lvl` so direct divergent branches
            // into merge blocks taint target block parameters accurately.
            let term = range.end.saturating_sub(1);
            let term_op = view.op(term);
            let branch_lvl = if matches!(term_op, Op::Br | Op::Switch) {
                let mut o = view.operands(term);
                let cond = o.value();
                val_u.as_slice()[cond.index()].join(b_lvl)
            } else {
                b_lvl
            };
            let edge_lvl = if skip_branch_edge_taint { b_lvl } else { branch_lvl };

            let mut propagate_edge = |target: blaze_lir::op::Target<'_>| {
                let params = view.params(target.block);
                for (arg, param_at) in target.args.iter().zip(params) {
                    let next = val_u.as_slice()[arg.index()].join(edge_lvl);
                    if next > val_u.as_slice()[param_at] {
                        val_u.as_mut_slice()[param_at] = next;
                        changed = true;
                    }
                }
            };
            match term_op {
                Op::Jump => {
                    let mut o = view.operands(term);
                    propagate_edge(o.target());
                }
                Op::Br => {
                    let mut o = view.operands(term);
                    let _cond = o.value();
                    propagate_edge(o.target());
                    propagate_edge(o.target());
                }
                Op::Switch => {
                    let mut o = view.operands(term);
                    let scr = o.value();
                    propagate_edge(o.target());
                    for (_words, t) in o.cases(scr) {
                        propagate_edge(t);
                    }
                }
                _ => {}
            }

            // 2c. Control-dependence propagation via post-dominators for non-uniform `Br` / `Switch`.
            if matches!(term_op, Op::Br | Op::Switch) && branch_lvl > Uniformity::Uniform {
                // If `b` itself or ANY successor of `b` cannot reach `virtual_exit` (exit-less
                // loop / non-terminating SCC), `postdom.idom(b)` ignores the non-terminating path
                // and would falsely treat the terminating arm as a reconvergence merge! Treat
                // reconvergence as `NONE` (`virtual_exit`) so every block reachable from any
                // successor is tainted with `branch_lvl`.
                let has_non_terminating_succ = !postdom.is_reachable(b_u32)
                    || cfg.succs(b_u32).iter().any(|&s| !postdom.is_reachable(s));
                let ipdom = if has_non_terminating_succ && !skip_inf_loop_postdom_fix {
                    NONE
                } else {
                    postdom.idom(b_u32)
                };

                stamp = stamp.wrapping_add(1);
                if stamp == 0 {
                    visited.as_mut_slice().fill(0);
                    stamp = 1;
                }
                work.clear();
                for &succ in cfg.succs(b_u32) {
                    if succ != ipdom
                        && (succ as usize) < n_blocks
                        && visited.as_slice()[succ as usize] != stamp
                    {
                        visited.as_mut_slice()[succ as usize] = stamp;
                        work.push(alloc, succ);
                    }
                }
                while let Some(c) = work.pop() {
                    if branch_lvl > blk_u.as_slice()[c as usize] {
                        blk_u.as_mut_slice()[c as usize] = branch_lvl;
                        changed = true;
                    }
                    for &s in cfg.succs(c) {
                        if s != ipdom
                            && (s as usize) < n_blocks
                            && visited.as_slice()[s as usize] != stamp
                        {
                            visited.as_mut_slice()[s as usize] = stamp;
                            work.push(alloc, s);
                        }
                    }
                }
                // Block parameters at the reconvergence merge point receive values from divergent paths.
                if !skip_branch_edge_taint && (ipdom as usize) < n_blocks {
                    for p in view.params(Block(ipdom)) {
                        if branch_lvl > val_u.as_slice()[p] {
                            val_u.as_mut_slice()[p] = branch_lvl;
                            changed = true;
                        }
                    }
                }
            }
        }

        if !changed {
            settled = true;
            break;
        }
    }

    if !settled {
        return Err(GpuSafetyError::AnalysisLimitExceeded {
            what: "uniformity fixpoint did not converge within bound",
        });
    }

    // 3. Enforce convergence requirements at every reachable convergent operation.
    let fn_is_convergent = (view.head.attrs & FnAttrs::GPU_CONVERGENT) != 0;
    let skip_call_check = plant.has(SafetyPlant::SkipConvergentCallCheck);
    let mut convergent_ops_checked = 0u32;
    let mut uniform_barriers = 0u32;

    for at in 0..n_insts {
        let b = inst_block.as_slice()[at];
        if !cfg.is_reachable(b) {
            continue;
        }
        let op = view.op(at);
        if op == Op::Call {
            if skip_call_check {
                continue;
            }
            let mut o = view.operands(at);
            let callee = o.reference().0;
            let _sig = o.sig();
            let args = o.values();
            let actual_cf = blk_u.as_slice()[b as usize];

            if let Some(summary) = find_callee_summary(policy.callee_summaries, callee) {
                let mut req_cf = summary.required_cf;
                if policy.convergent_callees.contains(&callee) {
                    req_cf = tighten_requirement(req_cf, Some(Uniformity::Uniform));
                }
                let mut checked_any = false;
                if let Some(req) = req_cf {
                    checked_any = true;
                    if actual_cf > req {
                        return Err(GpuSafetyError::DivergentBarrier {
                            block: Block(b),
                            inst: at as u32,
                            op,
                            required: req,
                            actual: actual_cf,
                        });
                    }
                }
                for (i, arg) in args.iter().enumerate() {
                    if i < 8
                        && let Some(param_req) = summary.param_required[i]
                    {
                        checked_any = true;
                        let actual_arg = val_u.as_slice()[arg.index()].join(actual_cf);
                        if actual_arg > param_req {
                            return Err(GpuSafetyError::DivergentBarrier {
                                block: Block(b),
                                inst: at as u32,
                                op,
                                required: param_req,
                                actual: actual_arg,
                            });
                        }
                    }
                }
                if checked_any {
                    convergent_ops_checked = convergent_ops_checked.saturating_add(1);
                }
            } else {
                let is_marked = policy.convergent_callees.contains(&callee);
                if policy.treat_calls_as_convergent || fn_is_convergent || is_marked {
                    convergent_ops_checked = convergent_ops_checked.saturating_add(1);
                    if actual_cf > Uniformity::Uniform {
                        return Err(GpuSafetyError::DivergentBarrier {
                            block: Block(b),
                            inst: at as u32,
                            op,
                            required: Uniformity::Uniform,
                            actual: actual_cf,
                        });
                    }
                }
            }
            continue;
        }

        let required = match op {
            Op::GpuBarrier => {
                let imm = view.data[at];
                if (imm & gpu_barrier::SCOPE_MASK) == gpu_barrier::SCOPE_SUBGROUP {
                    Some(Uniformity::SubgroupUniform)
                } else {
                    Some(Uniformity::Uniform)
                }
            }
            Op::SubgroupOp | Op::GpuDeriv => Some(Uniformity::SubgroupUniform),
            Op::TexSample => {
                let mut o = view.operands(at);
                (TexSampleKind::from_word(o.imm()) == Some(TexSampleKind::Implicit))
                    .then_some(Uniformity::SubgroupUniform)
            }
            Op::CallIndirect => {
                if skip_call_check {
                    None
                } else {
                    Some(Uniformity::Uniform)
                }
            }
            _ => None,
        };

        if let Some(req) = required {
            convergent_ops_checked = convergent_ops_checked.saturating_add(1);
            let actual = blk_u.as_slice()[b as usize];
            if actual > req {
                return Err(GpuSafetyError::DivergentBarrier {
                    block: Block(b),
                    inst: at as u32,
                    op,
                    required: req,
                    actual,
                });
            }
            if op == Op::GpuBarrier {
                uniform_barriers = uniform_barriers.saturating_add(1);
            }
        }
    }

    Ok(UniformityReport {
        val_uniformity: LinearGuard::dismiss(val_u),
        block_uniformity: LinearGuard::dismiss(blk_u),
        convergent_ops_checked,
        uniform_barriers,
    })
}

/// Computes bottom-up interprocedural [`CalleeUniformitySummary`] records over a slice of
/// `(callee_ref_id, View)` GPU device functions using RPO dataflow and Tarjan SCC fixed-point
/// iteration (handling recursive call-graph cycles conservatively).
///
/// The returned `UnmanagedVec` preserves the exact length and ordering of `funcs`.
pub fn analyze_module_uniformity<'id, A: Allocator>(
    funcs: &[(u32, View<'_>)],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedVec<'id, CalleeUniformitySummary>, GpuSafetyError> {
    let n = funcs.len();
    let mut summaries = LinearGuard::new(
        UnmanagedVec::new(),
        |v: UnmanagedVec<'id, CalleeUniformitySummary>| v.free(alloc),
    );
    if n == 0 {
        return Ok(LinearGuard::dismiss(summaries));
    }

    summaries.reserve(alloc, n);
    for &(callee_id, _) in funcs {
        summaries.push(alloc, CalleeUniformitySummary::pure(callee_id));
    }

    let find_idx = |callee_id: u32| -> Option<usize> {
        funcs.iter().position(|&(id, _)| id == callee_id)
    };

    // 1. Build flat deduplicated CSR intra-module call graph + self-loop flags.
    let mut self_loop = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, bool>| v.free(alloc));
    self_loop.resize(alloc, n, false);
    let mut last_seen = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    last_seen.resize(alloc, n, NONE);
    let mut deg = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    deg.resize(alloc, n, 0);

    let mut total_edges = 0usize;
    for (u, &(_, view)) in funcs.iter().enumerate() {
        let u_u32 = u as u32;
        for at in 0..view.len() {
            if view.op(at) == Op::Call {
                let mut o = view.operands(at);
                let callee_id = o.reference().0;
                if let Some(v) = find_idx(callee_id) {
                    if v == u {
                        self_loop.as_mut_slice()[u] = true;
                    } else if last_seen.as_slice()[v] != u_u32 {
                        last_seen.as_mut_slice()[v] = u_u32;
                        deg.as_mut_slice()[u] = deg.as_slice()[u].saturating_add(1);
                        total_edges = total_edges.saturating_add(1);
                    }
                }
            }
        }
    }

    let mut edge_off = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    edge_off.reserve(alloc, n.saturating_add(1));
    let mut acc = 0u32;
    edge_off.push(alloc, 0);
    for d in deg.as_mut_slice().iter_mut() {
        let count = *d;
        *d = acc;
        acc = acc.saturating_add(count);
        edge_off.push(alloc, acc);
    }

    last_seen.as_mut_slice().fill(NONE);
    let mut edge_data = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    edge_data.resize(alloc, total_edges, NONE);
    for (u, &(_, view)) in funcs.iter().enumerate() {
        let u_u32 = u as u32;
        for at in 0..view.len() {
            if view.op(at) == Op::Call {
                let mut o = view.operands(at);
                let callee_id = o.reference().0;
                if let Some(v) = find_idx(callee_id)
                    && v != u
                    && last_seen.as_slice()[v] != u_u32
                {
                    last_seen.as_mut_slice()[v] = u_u32;
                    let pos = deg.as_slice()[u] as usize;
                    deg.as_mut_slice()[u] = deg.as_slice()[u].saturating_add(1);
                    edge_data.as_mut_slice()[pos] = v as u32;
                }
            }
        }
    }

    // 2. Iterative Tarjan SCC: emits SCCs in exact reverse-topological (bottom-up) order.
    let mut index = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    index.resize(alloc, n, NONE);
    let mut lowlink = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    lowlink.resize(alloc, n, 0);
    let mut on_stack = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, bool>| v.free(alloc));
    on_stack.resize(alloc, n, false);
    let mut tarjan_stack =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut dfs_stack =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (u32, usize)>| v.free(alloc));
    let mut scc_nodes =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut scc_off = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    scc_off.push(alloc, 0);
    let mut in_cycle = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, bool>| v.free(alloc));
    in_cycle.resize(alloc, n, false);

    let mut next_index = 0u32;
    for start in 0..n {
        if index.as_slice()[start] != NONE {
            continue;
        }
        let start_u32 = start as u32;
        index.as_mut_slice()[start] = next_index;
        lowlink.as_mut_slice()[start] = next_index;
        next_index = next_index.saturating_add(1);
        tarjan_stack.push(alloc, start_u32);
        on_stack.as_mut_slice()[start] = true;
        dfs_stack.push(alloc, (start_u32, edge_off.as_slice()[start] as usize));

        while let Some((u, ei)) = dfs_stack.pop() {
            let ui = u as usize;
            let end = edge_off.as_slice()[ui + 1] as usize;
            if ei < end {
                let v = edge_data.as_slice()[ei];
                let vi = v as usize;
                dfs_stack.push(alloc, (u, ei + 1));
                if index.as_slice()[vi] == NONE {
                    index.as_mut_slice()[vi] = next_index;
                    lowlink.as_mut_slice()[vi] = next_index;
                    next_index = next_index.saturating_add(1);
                    tarjan_stack.push(alloc, v);
                    on_stack.as_mut_slice()[vi] = true;
                    dfs_stack.push(alloc, (v, edge_off.as_slice()[vi] as usize));
                } else if on_stack.as_slice()[vi] && index.as_slice()[vi] < lowlink.as_slice()[ui] {
                    lowlink.as_mut_slice()[ui] = index.as_slice()[vi];
                }
            } else {
                if let Some(&(parent, _)) = dfs_stack.as_slice().last() {
                    let pi = parent as usize;
                    if lowlink.as_slice()[ui] < lowlink.as_slice()[pi] {
                        lowlink.as_mut_slice()[pi] = lowlink.as_slice()[ui];
                    }
                }
                if lowlink.as_slice()[ui] == index.as_slice()[ui] {
                    let scc_start = scc_nodes.len();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack.as_mut_slice()[w as usize] = false;
                        scc_nodes.push(alloc, w);
                        if w == u {
                            break;
                        }
                    }
                    let scc_end = scc_nodes.len();
                    let is_cyclic = (scc_end - scc_start) > 1 || self_loop.as_slice()[ui];
                    if is_cyclic {
                        for &w in &scc_nodes.as_slice()[scc_start..scc_end] {
                            in_cycle.as_mut_slice()[w as usize] = true;
                        }
                    }
                    scc_off.push(alloc, scc_end as u32);
                }
            }
        }
    }

    // Seed conservative control-flow convergence requirement for functions in recursive cycles.
    for i in 0..n {
        if in_cycle.as_slice()[i] {
            summaries.as_mut_slice()[i].required_cf = Some(Uniformity::Uniform);
        }
    }

    // 3. Analyze each SCC in bottom-up order (callees before callers).
    let scc_count = scc_off.len().saturating_sub(1);
    for scc_idx in 0..scc_count {
        let start = scc_off.as_slice()[scc_idx] as usize;
        let end = scc_off.as_slice()[scc_idx + 1] as usize;
        let members = &scc_nodes.as_slice()[start..end];
        if members.is_empty() {
            continue;
        }
        let is_cyclic = members.len() > 1 || self_loop.as_slice()[members[0] as usize];
        if !is_cyclic {
            let u = members[0] as usize;
            let (callee_id, view) = funcs[u];
            let summary =
                summarize_device_func(callee_id, view, summaries.as_slice(), false, alloc)?;
            summaries.as_mut_slice()[u] = summary;
        } else {
            let max_scc_rounds = members.len().saturating_mul(40).saturating_add(8);
            let mut scc_settled = false;
            for _ in 0..max_scc_rounds {
                let mut changed = false;
                for &u_u32 in members {
                    let u = u_u32 as usize;
                    let (callee_id, view) = funcs[u];
                    let next =
                        summarize_device_func(callee_id, view, summaries.as_slice(), true, alloc)?;
                    let merged = summaries.as_slice()[u].merge(next);
                    if merged != summaries.as_slice()[u] {
                        summaries.as_mut_slice()[u] = merged;
                        changed = true;
                    }
                }
                if !changed {
                    scc_settled = true;
                    break;
                }
            }
            if !scc_settled {
                return Err(GpuSafetyError::AnalysisLimitExceeded {
                    what: "interprocedural uniformity SCC fixpoint did not converge",
                });
            }
        }
    }

    Ok(LinearGuard::dismiss(summaries))
}

/// Extracts a single [`CalleeUniformitySummary`] for device function `(callee_id, view)` given
/// currently known summaries of callees via parametric RPO dataflow (`(base, param_dep_mask)`).
fn summarize_device_func<'id, A: Allocator>(
    callee_id: u32,
    view: View<'_>,
    known_summaries: &[CalleeUniformitySummary],
    in_cycle: bool,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<CalleeUniformitySummary, GpuSafetyError> {
    let n_insts = view.len();
    let n_blocks = view.blocks();
    if n_blocks == 0 {
        let mut s = CalleeUniformitySummary::pure(callee_id);
        if in_cycle {
            s.required_cf = Some(Uniformity::Uniform);
        }
        return Ok(s);
    }

    let raw_alloc = alloc.alloc();
    let cfg = CfgAnalysis::build(&view, raw_alloc);
    let postdom = CfgAnalysis::build_postdom(&view, raw_alloc);
    let ptr_mut = LinearGuard::new(
        compute_mutable_ptr_provenance(view, &cfg, alloc),
        |v: UnmanagedVec<'id, bool>| v.free(alloc),
    );

    let mut inst_block = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    inst_block.resize(alloc, n_insts, 0);
    for b in 0..n_blocks {
        let range = view.block(Block(b as u32));
        for at in range.start..range.end {
            inst_block.as_mut_slice()[at] = b as u32;
        }
    }

    let mut val_base =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, Uniformity>| v.free(alloc));
    val_base.resize(alloc, n_insts, Uniformity::Uniform);
    let mut val_dep = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u8>| v.free(alloc));
    val_dep.resize(alloc, n_insts, 0u8);

    let mut blk_base =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, Uniformity>| v.free(alloc));
    blk_base.resize(alloc, n_blocks, Uniformity::Uniform);
    let mut blk_dep = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u8>| v.free(alloc));
    blk_dep.resize(alloc, n_blocks, 0u8);

    // 1. Seed entry parameters (`0..8` tracked via bitmask; parameters `>= 8` conservative Varying).
    for (param_idx, p_inst) in view.params(Block(0)).enumerate() {
        if param_idx < 8 {
            val_dep.as_mut_slice()[p_inst] = 1u8 << param_idx;
        } else {
            val_base.as_mut_slice()[p_inst] = Uniformity::Varying;
        }
    }

    // Seed intrinsic value uniformities (builtins, mutable loads, subgroup ops, calls, ray queries).
    for at in 0..n_insts {
        let op = view.op(at);
        match op {
            Op::GpuBuiltin => {
                let mut o = view.operands(at);
                val_base.as_mut_slice()[at] = match GpuBuiltinKind::from_word(o.imm()) {
                    Some(k) if k.is_workgroup_uniform() => Uniformity::Uniform,
                    Some(k) if k.is_subgroup_uniform() => Uniformity::SubgroupUniform,
                    _ => Uniformity::Varying,
                };
            }
            Op::Load | Op::AtomicLoad | Op::AtomicRmw | Op::Cmpxchg | Op::MaskedLoad | Op::Gather => {
                let ptr_val = match op {
                    Op::AtomicRmw => {
                        let mut o = view.operands(at);
                        let _rmw = o.rmw();
                        o.value()
                    }
                    _ => {
                        let mut o = view.operands(at);
                        o.value()
                    }
                };
                let space = view.ty(ptr_val).addr_space();
                let from_mutable = ptr_mut.as_slice().get(ptr_val.index()).copied().unwrap_or(false)
                    || !is_readonly_space(space);
                if from_mutable {
                    val_base.as_mut_slice()[at] = Uniformity::Varying;
                }
            }
            Op::SubgroupOp => {
                let mut o = view.operands(at);
                let kind = SubgroupKind::from_word(o.imm());
                val_base.as_mut_slice()[at] = match kind {
                    Some(
                        SubgroupKind::Ballot
                        | SubgroupKind::BroadcastFirst
                        | SubgroupKind::ReduceAdd
                        | SubgroupKind::ReduceMin
                        | SubgroupKind::ReduceMax,
                    ) => Uniformity::SubgroupUniform,
                    _ => Uniformity::Varying,
                };
            }
            Op::Call => {
                if !Ty(view.tys[at]).is_none() {
                    let mut o = view.operands(at);
                    let sub_callee = o.reference().0;
                    if let Some(sub) = find_callee_summary(known_summaries, sub_callee) {
                        val_base.as_mut_slice()[at] = sub.ret_base;
                    } else {
                        val_base.as_mut_slice()[at] = Uniformity::Varying;
                    }
                }
            }
            Op::RayQuery | Op::CallIndirect => {
                if !Ty(view.tys[at]).is_none() {
                    val_base.as_mut_slice()[at] = Uniformity::Varying;
                }
            }
            _ => {}
        }
    }

    // 2. Bounded monotone RPO fixpoint over `(base, dep_mask)`.
    // Lattice height per entry is 2 (Uniformity) + 8 (dep bits) = 10.
    let max_rounds = (n_blocks + n_insts).saturating_mul(10).saturating_add(16);
    let mut work = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut visited = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    visited.resize(alloc, n_blocks, 0);
    let mut stamp = 0u32;
    let mut settled = false;

    for _ in 0..max_rounds {
        let mut changed = false;

        for &b_u32 in &cfg.rpo {
            let b = b_u32 as usize;
            let b_base = blk_base.as_slice()[b];
            let b_dep = blk_dep.as_slice()[b];
            let range = view.block(Block(b_u32));

            // 2a. SSA operand propagation.
            for at in range.start..range.end {
                let op = view.op(at);
                if matches!(
                    op,
                    Op::Param
                        | Op::Iconst
                        | Op::IconstWide
                        | Op::Fconst
                        | Op::FconstWide
                        | Op::Vconst
                        | Op::Null
                        | Op::Uninit
                        | Op::GpuBuiltin
                ) {
                    continue;
                }
                let ty = Ty(view.tys[at]);
                if ty.is_none() {
                    continue;
                }

                let cur_base = val_base.as_slice()[at];
                let cur_dep = val_dep.as_slice()[at];
                let mut next_base = cur_base;
                let mut next_dep = cur_dep;

                if op == Op::Call {
                    let mut o = view.operands(at);
                    let sub_callee = o.reference().0;
                    let _sig = o.sig();
                    let args = o.values();
                    if let Some(sub) = find_callee_summary(known_summaries, sub_callee) {
                        next_base = next_base.join(sub.ret_base);
                        for (i, arg) in args.iter().enumerate() {
                            if i < 8 && (sub.ret_param_dep_mask & (1u8 << i)) != 0 {
                                next_base = next_base.join(val_base.as_slice()[arg.index()]);
                                next_dep |= val_dep.as_slice()[arg.index()];
                            }
                        }
                    } else {
                        next_base = Uniformity::Varying;
                    }
                } else if is_subgroup_collapsing_op(view, at, op) {
                    next_base = next_base.join(Uniformity::SubgroupUniform).join(b_base);
                    next_dep |= b_dep;
                } else {
                    let info = op.info();
                    match info.layout {
                        Layout::None => {}
                        Layout::Data(Field::Value) => {
                            let v = view.data[at] as usize;
                            if v < n_insts {
                                next_base = next_base.join(val_base.as_slice()[v]);
                                next_dep |= val_dep.as_slice()[v];
                            }
                        }
                        Layout::Data(_) => {}
                        Layout::Extra(fields) => {
                            let words = &view.extra[view.data[at] as usize..];
                            let vb_slice = val_base.as_slice();
                            let vd_slice = val_dep.as_slice();
                            let _ = walk::<()>(words, fields, ty, view.tys, &mut |w| {
                                if let Word::Value(v) = w
                                    && (v as usize) < vb_slice.len()
                                {
                                    next_base = next_base.join(vb_slice[v as usize]);
                                    next_dep |= vd_slice[v as usize];
                                }
                                Ok(())
                            });
                        }
                    }
                }

                if next_base > cur_base || next_dep != cur_dep {
                    val_base.as_mut_slice()[at] = next_base;
                    val_dep.as_mut_slice()[at] = next_dep;
                    changed = true;
                }
            }

            // 2b. Edge-argument propagation (including `branch_base` / `branch_dep` on `Br`/`Switch`).
            let term = range.end.saturating_sub(1);
            let term_op = view.op(term);
            let (branch_base, branch_dep) = if matches!(term_op, Op::Br | Op::Switch) {
                let mut o = view.operands(term);
                let cond = o.value();
                (
                    val_base.as_slice()[cond.index()].join(b_base),
                    val_dep.as_slice()[cond.index()] | b_dep,
                )
            } else {
                (b_base, b_dep)
            };

            let mut propagate_edge = |target: blaze_lir::op::Target<'_>| {
                let params = view.params(target.block);
                for (arg, param_at) in target.args.iter().zip(params) {
                    let nb = val_base.as_slice()[arg.index()].join(branch_base);
                    let nd = val_dep.as_slice()[arg.index()] | branch_dep;
                    if nb > val_base.as_slice()[param_at] || (nd & !val_dep.as_slice()[param_at]) != 0 {
                        val_base.as_mut_slice()[param_at] = val_base.as_slice()[param_at].join(nb);
                        val_dep.as_mut_slice()[param_at] |= nd;
                        changed = true;
                    }
                }
            };
            match term_op {
                Op::Jump => {
                    let mut o = view.operands(term);
                    propagate_edge(o.target());
                }
                Op::Br => {
                    let mut o = view.operands(term);
                    let _cond = o.value();
                    propagate_edge(o.target());
                    propagate_edge(o.target());
                }
                Op::Switch => {
                    let mut o = view.operands(term);
                    let scr = o.value();
                    propagate_edge(o.target());
                    for (_words, t) in o.cases(scr) {
                        propagate_edge(t);
                    }
                }
                _ => {}
            }

            // 2c. Control-dependence propagation via post-dominators (with non-terminating fix).
            if matches!(term_op, Op::Br | Op::Switch)
                && (branch_base > Uniformity::Uniform || branch_dep != 0)
            {
                let has_non_terminating_succ = !postdom.is_reachable(b_u32)
                    || cfg.succs(b_u32).iter().any(|&s| !postdom.is_reachable(s));
                let ipdom = if has_non_terminating_succ { NONE } else { postdom.idom(b_u32) };

                stamp = stamp.wrapping_add(1);
                if stamp == 0 {
                    visited.as_mut_slice().fill(0);
                    stamp = 1;
                }
                work.clear();
                for &succ in cfg.succs(b_u32) {
                    if succ != ipdom
                        && (succ as usize) < n_blocks
                        && visited.as_slice()[succ as usize] != stamp
                    {
                        visited.as_mut_slice()[succ as usize] = stamp;
                        work.push(alloc, succ);
                    }
                }
                while let Some(c) = work.pop() {
                    let ci = c as usize;
                    let nb = blk_base.as_slice()[ci].join(branch_base);
                    let nd = blk_dep.as_slice()[ci] | branch_dep;
                    if nb > blk_base.as_slice()[ci] || nd != blk_dep.as_slice()[ci] {
                        blk_base.as_mut_slice()[ci] = nb;
                        blk_dep.as_mut_slice()[ci] = nd;
                        changed = true;
                    }
                    for &s in cfg.succs(c) {
                        if s != ipdom
                            && (s as usize) < n_blocks
                            && visited.as_slice()[s as usize] != stamp
                        {
                            visited.as_mut_slice()[s as usize] = stamp;
                            work.push(alloc, s);
                        }
                    }
                }
                if (ipdom as usize) < n_blocks {
                    for p in view.params(Block(ipdom)) {
                        let nb = val_base.as_slice()[p].join(branch_base);
                        let nd = val_dep.as_slice()[p] | branch_dep;
                        if nb > val_base.as_slice()[p] || nd != val_dep.as_slice()[p] {
                            val_base.as_mut_slice()[p] = nb;
                            val_dep.as_mut_slice()[p] = nd;
                            changed = true;
                        }
                    }
                }
            }
        }

        if !changed {
            settled = true;
            break;
        }
    }

    if !settled {
        return Err(GpuSafetyError::AnalysisLimitExceeded {
            what: "device-function uniformity summary fixpoint did not converge",
        });
    }

    // 3. Extract `CalleeUniformitySummary` from reachable returns and convergent operations.
    let mut required_cf = if in_cycle || (view.head.attrs & FnAttrs::GPU_CONVERGENT) != 0 {
        Some(Uniformity::Uniform)
    } else {
        None
    };
    let mut param_required = [None; 8];
    let mut ret_base = Uniformity::Uniform;
    let mut ret_param_dep_mask = 0u8;

    for at in 0..n_insts {
        let b = inst_block.as_slice()[at];
        if !cfg.is_reachable(b) {
            continue;
        }
        let b_base = blk_base.as_slice()[b as usize];
        let b_dep = blk_dep.as_slice()[b as usize];
        let op = view.op(at);

        if op == Op::Return {
            let mut o = view.operands(at);
            for rv in o.values().iter() {
                ret_base = ret_base.join(val_base.as_slice()[rv.index()]).join(b_base);
                ret_param_dep_mask |= val_dep.as_slice()[rv.index()] | b_dep;
            }
            continue;
        }

        let op_req = match op {
            Op::GpuBarrier => {
                let imm = view.data[at];
                if (imm & gpu_barrier::SCOPE_MASK) == gpu_barrier::SCOPE_SUBGROUP {
                    Some(Uniformity::SubgroupUniform)
                } else {
                    Some(Uniformity::Uniform)
                }
            }
            Op::SubgroupOp | Op::GpuDeriv => Some(Uniformity::SubgroupUniform),
            Op::TexSample => {
                let mut o = view.operands(at);
                (TexSampleKind::from_word(o.imm()) == Some(TexSampleKind::Implicit))
                    .then_some(Uniformity::SubgroupUniform)
            }
            Op::CallIndirect => Some(Uniformity::Uniform),
            Op::Call => {
                let mut o = view.operands(at);
                let sub_callee = o.reference().0;
                let _sig = o.sig();
                let args = o.values();
                if let Some(sub) = find_callee_summary(known_summaries, sub_callee) {
                    for (i, arg) in args.iter().enumerate() {
                        if i < 8
                            && let Some(sub_p_req) = sub.param_required[i]
                        {
                            let arg_base = val_base.as_slice()[arg.index()].join(b_base);
                            if arg_base > sub_p_req {
                                return Err(GpuSafetyError::DivergentBarrier {
                                    block: Block(b),
                                    inst: at as u32,
                                    op,
                                    required: sub_p_req,
                                    actual: arg_base,
                                });
                            }
                            let dep_mask = val_dep.as_slice()[arg.index()] | b_dep;
                            for k in 0..8 {
                                if (dep_mask & (1u8 << k)) != 0 {
                                    param_required[k] =
                                        tighten_requirement(param_required[k], Some(sub_p_req));
                                }
                            }
                        }
                    }
                    sub.required_cf
                } else {
                    Some(Uniformity::Uniform)
                }
            }
            _ => None,
        };

        if let Some(req) = op_req {
            if b_base > req {
                return Err(GpuSafetyError::DivergentBarrier {
                    block: Block(b),
                    inst: at as u32,
                    op,
                    required: req,
                    actual: b_base,
                });
            }
            required_cf = tighten_requirement(required_cf, Some(req));
            for k in 0..8 {
                if (b_dep & (1u8 << k)) != 0 {
                    param_required[k] = tighten_requirement(param_required[k], Some(req));
                }
            }
        }
    }

    Ok(CalleeUniformitySummary {
        callee: callee_id,
        required_cf,
        param_required,
        ret_base,
        ret_param_dep_mask,
    })
}
