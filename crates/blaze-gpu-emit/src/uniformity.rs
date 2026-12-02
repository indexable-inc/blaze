//! WGSL-grade GPU uniformity and convergence analysis (`uniformity.rs`).
//!
//! Prevents GPU warp / SIMD-group / workgroup barrier deadlocks by proving that every convergent
//! operation (`Op::GpuBarrier`, `Op::SubgroupOp`, `Op::GpuDeriv`, implicit-LOD `Op::TexSample`,
//! and convergent `Op::Call` / `Op::CallIndirect`) executes only in sufficiently uniform control
//! flow.
//!
//! Closes two real soundness gaps beyond basic CFG convergence:
//! 1. **Mutable memory load tainting:** loads/atomics from mutable memory (`AddrSpace::Global`,
//!    `AddrSpace::Shared`, `AddrSpace::Local`, `AddrSpace::Generic`) are conservatively tainted
//!    [`Uniformity::Varying`], while loads from read-only `AddrSpace::Constant` / `AddrSpace::Param`
//!    at a uniform address remain [`Uniformity::Uniform`].
//! 2. **Convergent call checking:** `Op::Call` (when `policy.treat_calls_as_convergent`, the
//!    function carries `FnAttrs::GPU_CONVERGENT`, or the callee `RefId` is in
//!    `policy.convergent_callees`) and `Op::CallIndirect` require uniform control flow.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators.

use core::alloc::Allocator;

use blaze_fixed::planted::{NoPlant, Planted};
use blaze_lir::{
    AddrSpace, Block, GpuBuiltinKind, Op, SubgroupKind, TexSampleKind, Ty, View,
    cfg::CfgAnalysis,
    func::{Conv, FnAttrs, SigId},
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

    let skip_mutable_taint = plant.has(SafetyPlant::SkipMutableLoadTaint);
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
                    if !matches!(space, AddrSpace::Constant | AddrSpace::Param) {
                        // Mutable storage/shared/local/generic memory can differ per thread/lane!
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
            Op::RayQuery | Op::Call | Op::CallIndirect => {
                if !Ty(view.tys[at]).is_none() {
                    val_u.as_mut_slice()[at] = Uniformity::Varying;
                }
            }
            _ => {}
        }
    }

    // 2. Bounded monotone fixpoint (Rule 18): each value and block can rise at most twice (0 -> 1 -> 2).
    let max_rounds = (n_blocks + n_insts).saturating_mul(3).saturating_add(8);
    let mut work = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut visited = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    visited.resize(alloc, n_blocks, 0);
    let mut stamp = 0u32;
    let mut settled = false;

    for _round in 0..max_rounds {
        let mut changed = false;

        for b in 0..n_blocks {
            let b_u32 = b as u32;
            if !cfg.is_reachable(b_u32) {
                continue;
            }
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

                // Subgroup reductions / broadcasts in a uniform/subgroup-uniform block produce
                // `SubgroupUniform` even from `Varying` lane inputs (all active lanes get the same result).
                let is_subgroup_collapsing = op == Op::SubgroupOp && {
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
                };

                if is_subgroup_collapsing {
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
            let term = range.end.saturating_sub(1);
            let term_op = view.op(term);
            let mut propagate_edge = |target: blaze_lir::op::Target<'_>| {
                let params = view.params(target.block);
                for (arg, param_at) in target.args.iter().zip(params) {
                    let next = val_u.as_slice()[arg.index()].join(b_lvl);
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
            if matches!(term_op, Op::Br | Op::Switch) {
                let mut o = view.operands(term);
                let cond = o.value();
                let branch_lvl = val_u.as_slice()[cond.index()].join(b_lvl);
                if branch_lvl > Uniformity::Uniform {
                    let ipdom = postdom.idom(b_u32);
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
                    if (ipdom as usize) < n_blocks {
                        for p in view.params(Block(ipdom)) {
                            if branch_lvl > val_u.as_slice()[p] {
                                val_u.as_mut_slice()[p] = branch_lvl;
                                changed = true;
                            }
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
            Op::Call => {
                if skip_call_check {
                    None
                } else {
                    let mut o = view.operands(at);
                    let callee = o.reference().0;
                    let is_marked = policy.convergent_callees.contains(&callee);
                    if policy.treat_calls_as_convergent || fn_is_convergent || is_marked {
                        Some(Uniformity::Uniform)
                    } else {
                        None
                    }
                }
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
