//! Rule-74 Unforgeable Proof Token `VerifiedSafeGpuKernel` & Deterministic `GpuSafetyCert`
//! (`safe_kernel.rs`).
//!
//! **Safe GPU Shaders are REQUIRED by Default:**
//! [`verify_and_harden_gpu_kernel`] runs ALL 3 safety proof passes + Ramsey CFG structurization
//! **once**, returning an unforgeable [`VerifiedSafeGpuKernel`] proof token (private fields) plus
//! a deterministic BLAKE3-256 [`GpuSafetyCert`] digest.
//!
//! All default emitters (`emit_msl`, `emit_wgsl`, `emit_spirv`, plus explicit aliases
//! `emit_msl_safe`, `emit_wgsl_safe`, `emit_spirv_safe`) take `&VerifiedSafeGpuKernel`:
//! - Skipping safety verification cannot be expressed by accident (Rule 73, Rule 74).
//! - Unhardened emission requires an explicit [`UnsafeUncheckedGpuOptOut`] marker carrying an
//!   audit reason (`emit_*_unchecked_opt_out`).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators.

use core::alloc::Allocator;
use core::fmt;

use blaze_blake3::{Engine, Hasher, Mode};
use blaze_fixed::planted::{NoPlant, Planted};
use blaze_lir::{
    Block, Op, Ty, Verified, View,
    func::{Conv, SigId},
};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard};

use crate::{
    bounds::{BoundsPlan, analyze_gpu_bounds_planted},
    gpu_fuel::{LoopFuelPlan, analyze_gpu_loops_planted},
    plant::SafetyPlant,
    structurize::{StructuredCfg, StructurizeError, structurize},
    uniformity::{Uniformity, UniformityReport, verify_uniformity_planted},
};

/// Known buffer length metadata for a single kernel/shader entry parameter.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct BufferSpec {
    /// 0-based entry parameter index in `Block(0)`.
    pub param_index: u32,
    /// Optional compile-time length in bytes (`None` = runtime length).
    pub static_len_bytes: Option<u32>,
}

/// Policy configuring the Safe GPU verification & hardening pipeline.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GpuSafetyPolicy<'a> {
    /// Maximum statically proven loop trip count eligible for 0%-overhead elision.
    pub max_static_iters: u64,
    /// Initial 1-register thread-local fuel budget (`_bz_gpu_fuel`) for dynamic/unproven loops
    /// and ray-traversal loops.
    pub dynamic_loop_fuel: u32,
    /// Optional compile-time buffer lengths for entry buffer parameters.
    pub buffer_specs: &'a [BufferSpec],
    /// Whether opaque `Op::Call` instructions are conservatively treated as convergent
    /// (requiring uniform control flow, per WGSL/SPIR-V soundness). Default: `true`.
    pub treat_calls_as_convergent: bool,
    /// Optional list of `RefId` indices known to be convergent callees even when
    /// `treat_calls_as_convergent` is `false`.
    pub convergent_callees: &'a [u32],
}

impl<'a> GpuSafetyPolicy<'a> {
    /// Default strict safe-GPU policy:
    /// - Static loop proof elision up to `65_536` iterations (0% overhead)
    /// - `1_000_000` thread-local loop-fuel steps for dynamic/unproven/ray-query loops
    /// - All opaque `Op::Call` sites conservatively treated as convergent
    pub const DEFAULT: Self = Self {
        max_static_iters: 65_536,
        dynamic_loop_fuel: 1_000_000,
        buffer_specs: &[],
        treat_calls_as_convergent: true,
        convergent_callees: &[],
    };

    #[inline]
    pub const fn with_max_static_iters(mut self, max_static_iters: u64) -> Self {
        self.max_static_iters = max_static_iters;
        self
    }

    #[inline]
    pub const fn with_dynamic_loop_fuel(mut self, dynamic_loop_fuel: u32) -> Self {
        self.dynamic_loop_fuel = dynamic_loop_fuel;
        self
    }

    #[inline]
    pub const fn with_buffer_specs(mut self, buffer_specs: &'a [BufferSpec]) -> Self {
        self.buffer_specs = buffer_specs;
        self
    }

    #[inline]
    pub const fn with_treat_calls_as_convergent(mut self, treat_calls_as_convergent: bool) -> Self {
        self.treat_calls_as_convergent = treat_calls_as_convergent;
        self
    }

    #[inline]
    pub const fn with_convergent_callees(mut self, convergent_callees: &'a [u32]) -> Self {
        self.convergent_callees = convergent_callees;
        self
    }
}

impl Default for GpuSafetyPolicy<'static> {
    #[inline]
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Explicit audit marker required to emit unhardened GPU code without a [`VerifiedSafeGpuKernel`]
/// proof token (Rule 73: risky form is longer and explicitly named for its risk).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct UnsafeUncheckedGpuOptOut {
    /// Explicit human-readable audit reason explaining why GPU safety verification is bypassed.
    pub reason: &'static str,
}

impl UnsafeUncheckedGpuOptOut {
    #[inline]
    pub const fn new(reason: &'static str) -> Self {
        Self { reason }
    }
}

/// Typed safety refusal returned by [`verify_and_harden_gpu_kernel`] (Rule 3 & Rule 19).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GpuSafetyError {
    /// Calling convention is not a GPU shader/kernel/device convention.
    UnsupportedConv(Conv),
    /// CFG structurization failed (e.g. irreducible loop).
    Structurize(StructurizeError),
    /// Convergent GPU operation (`GpuBarrier`, `SubgroupOp`, `GpuDeriv`, implicit-LOD `TexSample`,
    /// or convergent `Call`) is reachable inside non-uniform / divergent control flow.
    DivergentBarrier {
        block: Block,
        inst: u32,
        op: Op,
        required: Uniformity,
        actual: Uniformity,
    },
    /// Untyped/raw pointer or provenance operation in a safe GPU kernel.
    RawPointerInSafeKernel {
        inst: u32,
        op: Op,
        reason: &'static str,
    },
    /// Buffer memory access element type is not `Pod`.
    NonPodBufferElement {
        inst: u32,
        ty: Ty,
        reason: &'static str,
    },
    /// Statically provable out-of-bounds buffer or slot access.
    StaticOutOfBounds {
        inst: u32,
        offset_bytes: i64,
        access_bytes: u32,
        len_bytes: u32,
    },
    /// Static loop trip count exceeds policy bound when dynamic fuel is disabled.
    LoopBoundExceeded {
        header: Block,
        static_iters: u64,
        max_static_iters: u64,
    },
    /// Policy configuration itself is invalid for this kernel.
    InvalidPolicy {
        what: &'static str,
    },
    /// Safety analysis hit its bounded-progress iteration cap (Rule 18).
    AnalysisLimitExceeded {
        what: &'static str,
    },
}

impl From<StructurizeError> for GpuSafetyError {
    #[inline]
    fn from(err: StructurizeError) -> Self {
        Self::Structurize(err)
    }
}

impl fmt::Display for GpuSafetyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::UnsupportedConv(c) => {
                write!(f, "non-GPU calling convention `{}` refused by safe GPU verifier", c.name())
            }
            Self::Structurize(e) => write!(f, "safe GPU CFG structurization failed: {e}"),
            Self::DivergentBarrier { block, inst, op, required, actual } => write!(
                f,
                "divergent convergent GPU op v{inst} (`{}`) in {block}: requires {required:?} control flow, found {actual:?}",
                op.name()
            ),
            Self::RawPointerInSafeKernel { inst, op, reason } => {
                write!(f, "raw pointer in safe GPU kernel at v{inst} (`{}`): {reason}", op.name())
            }
            Self::NonPodBufferElement { inst, ty, reason } => {
                write!(f, "non-Pod GPU buffer element {ty:?} at v{inst}: {reason}")
            }
            Self::StaticOutOfBounds { inst, offset_bytes, access_bytes, len_bytes } => write!(
                f,
                "static out-of-bounds GPU buffer access at v{inst}: [{offset_bytes}..+{access_bytes}) outside {len_bytes} bytes"
            ),
            Self::LoopBoundExceeded { header, static_iters, max_static_iters } => write!(
                f,
                "GPU loop at {header} exceeds max_static_iters ({static_iters} > {max_static_iters}) with zero dynamic fuel"
            ),
            Self::InvalidPolicy { what } => write!(f, "invalid GPU safety policy: {what}"),
            Self::AnalysisLimitExceeded { what } => write!(f, "GPU safety analysis limit exceeded: {what}"),
        }
    }
}

/// Deterministic BLAKE3-256 certificate digest and proof summary produced by
/// [`verify_and_harden_gpu_kernel`] (Rule 21, Rule 25, Rule 74).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GpuSafetyCert {
    /// Deterministic BLAKE3-256 digest over LIR content, policy, and safety proof plans.
    pub digest: [u8; 32],
    /// Verified uniform/subgroup-uniform barriers (`Op::GpuBarrier`).
    pub uniform_barriers: u32,
    /// Total convergent operations verified (`GpuBarrier`, `SubgroupOp`, `GpuDeriv`, `TexSample`, `Call`).
    pub convergent_ops_checked: u32,
    /// Buffer/slot accesses statically proven in-bounds (0% clamping overhead).
    pub proven_in_bounds_accesses: u32,
    /// Buffer/slot accesses clamped statically (`min(off, static_len - size)`).
    pub clamped_static_accesses: u32,
    /// Buffer accesses clamped dynamically (`min(off, runtime_len - size)` + empty guard).
    pub clamped_dynamic_accesses: u32,
    /// Loops statically proven finite (0% fuel overhead).
    pub statically_bounded_loops: u32,
    /// Loops instrumented with 1-register thread-local `_bz_gpu_fuel`.
    pub fuel_instrumented_loops: u32,
    /// Instrumented loops containing `Op::RayQuery` (degenerate-BVH hang protection).
    pub ray_query_loops: u32,
}

/// Rule-74 Unforgeable Proof Token proving a GPU LIR function has passed ALL 3 safety passes
/// (`uniformity` + `bounds/Pod` + `gpu_fuel`) and CFG structurization.
///
/// Private fields make forging a `VerifiedSafeGpuKernel` impossible outside this module.
#[blaze::linear]
pub struct VerifiedSafeGpuKernel<'v, 'id> {
    func: Verified<'v>,
    conv: Conv,
    cert: GpuSafetyCert,
    structured: StructuredCfg<'id>,
    uniformity: UniformityReport<'id>,
    bounds: BoundsPlan<'id>,
    fuel: LoopFuelPlan<'id>,
}

impl<'v, 'id> VerifiedSafeGpuKernel<'v, 'id> {
    #[inline]
    pub fn func(&self) -> Verified<'v> {
        self.func
    }

    #[inline]
    pub fn view(&self) -> View<'v> {
        self.func.view()
    }

    #[inline]
    pub fn conv(&self) -> Conv {
        self.conv
    }

    #[inline]
    pub fn cert(&self) -> GpuSafetyCert {
        self.cert
    }

    #[inline]
    pub fn structured(&self) -> &StructuredCfg<'id> {
        &self.structured
    }

    #[inline]
    pub fn uniformity(&self) -> &UniformityReport<'id> {
        &self.uniformity
    }

    #[inline]
    pub fn bounds(&self) -> &BoundsPlan<'id> {
        &self.bounds
    }

    #[inline]
    pub fn fuel(&self) -> &LoopFuelPlan<'id> {
        &self.fuel
    }

    /// Releases every flat proof and structured-CFG buffer back into `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.structured.free(alloc);
        self.uniformity.free(alloc);
        self.bounds.free(alloc);
        self.fuel.free(alloc);
    }
}

impl<'a, 'v, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for VerifiedSafeGpuKernel<'v, 'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

impl fmt::Debug for VerifiedSafeGpuKernel<'_, '_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VerifiedSafeGpuKernel")
            .field("conv", &self.conv)
            .field("cert", &self.cert)
            .finish()
    }
}

/// Runs ALL 3 GPU safety verification & hardening passes (`uniformity`, `gpu_fuel`, `bounds/Pod`)
/// plus Ramsey CFG structurization once, returning an unforgeable [`VerifiedSafeGpuKernel`] proof
/// token and deterministic BLAKE3 [`GpuSafetyCert`].
pub fn verify_and_harden_gpu_kernel<'v, 'id, A: Allocator>(
    func: Verified<'v>,
    policy: GpuSafetyPolicy<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<VerifiedSafeGpuKernel<'v, 'id>, GpuSafetyError> {
    verify_and_harden_gpu_kernel_planted(func, policy, NoPlant, alloc)
}

/// Planted-bug seam of [`verify_and_harden_gpu_kernel`] for negative control tests (Rule 43).
pub fn verify_and_harden_gpu_kernel_planted<'v, 'id, A: Allocator, P: Planted<SafetyPlant>>(
    func: Verified<'v>,
    policy: GpuSafetyPolicy<'_>,
    plant: P,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<VerifiedSafeGpuKernel<'v, 'id>, GpuSafetyError> {
    let view = func.view();
    let sig = view.sig(SigId(view.head.sig));
    let conv = Conv::from_byte(sig.conv).ok_or(GpuSafetyError::UnsupportedConv(Conv::C))?;
    if !matches!(conv, Conv::GpuVertex | Conv::GpuFragment | Conv::GpuKernel | Conv::GpuDevice) {
        return Err(GpuSafetyError::UnsupportedConv(conv));
    }

    // 1. Structurize CFG (rejects empty / irreducible CFGs loudly).
    let structured = LinearGuard::new(structurize(func, alloc)?, |s: StructuredCfg<'id>| s.free(alloc));

    // 2. Pass 1: WGSL-grade uniformity / convergent-barrier & convergent-call analysis.
    let uniformity = LinearGuard::new(
        verify_uniformity_planted(view, policy, plant, alloc)?,
        |u: UniformityReport<'id>| u.free(alloc),
    );

    // 3. Pass 2: Static bounded-iteration proof + 1-register thread-local GPU loop-fuel plan
    //    (including mandatory fuel on ray-query traversal loops & IvRange export for bounds).
    let fuel = LinearGuard::new(
        analyze_gpu_loops_planted(view, policy, plant, alloc)?,
        |f: LoopFuelPlan<'id>| f.free(alloc),
    );

    // 4. Pass 3: `Pod` element enforcement, raw-pointer rejection, static bounds proofs & clamping plan.
    let bounds = LinearGuard::new(
        analyze_gpu_bounds_planted(view, &fuel, policy, plant, alloc)?,
        |b: BoundsPlan<'id>| b.free(alloc),
    );

    // 5. Compute deterministic BLAKE3-256 certificate digest over all inputs & proof outcomes.
    let digest = compute_safety_cert_digest(view, policy, &uniformity, &bounds, &fuel);
    let cert = GpuSafetyCert {
        digest,
        uniform_barriers: uniformity.uniform_barriers,
        convergent_ops_checked: uniformity.convergent_ops_checked,
        proven_in_bounds_accesses: bounds.proven_in_bounds,
        clamped_static_accesses: bounds.clamped_static,
        clamped_dynamic_accesses: bounds.clamped_dynamic,
        statically_bounded_loops: fuel.statically_bounded_loops,
        fuel_instrumented_loops: fuel.instrumented_loops,
        ray_query_loops: fuel.ray_query_loops,
    };

    Ok(VerifiedSafeGpuKernel {
        func,
        conv,
        cert,
        structured: LinearGuard::dismiss(structured),
        uniformity: LinearGuard::dismiss(uniformity),
        bounds: LinearGuard::dismiss(bounds),
        fuel: LinearGuard::dismiss(fuel),
    })
}

fn compute_safety_cert_digest(
    view: View<'_>,
    policy: GpuSafetyPolicy<'_>,
    uniformity: &UniformityReport<'_>,
    bounds: &BoundsPlan<'_>,
    fuel: &LoopFuelPlan<'_>,
) -> [u8; 32] {
    // Pure sans-IO scalar BLAKE3 engine (Rule 14, Rule 25, Rule 75: zero ambient CPUID/state).
    let mut h = Hasher::on(Engine::SCALAR, Mode::Hash);
    h.update(b"blaze.gpu.safe_kernel.cert.v1");

    // 1. LIR function content.
    h.update(&view.head.ptr_bits.to_le_bytes());
    h.update(&view.head.sig.to_le_bytes());
    h.update(&view.head.attrs.to_le_bytes());
    h.update(&(view.ops.len() as u32).to_le_bytes());
    h.update(view.ops);
    h.update(view.flags);
    for &t in view.tys {
        h.update(&t.to_le_bytes());
    }
    for &d in view.data {
        h.update(&d.to_le_bytes());
    }
    h.update(&(view.extra.len() as u32).to_le_bytes());
    for &e in view.extra {
        h.update(&e.to_le_bytes());
    }
    h.update(&(view.block_starts.len() as u32).to_le_bytes());
    for &bs in view.block_starts {
        h.update(&bs.to_le_bytes());
    }
    h.update(&(view.slots.len() as u32).to_le_bytes());
    for slot in view.slots {
        h.update(&slot.size.to_le_bytes());
        h.update(&[slot.align, slot.kind]);
    }
    h.update(&(view.compounds.len() as u32).to_le_bytes());
    for c in view.compounds {
        h.update(&c.first.to_le_bytes());
        h.update(&c.len.to_le_bytes());
    }
    for &ct in view.compound_tys {
        h.update(&ct.to_le_bytes());
    }

    // 2. Policy inputs (Rule 21: keys/certs cover every input!).
    h.update(&policy.max_static_iters.to_le_bytes());
    h.update(&policy.dynamic_loop_fuel.to_le_bytes());
    h.update(&[u8::from(policy.treat_calls_as_convergent)]);
    h.update(&(policy.buffer_specs.len() as u32).to_le_bytes());
    for spec in policy.buffer_specs {
        h.update(&spec.param_index.to_le_bytes());
        match spec.static_len_bytes {
            Some(n) => {
                h.update(&[1]);
                h.update(&n.to_le_bytes());
            }
            None => {
                h.update(&[0]);
            }
        }
    }
    h.update(&(policy.convergent_callees.len() as u32).to_le_bytes());
    for &callee in policy.convergent_callees {
        h.update(&callee.to_le_bytes());
    }

    // 3. Proof outcomes.
    h.update(&uniformity.uniform_barriers.to_le_bytes());
    h.update(&uniformity.convergent_ops_checked.to_le_bytes());
    h.update(&bounds.proven_in_bounds.to_le_bytes());
    h.update(&bounds.clamped_static.to_le_bytes());
    h.update(&bounds.clamped_dynamic.to_le_bytes());
    h.update(&fuel.statically_bounded_loops.to_le_bytes());
    h.update(&fuel.instrumented_loops.to_le_bytes());
    h.update(&fuel.ray_query_loops.to_le_bytes());

    h.finalize()
}
