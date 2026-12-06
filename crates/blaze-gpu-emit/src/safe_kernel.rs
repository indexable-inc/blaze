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
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

use crate::{
    bounds::{BoundsPlan, analyze_gpu_bounds_planted},
    gpu_fuel::{LoopFuelPlan, analyze_gpu_loops_planted},
    plant::SafetyPlant,
    structurize::{StructuredCfg, StructurizeError, structurize},
    uniformity::{CalleeUniformitySummary, Uniformity, UniformityReport, verify_uniformity_planted},
};

/// Default hardware workgroup-shared SRAM budget in bytes (32 KiB for Apple Silicon / WGSL).
pub const DEFAULT_MAX_SHARED_BYTES: u32 = 32_768;

/// Element type of a declared workgroup-shared memory buffer (`threadgroup` / `var<workgroup>`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum SharedElemTy {
    F32 = 0,
    F16 = 1,
    U32 = 2,
    Vec2F32 = 3,
    Vec4F32 = 4,
}

impl SharedElemTy {
    /// Exact byte size of one element in GPU workgroup-shared SRAM.
    #[inline]
    pub const fn byte_size(self) -> u32 {
        match self {
            Self::F32 => 4,
            Self::F16 => 2,
            Self::U32 => 4,
            Self::Vec2F32 => 8,
            Self::Vec4F32 => 16,
        }
    }

    /// Natural alignment in bytes of one element in GPU workgroup-shared SRAM.
    #[inline]
    pub const fn align_bytes(self) -> u32 {
        self.byte_size()
    }

    /// Metal 4 / MSL 4.1 element type name.
    #[inline]
    pub const fn msl_name(self) -> &'static str {
        match self {
            Self::F32 => "float",
            Self::F16 => "half",
            Self::U32 => "uint",
            Self::Vec2F32 => "float2",
            Self::Vec4F32 => "float4",
        }
    }

    /// WebGPU Shading Language (WGSL) element type name.
    #[inline]
    pub const fn wgsl_name(self) -> &'static str {
        match self {
            Self::F32 => "f32",
            Self::F16 => "f16",
            Self::U32 => "u32",
            Self::Vec2F32 => "vec2<f32>",
            Self::Vec4F32 => "vec4<f32>",
        }
    }
}

/// Specification of one workgroup-shared memory array (`threadgroup` in MSL, `var<workgroup>` in
/// WGSL, `OpTypeArray` + `OpTypePointer Workgroup` + `OpVariable Workgroup` in SPIR-V 1.6).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SharedBufferSpec {
    /// Valid GPU identifier emitted for this workgroup-shared array (e.g. `"fft_sram"`).
    pub name: &'static str,
    /// `Pod` element type of each entry in the shared array.
    pub elem_ty: SharedElemTy,
    /// Number of elements in the array (must be `> 0`).
    pub len: u32,
}

impl SharedBufferSpec {
    #[inline]
    pub const fn new(name: &'static str, elem_ty: SharedElemTy, len: u32) -> Self {
        Self { name, elem_ty, len }
    }

    /// Total byte footprint of this shared buffer (`None` on `u32` overflow).
    #[inline]
    pub const fn total_bytes(self) -> Option<u32> {
        self.len.checked_mul(self.elem_ty.byte_size())
    }

    /// Whether `len` is a power of two (bounds / butterfly-FFT metadata hashed into `GpuSafetyCert`).
    #[inline]
    pub const fn is_power_of_two_len(self) -> bool {
        self.len.is_power_of_two()
    }
}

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
    /// Declared workgroup-shared memory buffers verified against [`Self::max_shared_bytes`].
    pub shared_buffers: &'a [SharedBufferSpec],
    /// Maximum hardware workgroup-shared SRAM budget in bytes (default: `32_768` bytes).
    pub max_shared_bytes: u32,
    /// Whether opaque `Op::Call` instructions are conservatively treated as convergent
    /// (requiring uniform control flow, per WGSL/SPIR-V soundness). Default: `true`.
    pub treat_calls_as_convergent: bool,
    /// Optional list of `RefId` indices known to be convergent callees even when
    /// `treat_calls_as_convergent` is `false`.
    pub convergent_callees: &'a [u32],
    /// Interprocedural uniformity summaries for called `Conv::GpuDevice` helpers, computed via
    /// [`crate::uniformity::analyze_module_uniformity`].
    pub callee_summaries: &'a [CalleeUniformitySummary],
}

impl<'a> GpuSafetyPolicy<'a> {
    /// Default strict safe-GPU policy:
    /// - Static loop proof elision up to `65_536` iterations (0% overhead)
    /// - `1_000_000` thread-local loop-fuel steps for dynamic/unproven/ray-query loops
    /// - `32_768` bytes (32 KiB) workgroup-shared SRAM budget (Apple Silicon / WGSL default)
    /// - All opaque `Op::Call` sites conservatively treated as convergent
    pub const DEFAULT: Self = Self {
        max_static_iters: 65_536,
        dynamic_loop_fuel: 1_000_000,
        buffer_specs: &[],
        shared_buffers: &[],
        max_shared_bytes: DEFAULT_MAX_SHARED_BYTES,
        treat_calls_as_convergent: true,
        convergent_callees: &[],
        callee_summaries: &[],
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
    pub const fn with_shared_buffers(mut self, shared_buffers: &'a [SharedBufferSpec]) -> Self {
        self.shared_buffers = shared_buffers;
        self
    }

    #[inline]
    pub const fn with_max_shared_bytes(mut self, max_shared_bytes: u32) -> Self {
        self.max_shared_bytes = max_shared_bytes;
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

    #[inline]
    pub const fn with_callee_summaries(
        mut self,
        callee_summaries: &'a [CalleeUniformitySummary],
    ) -> Self {
        self.callee_summaries = callee_summaries;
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
    /// Total workgroup-shared SRAM bytes exceed the hardware/policy threadgroup budget.
    SharedMemoryBudgetExceeded {
        required: u32,
        max: u32,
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
            Self::SharedMemoryBudgetExceeded { required, max } => write!(
                f,
                "GPU workgroup shared memory budget exceeded: required {required} bytes > max {max} bytes"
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
    /// Total verified workgroup-shared SRAM bytes across LIR `WorkgroupShared` slots and
    /// declared [`SharedBufferSpec`] arrays.
    pub shared_memory_bytes: u32,
    /// Number of declared [`SharedBufferSpec`] workgroup-shared arrays verified.
    pub shared_buffer_count: u32,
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
    shared_buffers: UnmanagedVec<'id, SharedBufferSpec>,
    max_shared_bytes: u32,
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

    #[inline]
    pub fn shared_buffers(&self) -> &[SharedBufferSpec] {
        self.shared_buffers.as_slice()
    }

    #[inline]
    pub fn max_shared_bytes(&self) -> u32 {
        self.max_shared_bytes
    }

    /// Releases every flat proof and structured-CFG buffer back into `alloc`.
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.structured.free(alloc);
        self.uniformity.free(alloc);
        self.bounds.free(alloc);
        self.fuel.free(alloc);
        self.shared_buffers.free(alloc);
    }
}

/// Resolves the shared-buffer slice for a verified safe emitter call, preserving Rule-74 safety:
/// - If `opts_shared` is empty, emits the already-verified `kernel.shared_buffers()`.
/// - If `opts_shared == kernel.shared_buffers()`, emits it directly without re-verifying.
/// - If `kernel.shared_buffers()` is empty and `opts_shared` is non-empty, verifies `opts_shared`
///   against `kernel.max_shared_bytes()` before emitting.
/// - If both are non-empty and differ, refuses loudly with [`GpuSafetyError::InvalidPolicy`].
pub(crate) fn resolve_safe_shared_buffers<'a>(
    kernel: &'a VerifiedSafeGpuKernel<'_, '_>,
    opts_shared: &'a [SharedBufferSpec],
) -> Result<&'a [SharedBufferSpec], GpuSafetyError> {
    let verified = kernel.shared_buffers();
    if opts_shared.is_empty() {
        Ok(verified)
    } else if opts_shared == verified {
        Ok(opts_shared)
    } else if verified.is_empty() {
        let _ = crate::bounds::verify_shared_buffers(
            kernel.view(),
            opts_shared,
            kernel.max_shared_bytes(),
        )?;
        Ok(opts_shared)
    } else {
        Err(GpuSafetyError::InvalidPolicy {
            what: "emitter shared_buffers differ from verified kernel shared_buffers",
        })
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

    // 5. Retain verified shared-buffer specs on the proof token (zero stored allocator).
    let mut shared_buffers =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, SharedBufferSpec>| v.free(alloc));
    if !policy.shared_buffers.is_empty() {
        shared_buffers.extend_from_slice(alloc, policy.shared_buffers);
    }

    // 6. Compute deterministic BLAKE3-256 certificate digest over all inputs & proof outcomes.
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
        shared_memory_bytes: bounds.shared_memory_bytes,
        shared_buffer_count: policy.shared_buffers.len() as u32,
    };

    Ok(VerifiedSafeGpuKernel {
        func,
        conv,
        cert,
        structured: LinearGuard::dismiss(structured),
        uniformity: LinearGuard::dismiss(uniformity),
        bounds: LinearGuard::dismiss(bounds),
        fuel: LinearGuard::dismiss(fuel),
        shared_buffers: LinearGuard::dismiss(shared_buffers),
        max_shared_bytes: policy.max_shared_bytes,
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
    h.update(&(policy.callee_summaries.len() as u32).to_le_bytes());
    for summary in policy.callee_summaries {
        h.update(&summary.callee.to_le_bytes());
        let cf_tag = match summary.required_cf {
            None => 0u8,
            Some(u) => (u as u8).saturating_add(1),
        };
        h.update(&[cf_tag, summary.ret_base as u8, summary.ret_param_dep_mask]);
        for pr in summary.param_required {
            let p_tag = match pr {
                None => 0u8,
                Some(u) => (u as u8).saturating_add(1),
            };
            h.update(&[p_tag]);
        }
    }
    h.update(&policy.max_shared_bytes.to_le_bytes());
    h.update(&(policy.shared_buffers.len() as u32).to_le_bytes());
    for spec in policy.shared_buffers {
        h.update(&(spec.name.len() as u32).to_le_bytes());
        h.update(spec.name.as_bytes());
        h.update(&[spec.elem_ty as u8, u8::from(spec.is_power_of_two_len())]);
        h.update(&spec.len.to_le_bytes());
        h.update(&spec.elem_ty.byte_size().to_le_bytes());
        h.update(&spec.elem_ty.align_bytes().to_le_bytes());
    }

    // 3. Proof outcomes.
    h.update(&uniformity.uniform_barriers.to_le_bytes());
    h.update(&uniformity.convergent_ops_checked.to_le_bytes());
    h.update(&bounds.proven_in_bounds.to_le_bytes());
    h.update(&bounds.clamped_static.to_le_bytes());
    h.update(&bounds.clamped_dynamic.to_le_bytes());
    h.update(&bounds.shared_memory_bytes.to_le_bytes());
    h.update(&fuel.statically_bounded_loops.to_le_bytes());
    h.update(&fuel.instrumented_loops.to_le_bytes());
    h.update(&fuel.ray_query_loops.to_le_bytes());

    h.finalize()
}
