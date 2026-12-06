//! Blaze-native SOTA GPU code generation (`blaze-gpu-emit`):
//! - **Safe GPU Shaders REQUIRED by Default** via Rule-74 proof token
//!   [`VerifiedSafeGpuKernel`] + deterministic BLAKE3 [`GpuSafetyCert`] ([`safe_kernel`]):
//!   - WGSL-grade uniformity & convergent-barrier / convergent-call verification ([`uniformity`]).
//!   - `Pod` buffer element, raw-pointer rejection & branchless bounds clamping ([`bounds`]).
//!   - Static bounded-iteration proof (0% overhead) & 1-register thread-local GPU loop-fuel
//!     instrumentation including mandatory ray-traversal loop fuel ([`gpu_fuel`]).
//! - Ramsey "Beyond Relooper" CFG structurizer ([`structurize`]) over [`blaze_lir::Verified`] LIR
//!   reusing [`blaze_lir::cfg::CfgAnalysis`] & [`blaze_lir::cfg::LoopAnalysis`] directly.
//! - Direct **Metal 4 / MSL 4.1** emitter ([`msl`]).
//! - Direct **SPIR-V 1.6** binary emitter + built-in structural/dominance validator ([`spirv`]).
//! - Direct **WGSL** emitter ([`wgsl`]).
//!
//! Strictly `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero third-party deps,
//! and **zero stored allocators**: every owning structure uses Blaze's branded unmanaged linear
//! collections (`BrandedAlloc<'id, A>`, `UnmanagedVec<'id, T>`, `UnmanagedString<'id>`,
//! `DropWith`).

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

pub mod bounds;
pub mod error;
pub mod gpu_fuel;
pub mod hot_gpu;
pub mod msl;
pub mod plant;
pub mod safe_kernel;
pub mod spirv;
pub mod structurize;
pub mod uniformity;
pub mod wgsl;

#[cfg(test)]
mod tests;

pub use bounds::{
    BoundsAction, BoundsPlan, MemAccessPlan, NonPodReason, PtrRoot, analyze_gpu_bounds,
    analyze_gpu_bounds_planted, is_pod_gpu_ty, verify_shared_buffers,
};
pub use error::EmitError;
pub use gpu_fuel::{
    IvRange, LoopFuelAction, LoopFuelPlan, analyze_gpu_loops, analyze_gpu_loops_planted,
};
pub use hot_gpu::{
    BINARY_ARCHIVE_KEY_DOMAIN, COMPTIME_CONST_DOMAIN, CompiledShaderBlob, ComptimeConstBlob,
    ConstTableDeltaEntry, SHADER_CONTENT_DOMAIN, SHADER_ID_DOMAIN, ShaderBlobOpts,
    ShaderChangeKind, ShaderContentHash, ShaderDelta, ShaderDeltaEntry, ShaderId, ShaderStage,
    ShaderTarget, UNIFORM_LAYOUT_DOMAIN, UniformFieldDiff, UniformFieldDiffKind,
    UniformFieldOwned, UniformFieldSpec, UniformLayoutChange, UniformLayoutSnapshot,
    UniformLayoutSpec, UniformSchemaHash, binary_archive_key, compile_shader_blob,
    diff_shader_and_const_blobs, diff_shader_blobs, hash_uniform_layout,
};
pub use msl::{MSL_STD_FLAG, MslOpts, emit_msl, emit_msl_safe, emit_msl_unchecked_opt_out};
pub use plant::{SafetyPlant, StructurizePlant};
pub use safe_kernel::{
    BufferSpec, DEFAULT_MAX_SHARED_BYTES, GpuSafetyCert, GpuSafetyError, GpuSafetyPolicy,
    SharedBufferSpec, SharedElemTy, UnsafeUncheckedGpuOptOut, VerifiedSafeGpuKernel,
    verify_and_harden_gpu_kernel, verify_and_harden_gpu_kernel_planted,
};
pub use spirv::{
    BLAZE_GENERATOR_ID, SPIRV_MAGIC, SPIRV_VERSION_1_6, SpirvModule, SpirvOpts, SpirvStats,
    SpirvValidationError, emit_spirv, emit_spirv_safe, emit_spirv_unchecked_opt_out,
    validate_spirv,
};
pub use structurize::{
    EdgeMove, JumpKind, MAX_SCOPE_DEPTH, RangeU32, Stmt, StmtId, StructuredCfg, StructurizeError,
    SwitchArm, structurize, structurize_planted,
};
pub use uniformity::{
    CalleeUniformitySummary, Uniformity, UniformityReport, analyze_module_uniformity,
    tighten_requirement, verify_uniformity, verify_uniformity_planted,
};
pub use wgsl::{WgslOpts, emit_wgsl, emit_wgsl_safe, emit_wgsl_unchecked_opt_out};
