//! Blaze-native SOTA GPU code generation & hot-reload delta producer (`blaze-gpu-emit`).
//!
//! All structured GPU emission (**Metal / MSL**, **WGSL**, **SPIR-V 1.6** + validator, and
//! **NVIDIA PTX 8.4 / 8.7**) and GPU safety verification ([`verify_safe_gpu_hlir`],
//! [`HlirGpuSafetyCert`], [`VerifiedSafeGpuHlir`]) delegate directly to [`blaze_hlir`] —
//! **ZERO Relooper** and zero flat-CFG re-structurization (Rule 24 & Rule 30).
//!
//! [`hot_gpu`] owns deterministic shader identity ([`ShaderId`]), content hashing
//! ([`ShaderContentHash`]), uniform layout hashing & field diffing ([`UniformSchemaHash`],
//! [`hash_uniform_layout`]), content-addressed binary archive keys ([`binary_archive_key`]),
//! and minimal live shader + `#[comptime]` LUT hot-reload deltas ([`compile_shader_blob`],
//! [`diff_shader_blobs`], [`diff_shader_and_const_blobs`]).
//!
//! Strictly `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero third-party deps,
//! and **zero stored allocators**.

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

pub mod hot_gpu;
pub mod msl_coop;

#[cfg(test)]
mod tests;

pub use blaze_hlir::{
    DEFAULT_GPU_LOOP_FUEL, DEFAULT_MAX_SHARED_BYTES, DEFAULT_MAX_STATIC_ITERS, GpuAbiMode,
    GpuEmitOpts, GpuSafetyPolicy, HlirGpuSafetyCert, HlirVerifyError, LowerGpuError, PtxEmitOpts,
    PtxTarget, SPIRV_MAGIC, SPIRV_VERSION_1_6, SpirvModule, SpirvStats, SpirvValidationError,
    VerifiedHlir, VerifiedSafeGpuHlir, emit_msl, emit_ptx, emit_spirv, emit_wgsl, validate_spirv,
    verify_module, verify_safe_gpu_hlir,
};
pub use msl_coop::{
    MSL_STD_FLAG, MslCoopBridgeOp, MslCoopElemTy, MslCoopError, MslCoopMatmulMode,
    MslCoopMatmulSpec, MslCoopMatmulStage, MslVersion, emit_msl41_coop_matmul_chain,
};
pub use hot_gpu::{
    BINARY_ARCHIVE_KEY_DOMAIN, COMPTIME_CONST_DOMAIN, CompiledShaderBlob, ComptimeConstBlob,
    ConstTableDeltaEntry, EmitError, SHADER_CONTENT_DOMAIN, SHADER_ID_DOMAIN, ShaderBlobOpts,
    ShaderChangeKind, ShaderContentHash, ShaderDelta, ShaderDeltaEntry, ShaderId, ShaderStage,
    ShaderTarget, UNIFORM_LAYOUT_DOMAIN, UniformFieldDiff, UniformFieldDiffKind,
    UniformFieldOwned, UniformFieldSpec, UniformLayoutChange, UniformLayoutSnapshot,
    UniformLayoutSpec, UniformSchemaHash, binary_archive_key, compile_shader_blob,
    diff_shader_and_const_blobs, diff_shader_blobs, hash_uniform_layout,
};
