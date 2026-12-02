//! Blaze-native SOTA GPU code generation (`blaze-gpu-emit`):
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

pub mod error;
pub mod hot_gpu;
pub mod msl;
pub mod plant;
pub mod spirv;
pub mod structurize;
pub mod wgsl;

#[cfg(test)]
mod tests;

pub use error::EmitError;
pub use hot_gpu::{
    COMPTIME_CONST_DOMAIN, CompiledShaderBlob, ComptimeConstBlob, ConstTableDeltaEntry,
    SHADER_CONTENT_DOMAIN, SHADER_ID_DOMAIN, ShaderBlobOpts, ShaderChangeKind, ShaderContentHash,
    ShaderDelta, ShaderDeltaEntry, ShaderId, ShaderStage, ShaderTarget, UNIFORM_LAYOUT_DOMAIN,
    UniformFieldDiff, UniformFieldDiffKind, UniformFieldOwned, UniformFieldSpec,
    UniformLayoutChange, UniformLayoutSnapshot, UniformLayoutSpec, UniformSchemaHash,
    compile_shader_blob, diff_shader_and_const_blobs, diff_shader_blobs, hash_uniform_layout,
};
pub use msl::{MSL_STD_FLAG, MslOpts, emit_msl};
pub use plant::StructurizePlant;
pub use spirv::{
    BLAZE_GENERATOR_ID, SPIRV_MAGIC, SPIRV_VERSION_1_6, SpirvModule, SpirvOpts, SpirvStats,
    SpirvValidationError, emit_spirv, validate_spirv,
};
pub use structurize::{
    EdgeMove, JumpKind, MAX_SCOPE_DEPTH, RangeU32, Stmt, StmtId, StructuredCfg, StructurizeError,
    SwitchArm, structurize, structurize_planted,
};
pub use wgsl::{WgslOpts, emit_wgsl};
