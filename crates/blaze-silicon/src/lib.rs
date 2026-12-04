//! Thin macOS Apple Silicon live hardware driver for Metal GPU compute, Apple Neural Engine
//! (ANE) MIL execution over `IOSurface`, and live microbenchmark hardware calibration.
//!
//! - Strictly `#![no_std]` and `#![deny(blaze::std_use)]` with zero external crate dependencies.
//! - Zero silent CPU fallbacks (Rule 3): every unavailable device, MSL compile error, pipeline
//!   error, IOSurface error, ANE error, or non-macOS host returns a typed [`SiliconError`].
//! - All `unsafe` FFI is isolated inside `objc`, `metal`, and `ane`, with one unsafe operation
//!   per block and an explicit `// SAFETY:` contract on every block.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::trust(
    unsafe,
    reason = "thin macOS Apple Silicon Metal/ANE/IOSurface FFI driver; every unsafe block states the ObjC/ABI/pointer contract it relies on"
)]
#![allow(
    unsafe_code,
    reason = "thin macOS Apple Silicon Metal/ANE/IOSurface FFI driver; unsafe is confined to FFI wrappers"
)]
#![allow(
    clippy::result_large_err,
    reason = "no_std zero-allocation ErrorMsg carries full NSError/MSL/ANE diagnostic text inline"
)]
#![deny(blaze::std_use)]

pub mod ane;
pub mod error;
pub mod fp16;
pub mod graph;
pub mod metal;
#[cfg(target_os = "macos")]
mod objc;
pub mod probe_live;
pub mod rt;
pub mod window;

#[cfg(test)]
mod tests;

pub use ane::{
    ANE_WEIGHT_BLOB_HEADER_BYTES, AneDeviceInfo, AneEvalTiming, AneProgram, IoSurfaceBuf,
    build_fp16_weight_blob_header,
};
pub use error::{ERROR_MSG_CAP, ErrorMsg, FixedMsg, SiliconError};
pub use fp16::{f16_slice_to_f32, f16_to_f32, f32_slice_to_f16, f32_to_f16};
pub use graph::{
    PassGraph, PingPongTex2d, R32F, ReadbackRing, Rg16F, Rgba8Unorm, Rgba16F, Rgba32F,
    TexFormatMarker, TlasRebuild, TypedTex2d,
};
pub use metal::{
    MetalBuf, MetalBuffer, MetalDevice, MetalDeviceInfo, MetalDispatchTiming, MetalKernel,
    MetalLanguageVersion, MetalPipelineCache, MetalPipelineCacheStats, MetalTexFormat,
    MetalTexture2d, PIPELINE_CACHE_DIR_CAP,
};
#[cfg(target_os = "macos")]
pub use objc::{AutoreleasePool, monotonic_ns};
pub use probe_live::{LiveMetalProbeReport, probe_metal_gpu, probe_metal4_neural_accel};
pub use rt::{MTL_INSTANCE_OPTION_OPAQUE, MetalAccelStruct, MtlInstanceDescriptor};
pub use window::{
    FRAME_RING_LEN, FramePresentTiming, LiveMetalWindow, RtComputePass, WindowColorMode,
    WindowInputState,
};
