//! Thin macOS Apple Silicon live hardware driver for Metal GPU compute, Apple Neural Engine
//! (ANE) MIL execution over `IOSurface`, and live microbenchmark hardware calibration.
//!
//! - Strictly `#![no_std]` and `#![deny(blaze::std_use)]`.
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
#![expect(
    clippy::result_large_err,
    reason = "no_std zero-allocation ErrorMsg carries full NSError/MSL/ANE diagnostic text inline"
)]
#![deny(blaze::std_use)]

pub mod abi;
pub mod abi_driver;
#[forbid(unsafe_code)]
pub mod accelerator;
pub mod ane;
pub mod error;
pub mod fp16;
pub mod graph;
#[forbid(unsafe_code)]
pub mod gpu_backend;
pub mod metal;
#[cfg(target_os = "macos")]
mod objc;
pub mod probe_live;
pub mod rt;
pub mod window;

#[cfg(test)]
mod tests;

pub use abi::{
    BarrierCmd, BlendFactor, BlendOp, BlendState, CmdError, CompareOp, CullMode, DepthFormat,
    DepthStencilState, DescriptorHeap, DynamicDrawState, FrameAllocError, GpuAddr, GpuFrameAlloc,
    HazardFlags, HazardTracker, HeapOutOfBounds, MAX_COLOR_ATTACHMENTS, PipelineKey, PixelFormat,
    Pod, RasterState, RootPtr, ScissorRect, StageFlags, StageReadKind, StageWriteKind, TexDesc256,
    TexId, ThinRasterDesc, TimelineSignal, UnifiedCmd, UnifiedCmdBuf, Viewport,
};
pub use abi_driver::{
    MAX_TIMELINE_COUNTERS, MTL_BARRIER_SCOPE_BUFFERS, MTL_BARRIER_SCOPE_BUFFERS_AND_TEXTURES,
    MTL_BARRIER_SCOPE_TEXTURES, MetalFrameBuffer, MetalFrameScope, MetalUnifiedRunner,
    UnifiedExecConfig, UnifiedExecStats, UnifiedPipeline, UnifiedPipelineMeta, UnifiedPlanSummary,
    barrier_metal_scope, resolve_root_offset, validate_unified_plan,
};
pub use accelerator::{
    AcceleratorStatus, AcceleratorTarget, AneCompiledGraph, AneGraphBackend, AneGraphSpec,
    AneTensorBuf, AneTensorDesc, MAX_ANE_TENSORS, SiliconHost, SiliconHostInfo,
};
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
pub use gpu_backend::{
    MAX_METAL_ACCELS, MAX_METAL_BUFFERS, MAX_METAL_KERNELS, MAX_METAL_SUBMISSIONS,
    MetalBackendConfig, MetalGpuBackend, MetalKernelSpec,
};
pub use metal::{
    MetalBuf, MetalBuffer, MetalDevice, MetalDeviceInfo, MetalDispatchTiming, MetalKernel,
    MetalLanguageVersion, MetalPipelineCache, MetalPipelineCacheStats,
    MetalSlotBinding, MetalTexFormat, MetalTexture2d, MetalUniformBinding,
    MTL_PIPELINE_OPTION_FAIL_ON_BINARY_ARCHIVE_MISS, PIPELINE_CACHE_DIR_CAP,
};
#[cfg(target_os = "macos")]
pub use objc::{AutoreleasePool, monotonic_ns};
pub use probe_live::{LiveMetalProbeReport, probe_metal_gpu, probe_metal4_neural_accel};
pub use rt::{MTL_INSTANCE_OPTION_OPAQUE, MetalAccelStruct, MtlInstanceDescriptor};
pub use window::{
    FRAME_RING_LEN, FramePresentTiming, LiveMetalWindow, RtComputePass, RtFrameDesc,
    WindowColorMode, WindowInputState,
};
