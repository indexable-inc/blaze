//! Rust on the GPU, the shader side (docs/future/gpu/shaders.md): strictly `#![no_std]` with
//! zero `crates.io` dependencies and zero implicit heap allocations.
//!
//! - [`vec`]: `Vec2`, `Vec3`, `Vec4`, `UVec2`, `UVec3`, `UVec4`, `IVec2`, `IVec3`, `IVec4`, laid
//!   out as Metal's `float4` and the rest, with full integer bitwise ops.
//! - [`mat`]: column-major `#[repr(C)]` `Mat2`, `Mat3`, `Mat4` (`Pod`).
//! - [`math`]: Slang's free functions and deterministic IEEE-754 `#![no_std]` math (`lerp`,
//!   `smoothstep`, `saturate`, `frac`, `fract`, `sign`, `pow`, `exp`, `exp2`, `ln`, `log2`, `sin`,
//!   `cos`, `tan`, `atan2`, `sqrt`, `rsqrt`, `fma`, `cross`, `distance`, `reflect`, `refract`,
//!   `faceforward`, `asuint`, `asint`, `asfloat`, `f32tof16`, `f16tof32`).
//! - [`entry`]: built-ins ([`VertexIndex`], [`InstanceIndex`], [`Position`], [`Thread`]),
//!   interpolation ([`Flat`], [`Linear`]) and resources (`&T`, `&[T]`, [`RawOut`], [`Texture2d`],
//!   [`Sampler`], [`Tlas`]) as types; [`entry::layout`] for Metal's 3-table [`Slot`] and
//!   [`EntryDesc::wgsl_binding`] for flat Vulkan/WGSL `(group, binding)` layouts.
//! - [`abi`]: clean-slate "No Graphics API" hardware ABI upgraded with frame-bound [`RootPtr`]s,
//!   [`GpuFrameAlloc`], 32-bit bindless [`TexId`] [`DescriptorHeap`], compile-time inferred
//!   [`BarrierCmd`]s & [`TimelineSignal`]s, thin PSOs ([`ThinRasterDesc`], [`PipelineKey`]), and
//!   bounded unified-kernel [`UnifiedCmdBuf`] (`spawn_wave`, `kick_meshlet`).
//! - [`compute`]: safe disjoint output views ([`compute::Out`], [`Chunks`], [`Tiles`]), dispatch
//!   verification ([`Grid`], [`LaunchProof`], [`check_launch`]), and phased workgroup shared memory
//!   ([`SharedMem`], [`SharedWrite`] → `.barrier()` → [`SharedRead`]).
//! - [`mod@layout`]: CuTe-style 2D tile layouts ([`Layout`], [`Swizzle`]), sealed address-space markers
//!   ([`Global`], [`Shared`], [`TensorMem`], [`Reg`]), static bank-conflict proofs
//!   ([`check_bank_conflicts`] → [`ConflictFreeProof`]), typed [`TileView`]s, and linear async DMA
//!   tokens ([`AsyncCopyToken`] → `.wait()` → `TileView<Shared>`).
//! - [`schedule`]: multi-vendor accelerator capability models ([`TargetModel`]), declarative
//!   [`Schedule`] IR, and static verification ([`verify_schedule`] → [`VerifiedSchedule`]).
//! - [`worklist`]: algebraic [`Monoid`] tree reductions ([`reduce_tree`], [`reduce_seq`]), bounded
//!   `#![no_std]` persistent wavefront [`Worklist`]s ([`run_worklist`]), and fused online-softmax
//!   [`flash_attention_f32`] vs [`naive_attention_f32`].
//! - [`ray`]: inline ray queries ([`RayQuery`], [`RayFlags`], [`Candidate`], [`Tlas::trace`],
//!   [`Tlas::occluded`]) executing Möller–Trumbore ray-triangle & procedural AABB intersection on CPU.
//! - [`cpu`]: deterministic `#![no_std]` CPU compute dispatcher, phased workgroup runner, 2×2
//!   fragment quad evaluator (`dpdx`, `dpdy`, `fwidth`, `discard`), and software triangle rasterizer.
//! - [`emit`]: zero-dep `#![no_std]` structured Shader IR → MSL 2.4 & WGSL emitter driven by
//!   [`EntryDesc`].
//! - [`emit_abi`]: zero-alloc `#![no_std]` MSL 2.4 & WGSL emitter targeting the clean-slate
//!   single-root-pointer ABI ([`abi`]).

#![cfg_attr(not(test), no_std)]
#![feature(core_float_math)]

// The macros write `::gpu::...`, which this lets the crate's own shaders and tests use too.
extern crate self as gpu;

pub mod abi;
pub mod compute;
pub mod cpu;
pub mod diff;
pub mod emit;
pub mod emit_abi;
pub mod entry;
pub mod fft;
pub mod intrinsic;
pub mod layout;
pub mod mat;
pub mod math;
pub mod ray;
pub mod schedule;
pub mod slug;
pub mod vec;
pub mod vessel_blueprint;
pub mod worklist;

pub use abi::{
    BarrierCmd, BlendFactor, BlendOp, BlendState, CmdError, CompareOp, CullMode, DepthFormat, DepthStencilState,
    DescriptorHeap, DynamicDrawState, FrameAllocError, GpuAddr, GpuFrameAlloc, HazardFlags, HazardTracker,
    HeapOutOfBounds, PipelineKey, PixelFormat, RasterState, RootPtr, ScissorRect, StageFlags, StageReadKind,
    StageWriteKind, TexDesc256, TexId, ThinRasterDesc, TimelineSignal, UnifiedCmd, UnifiedCmdBuf, Viewport,
};
pub use compute::{
    Chunks, Grid, LaunchError, LaunchProof, SharedMem, SharedRead, SharedWrite, Tiles, check_launch,
    check_launch_covered, check_launch_entry_covered, check_launch_grid, workgroup_barrier,
    workgroup_shared,
};
pub use emit_abi::{
    RootField, RootFieldTy, UnifiedKernelDesc, UnifiedKernelKind, emit_unified_msl, emit_unified_wgsl,
};
pub use entry::{
    AddressMode, Code, Entries, Entry, EntryDesc, Field, FieldKind, Filter, Flat, HostTexture2d,
    HostTexture2dWrite, InstanceIndex, Interp, Kind, Linear, MAX_BUFFERS, MAX_SAMPLERS,
    MAX_TEXTURES, MAX_THREADS, Out, Output, Param, ParamDesc, Pod, Position, RawOut, ReadOnly,
    ReadWrite, ResourceParam, Sampler, SamplerAccess, Slot, Stage, Table, Texture2d,
    Texture2dWrite, TextureRead, TextureWrite, Thread, TlasAccess, TypedSlot, UniformAccess, Value,
    ValueTy, Varying, Varyings, VertexIndex, check, layout, layout_fields, mip_chain_texels,
    sizes_slot,
};
pub use gpu_macros::{Pod, ShaderStruct, Varyings, fragment, helper, kernel, vertex};
pub use layout::{
    AccessAxis, AsyncCopyToken, BankConfig, BankConflict, ConflictFreeProof, Global, Layout, MemorySpace, Reg, Shared,
    SpaceKind, Swizzle, TensorMem, TileView, check_bank_conflicts, start_async_copy,
};
pub use mat::{Mat2, Mat3, Mat4};
pub use ray::{Candidate, Hit, HostTlas, ProceduralAabb, Ray, RayFlags, RayQuery, RtHit, Tlas, Triangle};
pub use schedule::{OptGoal, Schedule, ScheduleError, TargetModel, Vendor, VerifiedSchedule, verify_schedule};
pub use worklist::{
    AddF32, AddU32, AttentionError, MaxF32, MinF32, Monoid, Worklist, WorklistFull, WorklistStats,
    flash_attention_f32, naive_attention_f32, reduce_seq, reduce_tree, run_worklist,
};

/// What a shader module starts with: `use gpu::prelude::*;`.
pub mod prelude {
    pub use crate::compute::{
        Chunks, Grid, SharedMem, SharedRead, SharedWrite, Tiles, workgroup_barrier, workgroup_shared,
    };
    pub use crate::entry::{
        AddressMode, Filter, Flat, InstanceIndex, Linear, Position, RawOut, Sampler, Texture2d,
        Texture2dWrite, Thread, VertexIndex,
    };
    pub use crate::intrinsic::{discard, dpdx, dpdy, fwidth};
    pub use crate::layout::{
        AccessAxis, AsyncCopyToken, BankConfig, Global, Layout, MemorySpace, Reg, Shared, SpaceKind, Swizzle,
        TensorMem, TileView,
    };
    pub use crate::mat::{Mat2, Mat3, Mat4};
    pub use crate::math::{
        abs, asfloat, asint, asuint, at, atan2, ceil, cos, cross, distance, dot, exp, exp2, f16tof32, f32tof16,
        faceforward, floor, fma, frac, fract, length, lerp, ln, log2, mix, normalize, pow, reflect, refract, round,
        rsqrt, saturate, select, sign, sin, smoothstep, sqrt, step, tan, to_f32, to_u32, trunc,
    };
    pub use crate::ray::{Candidate, Hit, ProceduralAabb, Ray, RayFlags, RayQuery, RtHit, Tlas, Triangle};
    pub use crate::schedule::{OptGoal, Schedule, TargetModel, Vendor, VerifiedSchedule};
    pub use crate::vec::{
        IVec2, IVec3, IVec4, UVec2, UVec3, UVec4, Vec2, Vec3, Vec4, ivec2, ivec3, ivec4, uvec2, uvec3, uvec4, vec2,
        vec3, vec4,
    };
    pub use crate::worklist::{AddF32, AddU32, MaxF32, MinF32, Monoid, Worklist, WorklistStats};
}

/// The crate's entry points, in one static at the crate root, `GPU_ENTRIES`: what a device build
/// of the crate compiles, found there by its path. Name each `#[gpu::vertex]`,
/// `#[gpu::fragment]` or `#[gpu::kernel]` function by its path from the crate root:
///
/// ```ignore
/// gpu::entries![mascot::mascot_vs, mascot::mascot_fs];
/// ```
#[macro_export]
macro_rules! entries {
    ($($($seg:ident)::+),* $(,)?) => {
        /// This crate's GPU entry points (`gpu::entries!`).
        pub static GPU_ENTRIES: $crate::Entries = $crate::Entries(&[
            $($crate::Entry { desc: &$($seg)::+::ENTRY, code: $crate::Code($($seg)::+ as *const ()) }),*
        ]);
    };
}

#[cfg(test)]
mod tests;
