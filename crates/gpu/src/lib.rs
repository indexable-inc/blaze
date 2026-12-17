//! Rust on the GPU, the shader side (docs/future/gpu/shaders.md): strictly `#![no_std]` with
//! zero `crates.io` dependencies and zero implicit heap allocations.
//!
//! - [`vec`]: `Vec2`, `Vec3`, `Vec4`, `UVec2`, `UVec3`, `UVec4`, `IVec2`, `IVec3`, `IVec4`, laid
//!   out as Metal's `float4` and the rest, with full integer bitwise ops.
//! - [`mat`]: column-major `#[repr(C)]` `Mat2`, `Mat3`, `Mat4` (`Pod`).
//! - [`math`]: GPU free math functions and deterministic IEEE-754 `#![no_std]` math (`lerp`,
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
//! - [`compute`]: safe disjoint output views ([`compute::Out`], [`Chunks`], [`Tiles`]), Dex-style
//!   typed index sets ([`IndexSet`], [`RangeIx`], [`ProdIx`], [`TiledIx`], [`IxSlice`]),
//!   write-once Destination-Passing Style ([`DpsOut`]), dispatch verification ([`Grid`],
//!   [`LaunchProof`], [`check_launch`]), and phased workgroup shared memory ([`SharedMem`],
//!   [`SharedWrite`] → `.barrier()` → [`SharedRead`]).
//! - [`mod@layout`]: unified CuTe-style 2D and hierarchical N-D tile layouts ([`CuteLayout`],
//!   [`TvLayout`], [`Swizzle`]), TileLang 3-stage layout inference ([`infer_tile_layouts`]),
//!   sealed address-space markers ([`Global`], [`Shared`], [`TensorMem`], [`Reg`]), static
//!   bank-conflict proofs ([`CuteLayout::check_bank_conflicts`] → [`ConflictFreeProof`]), typed
//!   [`TileView`]s, and linear async DMA tokens ([`AsyncCopyToken`] → `.wait()` → `TileView<Shared>`).
//! - [`schedule`]: multi-vendor accelerator capability models ([`TargetModel`]), declarative
//!   [`Schedule`] IR, static verification ([`verify_schedule`] → [`VerifiedSchedule`]), Exo 2
//!   schedule rewrites ([`LoopNest`], [`LoopCursor`]), Helion late config binding ([`LateConfig`],
//!   [`ConfigSpace`], [`bind_config`] → [`BoundKernel`]), and Futhark incremental flattening
//!   ([`FlattenedKernelSet`], [`FlattenVersion`]).
//! - [`spmd`]: zero-cost SPMD uniformity wrappers ([`Uniform`], [`SubgroupUniform`],
//!   [`spmd::Varying`]) matching `blaze-typeck`'s 3-level join-semilattice.
//! - [`diff`]: zero-allocation forward-mode JVP and reverse-mode AD (`bwd_diff`, [`Accum`],
//!   [`PrimalTape`]) over [`emit::IrFn`] shaders.
//! - [`emit_lir`]: real [`BoundKernel`] → structured RVSDG `blaze_gpu_emit::gpu::AirGpuModule` →
//!   `blaze-gpu-emit` verified Metal 4 / MSL, WGSL, SPIR-V 1.6, and NVIDIA PTX 8.4/8.7 lowering
//!   bridge carrying [`blaze_gpu_emit::AirGpuSafetyCert`] (zero Relooper).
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
#![feature(allocator_api, core_float_math)]

#[cfg(test)]
extern crate alloc;

// The macros write `::gpu::...`, which this lets the crate's own shaders and tests use too.
extern crate self as gpu;

// Round the quotient so a partial final group fits even at u32::MAX.
#[inline]
const fn ceil_div(n: u32, d: u32) -> u32 {
    n / d + if n % d == 0 { 0 } else { 1 }
}

// From is unavailable in const functions. GPU hosts have 32- or 64-bit pointers.
const fn u32_from_u8(value: u8) -> u32 {
    u32::from_le_bytes([value, 0, 0, 0])
}

const fn usize_from_u8(value: u8) -> usize {
    usize_from_u32(u32_from_u8(value))
}

const fn usize_from_u16(value: u16) -> usize {
    let [a, b] = value.to_le_bytes();
    usize_from_u32(u32::from_le_bytes([a, b, 0, 0]))
}

const fn usize_from_u32(value: u32) -> usize {
    #[cfg(target_pointer_width = "32")]
    { usize::from_le_bytes(value.to_le_bytes()) }
    #[cfg(target_pointer_width = "64")]
    { usize::from_le_bytes(u64_from_u32(value).to_le_bytes()) }
}

const fn u64_from_u32(value: u32) -> u64 {
    let [a, b, c, d] = value.to_le_bytes();
    u64::from_le_bytes([a, b, c, d, 0, 0, 0, 0])
}

const fn u64_from_usize(value: usize) -> u64 {
    #[cfg(target_pointer_width = "32")]
    { u64_from_u32(u32::from_le_bytes(value.to_le_bytes())) }
    #[cfg(target_pointer_width = "64")]
    { u64::from_le_bytes(value.to_le_bytes()) }
}

pub mod abi;
pub mod compute;
pub mod cpu;
pub mod diff;
pub mod emit;
pub mod emit_abi;
pub mod emit_lir;
pub mod entry;
pub mod fft;
pub mod intrinsic;
pub mod layout;
pub mod mat;
pub mod math;
pub mod mugraph;
pub mod polyhedral_bridge;
pub mod ray;
pub mod schedule;
pub mod slug;
pub mod spmd;
pub mod vec;
pub mod vessel_blueprint;
pub mod worklist;

pub use abi::{
    BarrierCmd, BlendFactor, BlendOp, BlendState, CmdError, CompareOp, CullMode, DepthFormat,
    DepthStencilState, DescriptorHeap, DynamicDrawState, FrameAllocError, GpuAddr, GpuFrameAlloc,
    HazardFlags, HazardTracker, HeapOutOfBounds, PipelineKey, PixelFormat, RasterState, RootPtr,
    ScissorRect, StageFlags, StageReadKind, StageWriteKind, TexDesc256, TexId, ThinRasterDesc,
    TimelineSignal, UnifiedCmd, UnifiedCmdBuf, Viewport,
};
pub use compute::{
    Chunks, DpsOut, Grid, IndexSet, IxSlice, LaunchError, LaunchProof, ProdIx, RangeIx, SharedMem,
    SharedRead, SharedWrite, TiledIx, Tiles, check_launch, check_launch_covered,
    check_launch_entry_covered, check_launch_grid, workgroup_barrier, workgroup_shared,
};
pub use diff::{
    Accum, AccumMode, BwdGrads, DiffArena, DiffError, DiffLang, EvalVal, MAX_BWD_PARAMS,
    MAX_TAPE_STMTS, MAX_UNROLL_ITERS, PrimalTape, emit_msl_bwd_diff, emit_msl_bwd_diff_with,
    emit_msl_symbolic_grad, emit_msl_symbolic_jvp, emit_wgsl_bwd_diff, emit_wgsl_bwd_diff_with,
    emit_wgsl_symbolic_grad, emit_wgsl_symbolic_jvp, eval_bwd_diff_fn, eval_symbolic_grad_fn,
};
pub use emit_abi::{
    RootField, RootFieldTy, UnifiedKernelDesc, UnifiedKernelKind, emit_unified_msl,
    emit_unified_wgsl,
};
pub use emit_lir::{
    CompiledGpuKernel, GpuBackendTarget, LowerGpuError, compile_bound_kernel_verified,
    lower_bound_kernel_to_gpu_air,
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
    AccessAxis, AsyncCopyToken, BankConfig, BankConflict, ConflictFreeProof, CuteLayout, Global,
    LayoutAlgebraError, LayoutConstraintKind, LayoutEdge, LayoutEdgeKind, LayoutGraph,
    LayoutInferError, LayoutNode, LayoutSolution, MAX_EDGES, MAX_MODES, MAX_NODES, MemorySpace,
    Mode, Reg, Shared, SpaceKind, Swizzle, TensorMem, TileView, TvLayout, infer_tile_layouts,
    make_tv_layout, start_async_copy,
};
pub use mat::{Mat2, Mat3, Mat4};
pub use mugraph::{
    ElemOp, MemLevel, MuGraph, MuGraphError, MuGraphStats, MuOp, NodeId, ReduceKind,
    SchwartzZippelCert, SuperoptBudget, TensorShape, VerifiedMuGraph, superoptimize_mugraph,
    verify_schwartz_zippel,
};
pub use polyhedral_bridge::{
    PolyhedralBridgeError, ProvenTilePlan, TileProofKind, apply_independence_proof_to_nest,
    attach_bounds_proofs, bind_proven_tile_nest, prove_permutable_tiled_schedule,
    prove_tiled_schedule,
};
pub use ray::{
    Candidate, Hit, HostTlas, ProceduralAabb, Ray, RayFlags, RayQuery, RtHit, Tlas, Triangle,
};
pub use schedule::{
    AxisBinding, BoundKernel, ConfigSpace, FlattenVersion, FlattenedKernelSet, LateConfig,
    LoopAxis, LoopCursor, LoopNest, MAX_BUFFERS as MAX_SCHEDULE_BUFFERS, MAX_CONFIG_CANDIDATES,
    MAX_LOOPS, OptGoal, RewriteError, Schedule, ScheduleError, StagedBuf, TargetModel, Vendor,
    VerifiedSchedule, bind_config, verify_schedule,
};
pub use spmd::{SubgroupUniform, Uniform, Varying as SpmdVarying};
pub use worklist::{
    AddF32, AddU32, AttentionError, MaxF32, MinF32, Monoid, Worklist, WorklistFull, WorklistStats,
    flash_attention_f32, naive_attention_f32, reduce_seq, reduce_tree, run_worklist,
};

/// What a shader module starts with: `use gpu::prelude::*;`.
pub mod prelude {
    pub use crate::compute::{
        Chunks, DpsOut, Grid, IndexSet, IxSlice, ProdIx, RangeIx, SharedMem, SharedRead,
        SharedWrite, TiledIx, Tiles, workgroup_barrier, workgroup_shared,
    };
    pub use crate::entry::{
        AddressMode, Filter, Flat, InstanceIndex, Linear, Position, RawOut, Sampler, Texture2d,
        Texture2dWrite, Thread, VertexIndex,
    };
    pub use crate::intrinsic::{discard, dpdx, dpdy, fwidth};
    pub use crate::layout::{
        AccessAxis, AsyncCopyToken, BankConfig, CuteLayout, Global, LayoutConstraintKind,
        LayoutEdgeKind, LayoutGraph, LayoutNode, MemorySpace, Mode, Reg, Shared, SpaceKind,
        Swizzle, TensorMem, TileView, TvLayout, infer_tile_layouts,
    };
    pub use crate::mat::{Mat2, Mat3, Mat4};
    pub use crate::math::{
        abs, asfloat, asint, asuint, at, atan2, ceil, cos, cross, distance, dot, exp, exp2,
        f16tof32, f32tof16, faceforward, floor, fma, frac, fract, length, lerp, ln, log2, mix,
        normalize, pow, reflect, refract, round, rsqrt, saturate, select, sign, sin, smoothstep,
        sqrt, step, tan, to_f32, to_u32, trunc,
    };
    pub use crate::ray::{
        Candidate, Hit, ProceduralAabb, Ray, RayFlags, RayQuery, RtHit, Tlas, Triangle,
    };
    pub use crate::schedule::{
        AxisBinding, BoundKernel, ConfigSpace, FlattenVersion, FlattenedKernelSet, LateConfig,
        LoopAxis, LoopCursor, LoopNest, OptGoal, Schedule, TargetModel, Vendor, VerifiedSchedule,
        bind_config,
    };
    pub use crate::spmd::{SubgroupUniform, Uniform, Varying as SpmdVarying};
    pub use crate::vec::{
        IVec2, IVec3, IVec4, UVec2, UVec3, UVec4, Vec2, Vec3, Vec4, ivec2, ivec3, ivec4, uvec2,
        uvec3, uvec4, vec2, vec3, vec4,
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
