//! Live Apple Silicon Metal execution driver for Aaltonen's clean-slate [`crate::abi`]
//! (`RootPtr`, `GpuFrameAlloc`, `HazardTracker`, `BarrierCmd`, `TimelineSignal`, `UnifiedCmdBuf`).
//!
//! Architecture:
//! - **Zero-binding single root pointer**: every `Dispatch` and `SpawnWave` binds ONLY the
//!   unified frame buffer at `[[buffer(0)]]` at the exact byte offset of its `RootPtr<'frame, T>`
//!   (`root.raw() - frame.base_gpu_addr().raw()`).
//! - **Explicit Apple Silicon GPU page-table residency**: every `MTLComputeCommandEncoder` calls
//!   `-[MTLComputeCommandEncoder useResource:usage:]` (`MTLResourceUsageRead | Write`) for the
//!   frame buffer and every resident [`MetalBuffer`] so Metal 3.x/4.x shaders can dereference raw
//!   64-bit `device T*` GPU pointers stored inside `[[buffer(0)]]`.
//! - **In-encoder bitfield barriers**: non-noop [`BarrierCmd`]s issue real
//!   `-[MTLComputeCommandEncoder memoryBarrierWithScope:]` (`MTLBarrierScopeBuffers |
//!   MTLBarrierScopeTextures`) between dispatches without closing the compute encoder.
//! - **Hardware timeline split barriers**: [`TimelineSignal`] `SignalAfter` / `WaitBefore` commands
//!   close the active compute encoder and encode real `MTLSharedEvent` signals/waits on the SAME
//!   `MTLCommandBuffer`, with sans-IO deadlock validation refusing any un-signaled `WaitBefore`.
//! - **Zero silent fallbacks (Rule 3)**: unsupported raster-only commands, unknown `PipelineKey`s,
//!   out-of-range/misaligned `GpuAddr`s, exhausted wave budgets, and non-macOS hosts return typed
//!   [`SiliconError`]s.

use core::marker::PhantomData;

use crate::abi::{
    BarrierCmd, FrameAllocError, GpuAddr, GpuFrameAlloc, PipelineKey, Pod, RootPtr, UnifiedCmd,
    UnifiedCmdBuf,
};
use crate::error::{ErrorMsg, SiliconError};
use crate::metal::{MetalBuffer, MetalDevice, MetalDispatchTiming, MetalKernel};

#[cfg(target_os = "macos")]
use crate::objc::{self, AutoreleasePool, Id, MtlSize, error_description, msg0, msg1, msg2, msg3, release, sel};

/// `MTLBarrierScopeBuffers` (`1 << 0`) from `<Metal/MTLCommandEncoder.h>`.
pub const MTL_BARRIER_SCOPE_BUFFERS: usize = 1 << 0;

/// `MTLBarrierScopeTextures` (`1 << 1`) from `<Metal/MTLCommandEncoder.h>`.
pub const MTL_BARRIER_SCOPE_TEXTURES: usize = 1 << 1;

/// Combined compute memory barrier scope (`MTLBarrierScopeBuffers | MTLBarrierScopeTextures`).
pub const MTL_BARRIER_SCOPE_BUFFERS_AND_TEXTURES: usize =
    MTL_BARRIER_SCOPE_BUFFERS | MTL_BARRIER_SCOPE_TEXTURES;

/// Maximum distinct timeline counter GPU addresses tracked in a single `#![no_std]` command buffer.
pub const MAX_TIMELINE_COUNTERS: usize = 16;

/// `MTLResourceUsageRead | MTLResourceUsageWrite` (`1 | 2`).
#[cfg(target_os = "macos")]
const MTL_RESOURCE_USAGE_READ_WRITE: usize = 1 | 2;

/// `MTLCommandBufferStatusCompleted`.
#[cfg(target_os = "macos")]
const MTL_COMMAND_BUFFER_STATUS_COMPLETED: usize = 4;

#[cfg(target_os = "macos")]
#[derive(Clone, Copy)]
struct FrameBacking {
    raw: Id,
    base: GpuAddr,
    len_bytes: usize,
}

/// RAII guard for a (+1) retained `MTLSharedEvent` handle on macOS.
#[cfg(target_os = "macos")]
struct OwnedEvent(Id);

#[cfg(target_os = "macos")]
impl Drop for OwnedEvent {
    fn drop(&mut self) {
        if !self.0.is_null() {
            // SAFETY: `OwnedEvent` exclusively owns a (+1) retained `id<MTLSharedEvent>`.
            unsafe { release(self.0) };
        }
    }
}

/// Converts a [`FrameAllocError`] into a descriptive [`SiliconError`] without `core::fmt`.
fn map_frame_alloc_error(err: FrameAllocError) -> SiliconError {
    let mut msg = ErrorMsg::new();
    match err {
        FrameAllocError::InvalidAlignment { align } => {
            msg.push_str("invalid GPU frame alignment ");
            msg.push_usize(align);
            msg.push_str(" (must be a power of two)");
            SiliconError::InvalidArgument(msg)
        }
        FrameAllocError::SizeMismatch { expected, actual } => {
            msg.push_str("GPU root byte length mismatch: expected ");
            msg.push_usize(expected);
            msg.push_str(" bytes, got ");
            msg.push_usize(actual);
            SiliconError::InvalidArgument(msg)
        }
        FrameAllocError::OutOfMemory { requested, available } => {
            msg.push_str("GPU frame allocator out of memory: requested ");
            msg.push_usize(requested);
            msg.push_str(" bytes, only ");
            msg.push_usize(available);
            msg.push_str(" available");
            SiliconError::MetalBufferFailed(msg)
        }
        FrameAllocError::AddressOverflow => {
            SiliconError::MetalBufferFailed(ErrorMsg::from_str_trunc(err.describe()))
        }
    }
}

#[inline]
fn cmd_err_msg(idx: usize, suffix: &str) -> ErrorMsg {
    let mut msg = ErrorMsg::from_str_trunc("cmd[");
    msg.push_usize(idx);
    msg.push_str("] ");
    msg.push_str(suffix);
    msg
}

#[inline]
fn duplicate_key_err(key: PipelineKey) -> SiliconError {
    let mut msg = ErrorMsg::from_str_trunc("duplicate PipelineKey ");
    msg.push_hex_u64(key.raw());
    msg.push_str(" in unified pipeline table");
    SiliconError::InvalidArgument(msg)
}

#[inline]
fn u64_to_usize_checked(v: u64) -> Option<usize> {
    let [b0, b1, b2, b3, b4, b5, b6, b7] = v.to_le_bytes();
    let p0 = usize::from(u16::from_le_bytes([b0, b1]));
    let p1 = usize::from(u16::from_le_bytes([b2, b3]));
    let p2 = usize::from(u16::from_le_bytes([b4, b5]));
    let p3 = usize::from(u16::from_le_bytes([b6, b7]));
    #[cfg(target_pointer_width = "64")]
    {
        Some(p0 | (p1 << 16) | (p2 << 32) | (p3 << 48))
    }
    #[cfg(not(target_pointer_width = "64"))]
    {
        if p2 == 0 && p3 == 0 {
            Some(p0 | (p1 << 16))
        } else {
            None
        }
    }
}

#[cfg(target_os = "macos")]
#[inline]
fn u32_to_usize(v: u32) -> usize {
    let [b0, b1, b2, b3] = v.to_le_bytes();
    let lo = usize::from(u16::from_le_bytes([b0, b1]));
    let hi = usize::from(u16::from_le_bytes([b2, b3]));
    lo | (hi << 16)
}

#[cfg(target_os = "macos")]
#[inline]
fn f64_nonneg_to_u64(val: f64) -> u64 {
    let bits = val.to_bits();
    let sign = bits >> 63;
    let exp_bits = (bits >> 52) & 0x7FF;
    if sign != 0 || exp_bits < 1023 {
        return 0;
    }
    let exp = exp_bits - 1023;
    if exp >= 64 {
        return u64::MAX;
    }
    let mant = (bits & ((1u64 << 52) - 1)) | (1u64 << 52);
    if exp >= 52 { mant << (exp - 52) } else { mant >> (52 - exp) }
}

/// Per-frame unified-memory GPU bump arena backed by a live `StorageModeShared` [`MetalBuffer`].
///
/// Pairs the buffer's mapped CPU memory with its live 64-bit Apple Silicon GPU virtual address
/// (`-[MTLBuffer gpuAddress]`). Calling [`Self::begin_frame`] resets the bump cursor to byte `0`
/// and returns a lifetime-bound [`MetalFrameScope<'frame>`] that allocates typed `T: Pod` root
/// structs directly into GPU-visible unified memory and issues frame-bound [`RootPtr<'frame, T>`]
/// handles that statically cannot outlive the frame.
pub struct MetalFrameBuffer {
    buffer: MetalBuffer,
}

impl MetalFrameBuffer {
    /// Allocates a new `StorageModeShared` unified frame buffer of `capacity_bytes` bytes.
    pub fn new(device: &MetalDevice, capacity_bytes: usize) -> Result<Self, SiliconError> {
        let buffer = device.new_buffer_shared(capacity_bytes)?;
        Self::from_buffer(buffer)
    }

    /// Wraps an existing `StorageModeShared` [`MetalBuffer`] after verifying a non-zero capacity
    /// and a valid non-null 64-bit GPU virtual address.
    pub fn from_buffer(buffer: MetalBuffer) -> Result<Self, SiliconError> {
        if buffer.len_bytes() == 0 {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "MetalFrameBuffer requires len_bytes > 0",
            )));
        }
        if buffer.gpu_address() == 0 {
            return Err(SiliconError::MetalBufferFailed(ErrorMsg::from_str_trunc(
                "MetalFrameBuffer requires a non-null 64-bit Metal GPU virtual address",
            )));
        }
        Ok(Self { buffer })
    }

    /// Returns the live 64-bit GPU virtual base address (`-[MTLBuffer gpuAddress]`).
    #[inline]
    pub fn gpu_address(&self) -> u64 {
        self.buffer.gpu_address()
    }

    /// Returns the live 64-bit GPU virtual base address wrapped as [`GpuAddr`].
    #[inline]
    pub fn base_gpu_addr(&self) -> GpuAddr {
        GpuAddr::new(self.buffer.gpu_address())
    }

    /// Total byte capacity of this unified frame buffer.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.buffer.len_bytes()
    }

    /// Borrows the underlying [`MetalBuffer`].
    #[inline]
    pub fn buffer(&self) -> &MetalBuffer {
        &self.buffer
    }

    /// Begins a new frame at byte offset `0`, returning a [`MetalFrameScope`] whose `'frame`
    /// lifetime binds every allocated [`RootPtr<'frame, T>`] and [`UnifiedCmdBuf<'frame, N>`]
    /// to this frame buffer.
    #[inline]
    pub fn begin_frame(&mut self) -> MetalFrameScope<'_> {
        let base_gpu_addr = GpuAddr::new(self.buffer.gpu_address());
        let len_bytes = self.buffer.len_bytes();
        #[cfg(target_os = "macos")]
        let raw_buffer = self.buffer.raw_buffer();
        let storage = self.buffer.as_mut_slice::<u8>();
        MetalFrameScope {
            alloc: GpuFrameAlloc::new(storage, base_gpu_addr),
            #[cfg(target_os = "macos")]
            raw_buffer,
            base_gpu_addr,
            len_bytes,
            _buffer_borrow: PhantomData,
        }
    }
}

/// Active per-frame bump allocation scope tying [`GpuFrameAlloc<'frame>`] and
/// [`UnifiedCmdBuf<'frame, N>`] to the backing [`MetalFrameBuffer`].
///
/// While `MetalFrameScope` is alive, its exclusive borrow of the backing [`MetalFrameBuffer`]
/// prevents CPU aliasing; during submission, immutable `&MetalFrameScope` prevents concurrent
/// bump writes while the GPU executes the frame's command buffer.
pub struct MetalFrameScope<'frame> {
    alloc: GpuFrameAlloc<'frame>,
    #[cfg(target_os = "macos")]
    raw_buffer: Id,
    base_gpu_addr: GpuAddr,
    len_bytes: usize,
    _buffer_borrow: PhantomData<&'frame MetalBuffer>,
}

impl<'frame> MetalFrameScope<'frame> {
    /// Bump-allocates a [`Pod`] root struct at 16-byte GPU alignment directly into unified memory,
    /// returning its frame-bound 64-bit [`RootPtr`].
    #[inline]
    pub fn alloc<T: Pod>(&mut self, value: &T) -> Result<RootPtr<'frame, T>, SiliconError> {
        self.alloc.alloc(value).map_err(map_frame_alloc_error)
    }

    /// Bump-allocates a [`Pod`] root struct with an explicit power-of-two byte `align`.
    #[inline]
    pub fn alloc_with_align<T: Pod>(
        &mut self,
        align: usize,
        value: &T,
    ) -> Result<RootPtr<'frame, T>, SiliconError> {
        self.alloc.alloc_with_align(align, value).map_err(map_frame_alloc_error)
    }

    /// Bump-allocates a [`Pod`] root struct at 16-byte GPU alignment and returns both its byte
    /// offset within the backing [`MetalBuffer`] and its frame-bound 64-bit [`RootPtr`].
    #[inline]
    pub fn alloc_with_offset<T: Pod>(
        &mut self,
        value: &T,
    ) -> Result<(usize, RootPtr<'frame, T>), SiliconError> {
        let ptr = self.alloc(value)?;
        let offset = self.offset_of(ptr.addr()).ok_or_else(|| {
            SiliconError::MetalBufferFailed(ErrorMsg::from_str_trunc(
                "allocated RootPtr fell outside MetalFrameScope bounds",
            ))
        })?;
        Ok((offset, ptr))
    }

    /// Borrows the underlying [`GpuFrameAlloc<'frame>`] directly.
    #[inline]
    pub fn alloc_raw(&mut self) -> &mut GpuFrameAlloc<'frame> {
        &mut self.alloc
    }

    /// Creates an empty [`UnifiedCmdBuf`] explicitly tied to this frame's `'frame` lifetime.
    #[inline]
    pub fn cmd_buf<const MAX_CMDS: usize>(&self) -> UnifiedCmdBuf<'frame, MAX_CMDS> {
        UnifiedCmdBuf::for_frame(&self.alloc)
    }

    /// Base 64-bit GPU virtual address of byte `0` of this frame buffer.
    #[inline]
    pub const fn base_gpu_addr(&self) -> GpuAddr {
        self.base_gpu_addr
    }

    /// Total byte capacity of the backing frame buffer.
    #[inline]
    pub const fn capacity(&self) -> usize {
        self.len_bytes
    }

    /// Number of bytes bumped so far in this frame.
    #[inline]
    pub const fn used(&self) -> usize {
        self.alloc.used()
    }

    /// Remaining unallocated bytes in this frame.
    #[inline]
    pub const fn remaining(&self) -> usize {
        self.alloc.remaining()
    }

    /// Slice of all bytes written into the unified frame buffer so far.
    #[inline]
    pub fn written_bytes(&self) -> &[u8] {
        self.alloc.written_bytes()
    }

    /// Resolves a GPU virtual address allocated in this frame to its byte offset inside the
    /// backing [`MetalBuffer`], or `None` if outside `[base, base + used)`.
    #[inline]
    pub fn offset_of(&self, addr: GpuAddr) -> Option<usize> {
        let delta = addr.raw().checked_sub(self.base_gpu_addr.raw())?;
        let offset = u64_to_usize_checked(delta)?;
        (offset < self.alloc.used()).then_some(offset)
    }

    #[cfg(target_os = "macos")]
    #[inline]
    fn raw_buffer(&self) -> Id {
        self.raw_buffer
    }
}

/// Compiled compute pipeline entry registered in a [`MetalUnifiedRunner`] dispatch table.
#[derive(Clone, Copy)]
pub struct UnifiedPipeline<'a> {
    pub key: PipelineKey,
    pub kernel: &'a MetalKernel,
    pub threads_per_tg: [usize; 3],
    /// Threadgroup grid dispatched when invoked via [`UnifiedCmd::SpawnWave`] (default `[1, 1, 1]`).
    pub wave_groups: [u32; 3],
}

impl<'a> UnifiedPipeline<'a> {
    /// Registers a compute kernel under `key` with explicit `threads_per_tg` and default
    /// `[1, 1, 1]` wave grid for [`UnifiedCmd::SpawnWave`].
    #[inline]
    pub const fn compute(
        key: PipelineKey,
        kernel: &'a MetalKernel,
        threads_per_tg: [usize; 3],
    ) -> Self {
        Self { key, kernel, threads_per_tg, wave_groups: [1, 1, 1] }
    }

    /// Sets the threadgroup grid used when this pipeline is launched via [`UnifiedCmd::SpawnWave`].
    #[inline]
    pub const fn with_wave_groups(mut self, wave_groups: [u32; 3]) -> Self {
        self.wave_groups = wave_groups;
        self
    }

    /// Projects this live pipeline into its sans-IO [`UnifiedPipelineMeta`] for validation.
    #[inline]
    pub fn meta(&self) -> UnifiedPipelineMeta {
        UnifiedPipelineMeta {
            key: self.key,
            threads_per_tg: self.threads_per_tg,
            wave_groups: self.wave_groups,
            max_threads_per_tg: self.kernel.max_total_threads_per_threadgroup(),
        }
    }
}

/// Pure sans-IO pipeline metadata used by [`validate_unified_plan`] (sandbox-safe, zero FFI).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UnifiedPipelineMeta {
    pub key: PipelineKey,
    pub threads_per_tg: [usize; 3],
    pub wave_groups: [u32; 3],
    pub max_threads_per_tg: usize,
}

impl UnifiedPipelineMeta {
    /// Creates sans-IO compute pipeline metadata with default `[1, 1, 1]` wave grid.
    #[inline]
    pub const fn compute(
        key: PipelineKey,
        threads_per_tg: [usize; 3],
        max_threads_per_tg: usize,
    ) -> Self {
        Self { key, threads_per_tg, wave_groups: [1, 1, 1], max_threads_per_tg }
    }

    /// Sets the threadgroup grid used by [`UnifiedCmd::SpawnWave`].
    #[inline]
    pub const fn with_wave_groups(mut self, wave_groups: [u32; 3]) -> Self {
        self.wave_groups = wave_groups;
        self
    }
}

/// Execution guardrails for [`MetalUnifiedRunner`] and [`validate_unified_plan`].
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UnifiedExecConfig {
    /// Maximum number of [`UnifiedCmd::SpawnWave`] dispatches allowed in one command buffer.
    ///
    /// Setting `max_spawn_waves = 0` refuses all `SpawnWave` commands with
    /// [`SiliconError::InvalidArgument`].
    pub max_spawn_waves: u32,
}

impl UnifiedExecConfig {
    /// Default execution config (`max_spawn_waves = 64`).
    pub const DEFAULT: Self = Self { max_spawn_waves: 64 };
}

impl Default for UnifiedExecConfig {
    #[inline]
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Deterministic sans-IO summary produced by [`validate_unified_plan`].
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct UnifiedPlanSummary {
    pub dispatches: u32,
    pub waves: u32,
    pub barriers: u32,
    pub timeline_signals: u32,
    pub timeline_waits: u32,
    pub max_timeline_token: u64,
    pub unique_timeline_counters: u32,
    pub encoders_needed: u32,
}

/// Execution telemetry returned after a [`UnifiedCmdBuf`] completes on Apple Silicon Metal.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UnifiedExecStats {
    pub dispatches_encoded: u32,
    pub waves_spawned: u32,
    pub barriers_encoded: u32,
    pub timeline_signals: u32,
    pub timeline_waits: u32,
    /// Highest hardware-confirmed `-[MTLSharedEvent signaledValue]` observed after completion.
    pub last_signaled_token: u64,
    /// Number of `MTLComputeCommandEncoder`s opened inside the single `MTLCommandBuffer`.
    pub encoders_opened: u32,
    pub timing: MetalDispatchTiming,
}

/// Resolves a 64-bit `root` [`GpuAddr`] to its byte offset inside `[frame_base, frame_base + frame_len_bytes)`.
///
/// Refuses null addresses, out-of-bounds addresses, and offsets not 4-byte aligned (Metal
/// constant/device buffer offset requirement on Apple Silicon).
pub fn resolve_root_offset(
    root: GpuAddr,
    frame_base: GpuAddr,
    frame_len_bytes: usize,
) -> Result<usize, SiliconError> {
    if frame_base.is_null() || frame_len_bytes == 0 {
        return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
            "frame buffer requires non-null GPU base address and length > 0",
        )));
    }
    if root.is_null() {
        return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
            "UnifiedCmd root GpuAddr is null",
        )));
    }
    let Some(delta) = root.raw().checked_sub(frame_base.raw()) else {
        let mut msg = ErrorMsg::from_str_trunc("root GpuAddr ");
        msg.push_hex_u64(root.raw());
        msg.push_str(" precedes frame buffer base ");
        msg.push_hex_u64(frame_base.raw());
        return Err(SiliconError::InvalidArgument(msg));
    };
    let Ok(offset) = usize::try_from(delta) else {
        let mut msg = ErrorMsg::from_str_trunc("root offset ");
        msg.push_u64(delta);
        msg.push_str(" overflows usize");
        return Err(SiliconError::InvalidArgument(msg));
    };
    if offset >= frame_len_bytes {
        let mut msg = ErrorMsg::from_str_trunc("root GpuAddr ");
        msg.push_hex_u64(root.raw());
        msg.push_str(" (offset ");
        msg.push_usize(offset);
        msg.push_str(") exceeds frame buffer length ");
        msg.push_usize(frame_len_bytes);
        return Err(SiliconError::InvalidArgument(msg));
    }
    if !offset.is_multiple_of(4) {
        let mut msg = ErrorMsg::from_str_trunc("root offset ");
        msg.push_usize(offset);
        msg.push_str(" is not 4-byte aligned for Metal buffer(0) binding");
        return Err(SiliconError::InvalidArgument(msg));
    }
    Ok(offset)
}

/// Maps a [`BarrierCmd`] to its Metal `MTLBarrierScope` bitmask for a compute command encoder.
///
/// Returns `0` for no-op barriers, and `MTLBarrierScopeBuffers | MTLBarrierScopeTextures` (`3`)
/// for every active barrier so both 64-bit indirect buffer pointers and bindless texture/descriptor
/// writes are synchronized cleanly on Apple Silicon.
#[inline]
pub const fn barrier_metal_scope(barrier: BarrierCmd) -> usize {
    if barrier.is_noop() { 0 } else { MTL_BARRIER_SCOPE_BUFFERS_AND_TEXTURES }
}

/// Validates a recorded [`UnifiedCmd`] stream against frame bounds, pipeline metadata, timeline
/// signal/wait causality, and wave-spawn budgets without touching Metal FFI (Rule 14: sans-IO core).
pub fn validate_unified_plan(
    cmds: &[UnifiedCmd],
    frame_base: GpuAddr,
    frame_len_bytes: usize,
    pipelines: &[UnifiedPipelineMeta],
    config: UnifiedExecConfig,
) -> Result<UnifiedPlanSummary, SiliconError> {
    for (i, pi) in pipelines.iter().enumerate() {
        for pj in pipelines.iter().skip(i + 1) {
            if pi.key == pj.key {
                return Err(duplicate_key_err(pi.key));
            }
        }
    }
    validate_unified_cmds_with(
        cmds,
        frame_base,
        frame_len_bytes,
        |key| pipelines.iter().find(|p| p.key == key).copied(),
        config,
    )
}

fn validate_pipeline_threads(
    meta: &UnifiedPipelineMeta,
    groups: [u32; 3],
    label: &str,
) -> Result<(), SiliconError> {
    if groups[0] == 0 || groups[1] == 0 || groups[2] == 0 {
        let mut msg = ErrorMsg::from_str_trunc(label);
        msg.push_str(" requires non-zero workgroup grid (got [");
        msg.push_u64(u64::from(groups[0]));
        msg.push_str(", ");
        msg.push_u64(u64::from(groups[1]));
        msg.push_str(", ");
        msg.push_u64(u64::from(groups[2]));
        msg.push_str("])");
        return Err(SiliconError::InvalidArgument(msg));
    }
    let tg = meta.threads_per_tg;
    if tg[0] == 0 || tg[1] == 0 || tg[2] == 0 {
        let mut msg = ErrorMsg::from_str_trunc(label);
        msg.push_str(" requires non-zero threads_per_tg (got [");
        msg.push_usize(tg[0]);
        msg.push_str(", ");
        msg.push_usize(tg[1]);
        msg.push_str(", ");
        msg.push_usize(tg[2]);
        msg.push_str("])");
        return Err(SiliconError::InvalidArgument(msg));
    }
    let total_tg = tg[0].saturating_mul(tg[1]).saturating_mul(tg[2]);
    if meta.max_threads_per_tg == 0 || total_tg > meta.max_threads_per_tg {
        let mut msg = ErrorMsg::from_str_trunc(label);
        msg.push_str(" threads_per_tg (");
        msg.push_usize(total_tg);
        msg.push_str(") exceeds pipeline max (");
        msg.push_usize(meta.max_threads_per_tg);
        msg.push_str(")");
        return Err(SiliconError::InvalidArgument(msg));
    }
    Ok(())
}

fn validate_unified_cmds_with<F>(
    cmds: &[UnifiedCmd],
    frame_base: GpuAddr,
    frame_len_bytes: usize,
    lookup_pipeline: F,
    config: UnifiedExecConfig,
) -> Result<UnifiedPlanSummary, SiliconError>
where
    F: Fn(PipelineKey) -> Option<UnifiedPipelineMeta>,
{
    if cmds.is_empty() {
        return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
            "execute_unified_cmds requires at least one command",
        )));
    }
    if frame_base.is_null() || frame_len_bytes == 0 {
        return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
            "execute_unified_cmds requires non-null frame buffer base and length > 0",
        )));
    }

    let mut summary = UnifiedPlanSummary::default();
    let mut timeline_state: [Option<(GpuAddr, u64)>; MAX_TIMELINE_COUNTERS] =
        [None; MAX_TIMELINE_COUNTERS];
    let mut timeline_count = 0usize;
    let mut encoder_open = false;

    for (idx, cmd) in cmds.iter().enumerate() {
        match *cmd {
            UnifiedCmd::Dispatch { pipeline_id, root, groups } => {
                let meta = lookup_pipeline(pipeline_id).ok_or_else(|| {
                    let mut msg = cmd_err_msg(idx, "Dispatch references unknown PipelineKey ");
                    msg.push_hex_u64(pipeline_id.raw());
                    SiliconError::InvalidArgument(msg)
                })?;
                validate_pipeline_threads(&meta, groups, "Dispatch")?;
                let _offset = resolve_root_offset(root, frame_base, frame_len_bytes)?;
                if !encoder_open {
                    summary.encoders_needed += 1;
                    encoder_open = true;
                }
                summary.dispatches += 1;
            }
            UnifiedCmd::SpawnWave { kernel_id, root, budget_remaining: _ } => {
                if config.max_spawn_waves == 0 || summary.waves >= config.max_spawn_waves {
                    let mut msg =
                        cmd_err_msg(idx, "SpawnWave refused: wave budget exhausted (max_spawn_waves=");
                    msg.push_u64(u64::from(config.max_spawn_waves));
                    msg.push_str(")");
                    return Err(SiliconError::InvalidArgument(msg));
                }
                let meta = lookup_pipeline(kernel_id).ok_or_else(|| {
                    let mut msg = cmd_err_msg(idx, "SpawnWave references unknown PipelineKey ");
                    msg.push_hex_u64(kernel_id.raw());
                    SiliconError::InvalidArgument(msg)
                })?;
                validate_pipeline_threads(&meta, meta.wave_groups, "SpawnWave")?;
                let _offset = resolve_root_offset(root, frame_base, frame_len_bytes)?;
                if !encoder_open {
                    summary.encoders_needed += 1;
                    encoder_open = true;
                }
                summary.waves += 1;
            }
            UnifiedCmd::Barrier(barrier) => {
                if !barrier.is_noop() && encoder_open {
                    summary.barriers += 1;
                }
            }
            UnifiedCmd::SignalAfter(sig) => {
                if sig.counter_addr.is_null() {
                    return Err(SiliconError::InvalidArgument(cmd_err_msg(
                        idx,
                        "SignalAfter has null counter_addr",
                    )));
                }
                if sig.stage.is_empty() {
                    return Err(SiliconError::InvalidArgument(cmd_err_msg(
                        idx,
                        "SignalAfter has empty StageFlags",
                    )));
                }
                if let Some(slot) =
                    timeline_state.iter_mut().take(timeline_count).find(|entry| {
                        matches!(entry, Some((addr, _)) if *addr == sig.counter_addr)
                    })
                {
                    if let Some((_, prev_token)) = slot {
                        if sig.token < *prev_token {
                            let mut msg = cmd_err_msg(idx, "SignalAfter token ");
                            msg.push_u64(sig.token);
                            msg.push_str(" regresses below prior token ");
                            msg.push_u64(*prev_token);
                            msg.push_str(" on ");
                            msg.push_hex_u64(sig.counter_addr.raw());
                            return Err(SiliconError::InvalidArgument(msg));
                        }
                        *prev_token = sig.token;
                    }
                } else {
                    let Some(slot) = timeline_state.get_mut(timeline_count) else {
                        let mut msg = cmd_err_msg(idx, "exceeded MAX_TIMELINE_COUNTERS (");
                        msg.push_usize(MAX_TIMELINE_COUNTERS);
                        msg.push_str(")");
                        return Err(SiliconError::InvalidArgument(msg));
                    };
                    *slot = Some((sig.counter_addr, sig.token));
                    timeline_count += 1;
                    summary.unique_timeline_counters += 1;
                }
                if sig.token > summary.max_timeline_token {
                    summary.max_timeline_token = sig.token;
                }
                encoder_open = false;
                summary.timeline_signals += 1;
            }
            UnifiedCmd::WaitBefore(sig) => {
                if sig.counter_addr.is_null() {
                    return Err(SiliconError::InvalidArgument(cmd_err_msg(
                        idx,
                        "WaitBefore has null counter_addr",
                    )));
                }
                if sig.stage.is_empty() {
                    return Err(SiliconError::InvalidArgument(cmd_err_msg(
                        idx,
                        "WaitBefore has empty StageFlags",
                    )));
                }
                let signaled = timeline_state
                    .iter()
                    .take(timeline_count)
                    .find_map(|entry| match *entry {
                        Some((addr, tok)) if addr == sig.counter_addr => Some(tok),
                        _ => None,
                    })
                    .unwrap_or(0);
                if sig.token > signaled {
                    let mut msg = cmd_err_msg(idx, "WaitBefore token ");
                    msg.push_u64(sig.token);
                    msg.push_str(" on ");
                    msg.push_hex_u64(sig.counter_addr.raw());
                    msg.push_str(" exceeds last SignalAfter (");
                    msg.push_u64(signaled);
                    msg.push_str(") — refusing to prevent GPU hang");
                    return Err(SiliconError::InvalidArgument(msg));
                }
                encoder_open = false;
                summary.timeline_waits += 1;
            }
            UnifiedCmd::DrawIndirect { .. } => {
                return Err(SiliconError::InvalidArgument(cmd_err_msg(
                    idx,
                    "DrawIndirect requires a raster render pass (unsupported by compute UnifiedCmdBuf executor)",
                )));
            }
            UnifiedCmd::KickMeshlets { .. } => {
                return Err(SiliconError::InvalidArgument(cmd_err_msg(
                    idx,
                    "KickMeshlets requires a mesh/raster render pass (unsupported by compute UnifiedCmdBuf executor)",
                )));
            }
            UnifiedCmd::SetDynamicState(_) => {
                return Err(SiliconError::InvalidArgument(cmd_err_msg(
                    idx,
                    "SetDynamicState is raster-only state (unsupported by compute UnifiedCmdBuf executor)",
                )));
            }
            UnifiedCmd::SetDepthStencil(_) => {
                return Err(SiliconError::InvalidArgument(cmd_err_msg(
                    idx,
                    "SetDepthStencil is raster-only state (unsupported by compute UnifiedCmdBuf executor)",
                )));
            }
            UnifiedCmd::SetBlendState(_) => {
                return Err(SiliconError::InvalidArgument(cmd_err_msg(
                    idx,
                    "SetBlendState is raster-only state (unsupported by compute UnifiedCmdBuf executor)",
                )));
            }
        }
    }

    Ok(summary)
}

/// Live Apple Silicon Metal executor for recorded [`UnifiedCmdBuf`] command streams.
#[derive(Clone, Copy)]
pub struct MetalUnifiedRunner<'a> {
    device: &'a MetalDevice,
    config: UnifiedExecConfig,
}

impl<'a> MetalUnifiedRunner<'a> {
    /// Creates a runner over `device` using [`UnifiedExecConfig::DEFAULT`].
    #[inline]
    pub const fn new(device: &'a MetalDevice) -> Self {
        Self { device, config: UnifiedExecConfig::DEFAULT }
    }

    /// Creates a runner over `device` with an explicit [`UnifiedExecConfig`].
    #[inline]
    pub const fn with_config(device: &'a MetalDevice, config: UnifiedExecConfig) -> Self {
        Self { device, config }
    }

    /// Returns the configured [`UnifiedExecConfig`].
    #[inline]
    pub const fn config(&self) -> UnifiedExecConfig {
        self.config
    }

    /// Executes a frame-bound [`UnifiedCmdBuf`] against `frame` in ONE Metal command buffer.
    pub fn execute<'frame, const MAX_CMDS: usize>(
        &self,
        cmd_buf: &UnifiedCmdBuf<'frame, MAX_CMDS>,
        frame: &MetalFrameScope<'frame>,
        pipelines: &[UnifiedPipeline<'_>],
        resident_buffers: &[&MetalBuffer],
    ) -> Result<UnifiedExecStats, SiliconError> {
        self.device.execute_unified_cmds_with_config(
            cmd_buf,
            frame,
            pipelines,
            resident_buffers,
            self.config,
        )
    }

    /// Executes a raw slice of [`UnifiedCmd`]s against a unified `frame_buffer` in ONE Metal
    /// command buffer.
    pub fn execute_slice(
        &self,
        cmds: &[UnifiedCmd],
        frame_buffer: &MetalBuffer,
        pipelines: &[UnifiedPipeline<'_>],
        resident_buffers: &[&MetalBuffer],
    ) -> Result<UnifiedExecStats, SiliconError> {
        self.device.execute_unified_slice_with_config(
            cmds,
            frame_buffer,
            pipelines,
            resident_buffers,
            self.config,
        )
    }
}

impl MetalDevice {
    /// Executes a frame-bound [`UnifiedCmdBuf`] on Apple Silicon Metal in ONE `MTLCommandBuffer`
    /// using [`UnifiedExecConfig::DEFAULT`].
    pub fn execute_unified_cmds<'frame, const MAX_CMDS: usize>(
        &self,
        cmd_buf: &UnifiedCmdBuf<'frame, MAX_CMDS>,
        frame: &MetalFrameScope<'frame>,
        pipelines: &[UnifiedPipeline<'_>],
        resident_buffers: &[&MetalBuffer],
    ) -> Result<UnifiedExecStats, SiliconError> {
        self.execute_unified_cmds_with_config(
            cmd_buf,
            frame,
            pipelines,
            resident_buffers,
            UnifiedExecConfig::DEFAULT,
        )
    }

    /// Executes a frame-bound [`UnifiedCmdBuf`] on Apple Silicon Metal in ONE `MTLCommandBuffer`
    /// with explicit [`UnifiedExecConfig`].
    #[cfg(target_os = "macos")]
    pub fn execute_unified_cmds_with_config<'frame, const MAX_CMDS: usize>(
        &self,
        cmd_buf: &UnifiedCmdBuf<'frame, MAX_CMDS>,
        frame: &MetalFrameScope<'frame>,
        pipelines: &[UnifiedPipeline<'_>],
        resident_buffers: &[&MetalBuffer],
        config: UnifiedExecConfig,
    ) -> Result<UnifiedExecStats, SiliconError> {
        self.execute_unified_raw(
            cmd_buf.commands(),
            FrameBacking {
                raw: frame.raw_buffer(),
                base: frame.base_gpu_addr(),
                len_bytes: frame.capacity(),
            },
            pipelines,
            resident_buffers,
            config,
        )
    }

    /// Refuses cleanly on non-macOS hosts (Rule 3: zero silent fallbacks).
    #[cfg(not(target_os = "macos"))]
    pub fn execute_unified_cmds_with_config<'frame, const MAX_CMDS: usize>(
        &self,
        _cmd_buf: &UnifiedCmdBuf<'frame, MAX_CMDS>,
        _frame: &MetalFrameScope<'frame>,
        _pipelines: &[UnifiedPipeline<'_>],
        _resident_buffers: &[&MetalBuffer],
        _config: UnifiedExecConfig,
    ) -> Result<UnifiedExecStats, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "UnifiedCmdBuf Metal execution requires macOS",
        )))
    }

    /// Executes a raw slice of [`UnifiedCmd`]s against a unified `frame_buffer` in ONE
    /// `MTLCommandBuffer` using [`UnifiedExecConfig::DEFAULT`].
    pub fn execute_unified_slice(
        &self,
        cmds: &[UnifiedCmd],
        frame_buffer: &MetalBuffer,
        pipelines: &[UnifiedPipeline<'_>],
        resident_buffers: &[&MetalBuffer],
    ) -> Result<UnifiedExecStats, SiliconError> {
        self.execute_unified_slice_with_config(
            cmds,
            frame_buffer,
            pipelines,
            resident_buffers,
            UnifiedExecConfig::DEFAULT,
        )
    }

    /// Executes a raw slice of [`UnifiedCmd`]s against a unified `frame_buffer` in ONE
    /// `MTLCommandBuffer` with explicit [`UnifiedExecConfig`].
    #[cfg(target_os = "macos")]
    pub fn execute_unified_slice_with_config(
        &self,
        cmds: &[UnifiedCmd],
        frame_buffer: &MetalBuffer,
        pipelines: &[UnifiedPipeline<'_>],
        resident_buffers: &[&MetalBuffer],
        config: UnifiedExecConfig,
    ) -> Result<UnifiedExecStats, SiliconError> {
        self.execute_unified_raw(
            cmds,
            FrameBacking {
                raw: frame_buffer.raw_buffer(),
                base: GpuAddr::new(frame_buffer.gpu_address()),
                len_bytes: frame_buffer.len_bytes(),
            },
            pipelines,
            resident_buffers,
            config,
        )
    }

    /// Refuses cleanly on non-macOS hosts (Rule 3: zero silent fallbacks).
    #[cfg(not(target_os = "macos"))]
    pub fn execute_unified_slice_with_config(
        &self,
        _cmds: &[UnifiedCmd],
        _frame_buffer: &MetalBuffer,
        _pipelines: &[UnifiedPipeline<'_>],
        _resident_buffers: &[&MetalBuffer],
        _config: UnifiedExecConfig,
    ) -> Result<UnifiedExecStats, SiliconError> {
        Err(SiliconError::UnsupportedPlatform(ErrorMsg::from_str_trunc(
            "UnifiedCmdBuf Metal execution requires macOS",
        )))
    }

    #[cfg(target_os = "macos")]
    fn execute_unified_raw(
        &self,
        cmds: &[UnifiedCmd],
        frame: FrameBacking,
        pipelines: &[UnifiedPipeline<'_>],
        resident_buffers: &[&MetalBuffer],
        config: UnifiedExecConfig,
    ) -> Result<UnifiedExecStats, SiliconError> {
        let FrameBacking { raw: frame_raw, base: frame_base, len_bytes: frame_len_bytes } = frame;
        // Reject duplicate PipelineKeys up front so dispatch lookup is always unambiguous.
        for (i, pi) in pipelines.iter().enumerate() {
            for pj in pipelines.iter().skip(i + 1) {
                if pi.key == pj.key {
                    return Err(duplicate_key_err(pi.key));
                }
            }
        }

        // Sans-IO preflight validation: fails loudly before opening any Metal command buffer.
        let _plan = validate_unified_cmds_with(
            cmds,
            frame_base,
            frame_len_bytes,
            |key| pipelines.iter().find(|p| p.key == key).map(UnifiedPipeline::meta),
            config,
        )?;

        let _pool = AutoreleasePool::new();
        let host_start = objc::monotonic_ns();

        // SAFETY: `self.raw_queue()` is a valid `id<MTLCommandQueue>`; `-commandBuffer` returns
        // an autoreleased `id<MTLCommandBuffer>` or nil.
        let cmd_buf: Id = unsafe { msg0(self.raw_queue(), sel(c"commandBuffer")) };
        if cmd_buf.is_null() {
            return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                "MTLCommandQueue::commandBuffer returned nil during execute_unified_cmds",
            )));
        }

        let mut shared_events: [Option<(GpuAddr, OwnedEvent)>; MAX_TIMELINE_COUNTERS] =
            core::array::from_fn(|_| None);
        let mut event_count = 0usize;
        let mut active_enc: Option<Id> = None;

        let mut dispatches_encoded = 0u32;
        let mut waves_spawned = 0u32;
        let mut barriers_encoded = 0u32;
        let mut timeline_signals = 0u32;
        let mut timeline_waits = 0u32;
        let mut encoders_opened = 0u32;

        // Opens a compute encoder lazily and declares `frame_raw` + all `resident_buffers`
        // resident on the GPU page tables so 64-bit `device T*` pointers inside `[[buffer(0)]]`
        // dereference cleanly on Apple Silicon.
        let ensure_encoder = |active_enc: &mut Option<Id>,
                              encoders_opened: &mut u32|
         -> Result<Id, SiliconError> {
            if let Some(enc) = *active_enc {
                return Ok(enc);
            }
            // SAFETY: `cmd_buf` is a live `id<MTLCommandBuffer>` with no active encoder;
            // `-computeCommandEncoder` returns an autoreleased `id<MTLComputeCommandEncoder>`.
            let enc: Id = unsafe { msg0(cmd_buf, sel(c"computeCommandEncoder")) };
            if enc.is_null() {
                return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                    "MTLCommandBuffer::computeCommandEncoder returned nil",
                )));
            }
            // SAFETY: `enc` and `frame_raw` are valid Metal objects; declares frame buffer
            // resident for any self-referential 64-bit pointers stored inside root structs.
            unsafe {
                msg2::<Id, usize, ()>(
                    enc,
                    sel(c"useResource:usage:"),
                    frame_raw,
                    MTL_RESOURCE_USAGE_READ_WRITE,
                );
            }
            for buf in resident_buffers {
                // SAFETY: `enc` and `buf.raw_buffer()` are valid Metal objects; declares GPU
                // residency (`MTLResourceUsageRead | Write`) for 64-bit `device T*` pointers.
                unsafe {
                    msg2::<Id, usize, ()>(
                        enc,
                        sel(c"useResource:usage:"),
                        buf.raw_buffer(),
                        MTL_RESOURCE_USAGE_READ_WRITE,
                    );
                }
            }
            *active_enc = Some(enc);
            *encoders_opened += 1;
            Ok(enc)
        };

        let close_encoder = |active_enc: &mut Option<Id>| {
            if let Some(enc) = active_enc.take() {
                // SAFETY: `enc` is the currently active `MTLComputeCommandEncoder` on `cmd_buf`.
                unsafe { msg0::<()>(enc, sel(c"endEncoding")) };
            }
        };

        let get_or_create_event = |counter_addr: GpuAddr,
                                   shared_events: &mut [Option<(GpuAddr, OwnedEvent)>;
                                            MAX_TIMELINE_COUNTERS],
                                   event_count: &mut usize|
         -> Result<Id, SiliconError> {
            for slot in shared_events.iter().take(*event_count) {
                if let Some((addr, ev)) = slot
                    && *addr == counter_addr
                {
                    return Ok(ev.0);
                }
            }
            let Some(dest_slot) = shared_events.get_mut(*event_count) else {
                let mut msg = ErrorMsg::from_str_trunc("exceeded MAX_TIMELINE_COUNTERS (");
                msg.push_usize(MAX_TIMELINE_COUNTERS);
                msg.push_str(") live MTLSharedEvents");
                return Err(SiliconError::InvalidArgument(msg));
            };
            // SAFETY: `self.raw_device()` is a valid `id<MTLDevice>`; `-newSharedEvent` returns
            // an owned (+1) `id<MTLSharedEvent>` or nil.
            let raw_ev: Id = unsafe { msg0(self.raw_device(), sel(c"newSharedEvent")) };
            if raw_ev.is_null() {
                return Err(SiliconError::MetalExecutionFailed(ErrorMsg::from_str_trunc(
                    "MTLDevice::newSharedEvent returned nil",
                )));
            }
            *dest_slot = Some((counter_addr, OwnedEvent(raw_ev)));
            *event_count += 1;
            Ok(raw_ev)
        };

        for cmd in cmds {
            match *cmd {
                UnifiedCmd::Dispatch { pipeline_id, root, groups } => {
                    let Some(pipeline) = pipelines.iter().find(|p| p.key == pipeline_id) else {
                        close_encoder(&mut active_enc);
                        return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                            "unknown PipelineKey during dispatch encoding",
                        )));
                    };
                    let offset = match resolve_root_offset(root, frame_base, frame_len_bytes) {
                        Ok(off) => off,
                        Err(e) => {
                            close_encoder(&mut active_enc);
                            return Err(e);
                        }
                    };
                    let enc = ensure_encoder(&mut active_enc, &mut encoders_opened)?;
                    let tg_grid = MtlSize {
                        width: u32_to_usize(groups[0]),
                        height: u32_to_usize(groups[1]),
                        depth: u32_to_usize(groups[2]),
                    };
                    let tg_size = MtlSize {
                        width: pipeline.threads_per_tg[0],
                        height: pipeline.threads_per_tg[1],
                        depth: pipeline.threads_per_tg[2],
                    };
                    // SAFETY: `enc`, `pipeline.kernel.raw_pipeline()`, and `frame_raw` are valid
                    // Metal objects; `offset` was validated in-bounds and 4-byte aligned above.
                    unsafe {
                        msg1::<Id, ()>(
                            enc,
                            sel(c"setComputePipelineState:"),
                            pipeline.kernel.raw_pipeline(),
                        );
                        msg3::<Id, usize, usize, ()>(
                            enc,
                            sel(c"setBuffer:offset:atIndex:"),
                            frame_raw,
                            offset,
                            0usize,
                        );
                        msg2::<MtlSize, MtlSize, ()>(
                            enc,
                            sel(c"dispatchThreadgroups:threadsPerThreadgroup:"),
                            tg_grid,
                            tg_size,
                        );
                    }
                    dispatches_encoded += 1;
                }
                UnifiedCmd::SpawnWave { kernel_id, root, budget_remaining: _ } => {
                    let Some(pipeline) = pipelines.iter().find(|p| p.key == kernel_id) else {
                        close_encoder(&mut active_enc);
                        return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                            "unknown PipelineKey during SpawnWave encoding",
                        )));
                    };
                    let offset = match resolve_root_offset(root, frame_base, frame_len_bytes) {
                        Ok(off) => off,
                        Err(e) => {
                            close_encoder(&mut active_enc);
                            return Err(e);
                        }
                    };
                    let enc = ensure_encoder(&mut active_enc, &mut encoders_opened)?;
                    let tg_grid = MtlSize {
                        width: u32_to_usize(pipeline.wave_groups[0]),
                        height: u32_to_usize(pipeline.wave_groups[1]),
                        depth: u32_to_usize(pipeline.wave_groups[2]),
                    };
                    let tg_size = MtlSize {
                        width: pipeline.threads_per_tg[0],
                        height: pipeline.threads_per_tg[1],
                        depth: pipeline.threads_per_tg[2],
                    };
                    // SAFETY: `enc`, `pipeline.kernel.raw_pipeline()`, and `frame_raw` are valid
                    // Metal objects; wave budget and offset were validated above.
                    unsafe {
                        msg1::<Id, ()>(
                            enc,
                            sel(c"setComputePipelineState:"),
                            pipeline.kernel.raw_pipeline(),
                        );
                        msg3::<Id, usize, usize, ()>(
                            enc,
                            sel(c"setBuffer:offset:atIndex:"),
                            frame_raw,
                            offset,
                            0usize,
                        );
                        msg2::<MtlSize, MtlSize, ()>(
                            enc,
                            sel(c"dispatchThreadgroups:threadsPerThreadgroup:"),
                            tg_grid,
                            tg_size,
                        );
                    }
                    waves_spawned += 1;
                }
                UnifiedCmd::Barrier(barrier) => {
                    let scope = barrier_metal_scope(barrier);
                    if scope != 0
                        && let Some(enc) = active_enc
                    {
                        // SAFETY: `enc` is an active `MTLComputeCommandEncoder` and `scope` is
                        // `MTLBarrierScopeBuffers | MTLBarrierScopeTextures` (valid in compute).
                        unsafe {
                            msg1::<usize, ()>(enc, sel(c"memoryBarrierWithScope:"), scope);
                        }
                        barriers_encoded += 1;
                    }
                }
                UnifiedCmd::SignalAfter(sig) => {
                    close_encoder(&mut active_enc);
                    let ev =
                        get_or_create_event(sig.counter_addr, &mut shared_events, &mut event_count)?;
                    // SAFETY: No command encoder is active on `cmd_buf`; `ev` is a live
                    // `id<MTLSharedEvent>` (inherits `id<MTLEvent>`) alive until after completion.
                    unsafe {
                        msg2::<Id, u64, ()>(
                            cmd_buf,
                            sel(c"encodeSignalEvent:value:"),
                            ev,
                            sig.token,
                        );
                    }
                    timeline_signals += 1;
                }
                UnifiedCmd::WaitBefore(sig) => {
                    close_encoder(&mut active_enc);
                    let ev =
                        get_or_create_event(sig.counter_addr, &mut shared_events, &mut event_count)?;
                    // SAFETY: No command encoder is active on `cmd_buf`; `ev` is a live
                    // `id<MTLSharedEvent>` already scheduled to be signaled to `>= sig.token`.
                    unsafe {
                        msg2::<Id, u64, ()>(
                            cmd_buf,
                            sel(c"encodeWaitForEvent:value:"),
                            ev,
                            sig.token,
                        );
                    }
                    timeline_waits += 1;
                }
                UnifiedCmd::DrawIndirect { .. }
                | UnifiedCmd::KickMeshlets { .. }
                | UnifiedCmd::SetDynamicState(_)
                | UnifiedCmd::SetDepthStencil(_)
                | UnifiedCmd::SetBlendState(_) => {
                    close_encoder(&mut active_enc);
                    return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                        "raster-only UnifiedCmd rejected by compute Metal executor",
                    )));
                }
            }
        }

        close_encoder(&mut active_enc);

        // SAFETY: All encoders on `cmd_buf` are ended; commit and wait synchronously.
        unsafe {
            msg0::<()>(cmd_buf, sel(c"commit"));
            msg0::<()>(cmd_buf, sel(c"waitUntilCompleted"));
        }

        let host_elapsed_ns = objc::monotonic_ns().saturating_sub(host_start);

        // SAFETY: `cmd_buf` has completed; `-status` returns `MTLCommandBufferStatus` (`usize`).
        let status: usize = unsafe { msg0(cmd_buf, sel(c"status")) };
        if status != MTL_COMMAND_BUFFER_STATUS_COMPLETED {
            // SAFETY: `-error` returns an autoreleased `NSError*` or nil.
            let err_obj: Id = unsafe { msg0(cmd_buf, sel(c"error")) };
            // SAFETY: `err_obj` is nil or a valid `NSError*`.
            let desc = unsafe {
                error_description(err_obj, "UnifiedCmdBuf Metal command buffer did not complete")
            };
            let mut full = ErrorMsg::from_str_trunc("status=");
            full.push_usize(status);
            full.push_str(": ");
            full.push_str(desc.as_str());
            return Err(SiliconError::MetalExecutionFailed(full));
        }

        // SAFETY: `-GPUStartTime` and `-GPUEndTime` return `CFTimeInterval` (`f64` in `d0`).
        let gpu_start: f64 = unsafe { msg0(cmd_buf, sel(c"GPUStartTime")) };
        let gpu_end: f64 = unsafe { msg0(cmd_buf, sel(c"GPUEndTime")) };
        let gpu_elapsed_ns = if gpu_end > gpu_start && gpu_start > 0.0 {
            f64_nonneg_to_u64((gpu_end - gpu_start) * 1_000_000_000.0)
        } else {
            0
        };

        let mut last_signaled_token = 0u64;
        for slot in shared_events.iter().take(event_count) {
            if let Some((_, ev)) = slot {
                // SAFETY: `ev.0` is a live `id<MTLSharedEvent>`; `-signaledValue` returns `uint64_t`.
                let val: u64 = unsafe { msg0(ev.0, sel(c"signaledValue")) };
                if val > last_signaled_token {
                    last_signaled_token = val;
                }
            }
        }

        Ok(UnifiedExecStats {
            dispatches_encoded,
            waves_spawned,
            barriers_encoded,
            timeline_signals,
            timeline_waits,
            last_signaled_token,
            encoders_opened,
            timing: MetalDispatchTiming { gpu_elapsed_ns, host_elapsed_ns },
        })
    }
}
