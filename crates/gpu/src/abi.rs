//! Clean-slate "No Graphics API" hardware ABI with Blaze compile-time safety:
//!
//! - **Zero-binding single root pointer & frame bump memory** ([`GpuAddr`], [`RootPtr`],
//!   [`GpuFrameAlloc`]): every dispatch/draw receives one 64-bit GPU pointer bound to the
//!   command-buffer frame lifetime `'frame`, statically proving `T: Pod` and preventing
//!   use-after-frame.
//! - **Pure-memory 32-bit bindless texture descriptor heap** ([`TexId`], [`TexDesc256`],
//!   [`DescriptorHeap`]): uniform 256-bit (32-byte) descriptors indexed by a compact `u32`
//!   (6× smaller than three 64-bit handles) with `tex_base.offset(k)` material indexing.
//! - **Bitfield barriers & pointer-based timeline split barriers** ([`StageFlags`],
//!   [`HazardFlags`], [`BarrierCmd`], [`TimelineSignal`], [`HazardTracker`]): zero resource
//!   lists, zero cache flushes by default on coherent LLCs (`HazardFlags::NONE`), and
//!   minimal automatic hazard synthesis (including `COLOR_OUT -> FRAGMENT` mobile tile overlap).
//! - **Thin PSOs** ([`ThinRasterDesc`], [`DepthStencilState`], [`BlendState`],
//!   [`DynamicDrawState`], [`PipelineKey`]): only render-target formats, MSAA, and
//!   alpha-to-coverage are baked into [`PipelineKey`]; flipping culling, winding, depth-stencil,
//!   or blend state never triggers PSO permutation explosion.
//! - **Unified kernel command buffer** ([`UnifiedCmd`], [`UnifiedCmdBuf`]): fixed-capacity,
//!   zero-allocation encoder unifying compute `dispatch`, `draw_indirect`, `kick_meshlets`,
//!   split timeline signals, and TDR-safe bounded `spawn_wave`.

use crate::entry::Pod;
use core::error::Error;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::marker::PhantomData;
use core::mem::{align_of, size_of};
use core::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign};

// ---------------------------------------------------------------------------
// 1. Zero-Binding Single Root Pointer & Frame Bump Memory
// ---------------------------------------------------------------------------

/// A 64-bit virtual GPU device address.
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GpuAddr(pub u64);

impl GpuAddr {
    /// The null GPU address (`0`).
    pub const NULL: Self = Self(0);

    /// Wraps a raw 64-bit GPU virtual address.
    #[inline]
    pub const fn new(addr: u64) -> Self {
        Self(addr)
    }

    /// Returns the null GPU address (`0`).
    #[inline]
    pub const fn null() -> Self {
        Self(0)
    }

    /// Returns the raw 64-bit GPU address value.
    #[inline]
    pub const fn raw(self) -> u64 {
        self.0
    }

    /// Returns `true` when the address is null (`0`).
    #[inline]
    pub const fn is_null(self) -> bool {
        self.0 == 0
    }

    /// Adds a byte offset, returning `None` on 64-bit overflow.
    #[inline]
    pub const fn checked_add(self, offset: u64) -> Option<Self> {
        match self.0.checked_add(offset) {
            Some(v) => Some(Self(v)),
            None => None,
        }
    }

    /// Returns `true` if `align` is a power of two and this address is aligned to `align`.
    #[inline]
    pub const fn is_aligned(self, align: u64) -> bool {
        align.is_power_of_two() && (self.0 & (align - 1)) == 0
    }
}

/// Typed 64-bit GPU root pointer bound to a command-buffer frame lifetime `'frame`.
///
/// Carrying `PhantomData<&'frame T>` alongside [`GpuAddr`] proves at compile time that:
/// 1. `T` is [`Pod`] (no padding, arbitrary bit patterns valid on device).
/// 2. The pointer cannot outlive the frame bump arena that backed it.
///
/// `RootPtr` has the exact layout and size of a single `u64` (zero runtime overhead).
#[repr(transparent)]
pub struct RootPtr<'frame, T: Pod> {
    addr: GpuAddr,
    _marker: PhantomData<&'frame T>,
}

impl<'frame, T: Pod> RootPtr<'frame, T> {
    #[inline]
    const fn from_addr(addr: GpuAddr) -> Self {
        Self { addr, _marker: PhantomData }
    }

    /// Returns the underlying 64-bit [`GpuAddr`].
    #[inline]
    pub const fn addr(self) -> GpuAddr {
        self.addr
    }

    /// Returns the raw 64-bit virtual address.
    #[inline]
    pub const fn raw(self) -> u64 {
        self.addr.0
    }

    /// Returns `true` if the underlying GPU address is null.
    #[inline]
    pub const fn is_null(self) -> bool {
        self.addr.is_null()
    }
}

impl<'frame, T: Pod> Copy for RootPtr<'frame, T> {}

impl<'frame, T: Pod> Clone for RootPtr<'frame, T> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<'frame, T: Pod> PartialEq for RootPtr<'frame, T> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.addr == other.addr
    }
}

impl<'frame, T: Pod> Eq for RootPtr<'frame, T> {}

impl<'frame, T: Pod> Hash for RootPtr<'frame, T> {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.addr.hash(state);
    }
}

impl<'frame, T: Pod> fmt::Debug for RootPtr<'frame, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("RootPtr").field(&self.addr).finish()
    }
}

/// Errors returned by [`GpuFrameAlloc`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum FrameAllocError {
    /// Requested alignment was zero or not a power of two.
    InvalidAlignment { align: usize },
    /// Provided byte slice length did not equal `size_of::<T>()`.
    SizeMismatch { expected: usize, actual: usize },
    /// Backing frame slice did not have enough remaining bytes.
    OutOfMemory { requested: usize, available: usize },
    /// Computing the aligned GPU virtual address overflowed `u64`.
    AddressOverflow,
}

impl fmt::Display for FrameAllocError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidAlignment { align } => {
                write!(f, "invalid GPU frame alignment {align} (must be a power of two)")
            }
            Self::SizeMismatch { expected, actual } => {
                write!(f, "GPU root byte length mismatch: expected {expected} bytes, got {actual}")
            }
            Self::OutOfMemory { requested, available } => {
                write!(
                    f,
                    "GPU frame allocator out of memory: requested {requested} bytes, only {available} available"
                )
            }
            Self::AddressOverflow => write!(f, "GPU virtual address overflowed 64-bit space"),
        }
    }
}

impl Error for FrameAllocError {}

/// Deterministic per-frame bump allocator over caller-owned memory paired with its GPU base
/// virtual address.
///
/// Every allocation returns a [`RootPtr`] tied to `'frame`. Memory is reclaimed as a
/// whole when the allocator (and every [`RootPtr`] referencing `'frame`) goes out of scope at
/// frame end — zero heap allocations, zero per-object frees.
#[derive(Debug)]
pub struct GpuFrameAlloc<'frame> {
    storage: &'frame mut [u8],
    base_gpu_addr: GpuAddr,
    cursor: usize,
}

impl<'frame> GpuFrameAlloc<'frame> {
    /// Default 16-byte alignment matching 128-bit GPU vector loads (`float4` / `uint4`).
    pub const DEFAULT_ALIGN: usize = 16;

    /// Creates a new frame bump allocator over `storage` mapped at `base_gpu_addr` on the GPU.
    #[inline]
    pub fn new(storage: &'frame mut [u8], base_gpu_addr: GpuAddr) -> Self {
        Self { storage, base_gpu_addr, cursor: 0 }
    }

    /// Base virtual GPU address of byte `0` of the backing slice.
    #[inline]
    pub const fn base_gpu_addr(&self) -> GpuAddr {
        self.base_gpu_addr
    }

    /// Number of bytes bumped so far (including alignment padding).
    #[inline]
    pub const fn used(&self) -> usize {
        self.cursor
    }

    /// Total byte capacity of the backing slice.
    #[inline]
    pub const fn capacity(&self) -> usize {
        self.storage.len()
    }

    /// Remaining unallocated bytes in the backing slice.
    #[inline]
    pub const fn remaining(&self) -> usize {
        self.storage.len() - self.cursor
    }

    /// Slice of all bytes written so far in this frame.
    #[inline]
    pub fn written_bytes(&self) -> &[u8] {
        &self.storage[..self.cursor]
    }

    /// Bump-allocates a [`Pod`] root struct from its raw bytes at the requested power-of-two
    /// `align` (elevated to at least `align_of::<T>()`), returning a frame-bound [`RootPtr`].
    ///
    /// Alignment is computed against the actual GPU virtual address (`base_gpu_addr + cursor`)
    /// so the resulting [`GpuAddr`] is guaranteed aligned even if `base_gpu_addr` is not a
    /// multiple of `align`. Padding bytes are deterministically zeroed.
    pub fn alloc_aligned<T: Pod>(&mut self, align: usize, value_bytes: &[u8]) -> Result<RootPtr<'frame, T>, FrameAllocError> {
        if !align.is_power_of_two() {
            return Err(FrameAllocError::InvalidAlignment { align });
        }
        let size = size_of::<T>();
        if value_bytes.len() != size {
            return Err(FrameAllocError::SizeMismatch { expected: size, actual: value_bytes.len() });
        }

        let effective_align = align.max(align_of::<T>());
        let cur_gpu = self
            .base_gpu_addr
            .checked_add(self.cursor as u64)
            .ok_or(FrameAllocError::AddressOverflow)?;
        let mask = (effective_align as u64) - 1;
        let aligned_gpu = cur_gpu
            .0
            .checked_add(mask)
            .ok_or(FrameAllocError::AddressOverflow)?
            & !mask;
        let pad = usize::try_from(aligned_gpu - cur_gpu.0).map_err(|_| FrameAllocError::AddressOverflow)?;

        let available = self.remaining();
        let total = pad.checked_add(size).ok_or(FrameAllocError::OutOfMemory {
            requested: usize::MAX,
            available,
        })?;
        let end = self.cursor.checked_add(total).ok_or(FrameAllocError::OutOfMemory {
            requested: total,
            available,
        })?;
        if end > self.storage.len() {
            return Err(FrameAllocError::OutOfMemory { requested: total, available });
        }

        let start = self.cursor + pad;
        if pad > 0 {
            self.storage[self.cursor..start].fill(0);
        }
        self.storage[start..end].copy_from_slice(value_bytes);
        self.cursor = end;

        Ok(RootPtr::from_addr(GpuAddr(aligned_gpu)))
    }

    /// Bump-allocates a [`Pod`] root struct at [`Self::DEFAULT_ALIGN`] (16-byte alignment for
    /// 128-bit vector loads).
    #[inline]
    pub fn alloc<T: Pod>(&mut self, value: &T) -> Result<RootPtr<'frame, T>, FrameAllocError> {
        self.alloc_aligned(Self::DEFAULT_ALIGN, value.as_bytes())
    }

    /// Bump-allocates a [`Pod`] root struct with an explicit power-of-two `align`.
    #[inline]
    pub fn alloc_with_align<T: Pod>(&mut self, align: usize, value: &T) -> Result<RootPtr<'frame, T>, FrameAllocError> {
        self.alloc_aligned(align, value.as_bytes())
    }
}

// ---------------------------------------------------------------------------
// 2. Pure-Memory 32-bit Bindless Texture Descriptor Heap
// ---------------------------------------------------------------------------

/// Compact 32-bit bindless texture descriptor heap index.
///
/// Materials store a single base `TexId` (4 bytes — 6× smaller than three 64-bit texture
/// handles) and address adjacent slots via [`TexId::offset`] (`tex_base.offset(0)` albedo,
/// `tex_base.offset(1)` normal, `tex_base.offset(2)` roughness/metallic).
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TexId(pub u32);

impl TexId {
    /// Sentinel invalid descriptor index.
    pub const INVALID: Self = Self(u32::MAX);

    /// Creates a descriptor index from a raw 32-bit slot number.
    #[inline]
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    /// Returns the raw 32-bit slot index.
    #[inline]
    pub const fn index(self) -> u32 {
        self.0
    }

    /// Advances this index by `delta` slots (e.g. `tex_base.offset(1)`), returning `None` on
    /// 32-bit overflow.
    #[inline]
    pub const fn checked_offset(self, delta: u32) -> Option<Self> {
        match self.0.checked_add(delta) {
            Some(v) => Some(Self(v)),
            None => None,
        }
    }

    /// Advances this index by `delta` slots (e.g. `tex_base.offset(0/1/2)`).
    ///
    /// Panics if `self.0 + delta` overflows `u32`.
    #[inline]
    pub const fn offset(self, delta: u32) -> Self {
        match self.0.checked_add(delta) {
            Some(v) => Self(v),
            None => panic!("TexId::offset overflowed u32"),
        }
    }
}

/// Uniform 256-bit (32-byte, 32-byte aligned) hardware texture descriptor blob.
#[repr(C, align(32))]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct TexDesc256(pub [u8; 32]);

const _: () = assert!(size_of::<TexDesc256>() == 32 && align_of::<TexDesc256>() == 32);

impl TexDesc256 {
    /// Byte stride of one descriptor in the GPU heap.
    pub const SIZE: usize = 32;

    /// All-zero descriptor blob.
    pub const ZERO: Self = Self([0u8; 32]);

    /// Wraps a raw 32-byte hardware descriptor.
    #[inline]
    pub const fn new(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// Borrows the raw 32-byte descriptor representation.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

/// Error returned when a [`TexId`] exceeds a [`DescriptorHeap`]'s capacity.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct HeapOutOfBounds {
    pub id: TexId,
    pub capacity: usize,
}

impl fmt::Display for HeapOutOfBounds {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "descriptor heap index {} out of bounds for capacity {}",
            self.id.0, self.capacity
        )
    }
}

impl Error for HeapOutOfBounds {}

/// Pure-memory bindless texture descriptor heap over caller-owned 256-bit slots.
///
/// Every slot `id` resides at `gpu_base + id.0 * 32` with uniform stride and zero driver
/// indirection tables.
#[derive(Debug)]
pub struct DescriptorHeap<'a> {
    slots: &'a mut [TexDesc256],
    gpu_base: GpuAddr,
}

impl<'a> DescriptorHeap<'a> {
    /// Wraps a caller-owned descriptor array mapped at `gpu_base` on the GPU.
    #[inline]
    pub fn new(slots: &'a mut [TexDesc256], gpu_base: GpuAddr) -> Self {
        Self { slots, gpu_base }
    }

    /// Number of 256-bit descriptor slots in this heap.
    #[inline]
    pub const fn capacity(&self) -> usize {
        self.slots.len()
    }

    /// Base virtual GPU address of slot `0`.
    #[inline]
    pub const fn gpu_base(&self) -> GpuAddr {
        self.gpu_base
    }

    /// Writes a 256-bit descriptor into slot `id`.
    #[inline]
    pub fn write(&mut self, id: TexId, desc: TexDesc256) -> Result<(), HeapOutOfBounds> {
        let idx = id.0 as usize;
        if idx >= self.slots.len() {
            return Err(HeapOutOfBounds { id, capacity: self.slots.len() });
        }
        self.slots[idx] = desc;
        Ok(())
    }

    /// Reads the descriptor stored at slot `id`, or `None` if out of bounds.
    #[inline]
    pub fn read(&self, id: TexId) -> Option<&TexDesc256> {
        self.slots.get(id.0 as usize)
    }

    /// Computes the GPU virtual address of slot `id` (`gpu_base + id * 32`), or `None` if out
    /// of bounds or on 64-bit address overflow.
    #[inline]
    pub fn gpu_addr_of(&self, id: TexId) -> Option<GpuAddr> {
        if (id.0 as usize) >= self.slots.len() {
            return None;
        }
        let byte_offset = (id.0 as u64).checked_mul(TexDesc256::SIZE as u64)?;
        self.gpu_base.checked_add(byte_offset)
    }

    /// Views all slots in the heap as a read-only slice.
    #[inline]
    pub fn as_slice(&self) -> &[TexDesc256] {
        self.slots
    }
}

// ---------------------------------------------------------------------------
// 3. Bitfield Barriers, Pointer Timeline Split Barriers & Hazard Inference
// ---------------------------------------------------------------------------

/// Pipeline execution stages for lightweight bitfield barriers (zero resource lists).
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct StageFlags(pub u16);

impl StageFlags {
    pub const NONE: Self = Self(0);
    pub const COPY: Self = Self(1 << 0);
    pub const COMPUTE: Self = Self(1 << 1);
    pub const VERTEX: Self = Self(1 << 2);
    pub const FRAGMENT: Self = Self(1 << 3);
    pub const COLOR_OUT: Self = Self(1 << 4);
    pub const DEPTH_OUT: Self = Self(1 << 5);
    pub const RAYTRACING: Self = Self(1 << 6);
    pub const ALL: Self = Self(
        Self::COPY.0
            | Self::COMPUTE.0
            | Self::VERTEX.0
            | Self::FRAGMENT.0
            | Self::COLOR_OUT.0
            | Self::DEPTH_OUT.0
            | Self::RAYTRACING.0,
    );

    #[inline]
    pub const fn bits(self) -> u16 {
        self.0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    #[inline]
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    #[inline]
    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }
}

impl BitOr for StageFlags {
    type Output = Self;
    #[inline]
    fn bitor(self, rhs: Self) -> Self {
        Self(self.0 | rhs.0)
    }
}

impl BitOrAssign for StageFlags {
    #[inline]
    fn bitor_assign(&mut self, rhs: Self) {
        self.0 |= rhs.0;
    }
}

impl BitAnd for StageFlags {
    type Output = Self;
    #[inline]
    fn bitand(self, rhs: Self) -> Self {
        Self(self.0 & rhs.0)
    }
}

impl BitAndAssign for StageFlags {
    #[inline]
    fn bitand_assign(&mut self, rhs: Self) {
        self.0 &= rhs.0;
    }
}

/// Non-coherent cache invalidation / flush hazards.
///
/// Modern GPUs maintain a coherent last-level cache (LLC) across shader stages, so the default
/// hazard mask is [`HazardFlags::NONE`] (`0`). Only non-coherent fixed-function caches
/// (descriptors, indirect command processor, ROP color/depth, or host readback) set bits here.
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct HazardFlags(pub u32);

impl HazardFlags {
    /// Zero cache flush required (coherent LLC handles regular buffer reads/writes).
    pub const NONE: Self = Self(0);
    /// Invalidate bindless descriptor cache after writing to the descriptor heap.
    pub const DESCRIPTOR: Self = Self(1 << 0);
    /// Flush/invalidate command-processor indirect argument fetch path.
    pub const INDIRECT_ARG: Self = Self(1 << 1);
    /// Flush color render-target (ROP) cache before sampling or host read.
    pub const COLOR_CACHE: Self = Self(1 << 2);
    /// Flush depth/stencil (ROP) cache before sampling or host read.
    pub const DEPTH_CACHE: Self = Self(1 << 3);
    /// Make GPU writes visible to host CPU reads.
    pub const HOST_READ: Self = Self(1 << 4);

    #[inline]
    pub const fn bits(self) -> u32 {
        self.0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    #[inline]
    pub const fn intersects(self, other: Self) -> bool {
        (self.0 & other.0) != 0
    }

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    #[inline]
    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }
}

impl BitOr for HazardFlags {
    type Output = Self;
    #[inline]
    fn bitor(self, rhs: Self) -> Self {
        Self(self.0 | rhs.0)
    }
}

impl BitOrAssign for HazardFlags {
    #[inline]
    fn bitor_assign(&mut self, rhs: Self) {
        self.0 |= rhs.0;
    }
}

impl BitAnd for HazardFlags {
    type Output = Self;
    #[inline]
    fn bitand(self, rhs: Self) -> Self {
        Self(self.0 & rhs.0)
    }
}

impl BitAndAssign for HazardFlags {
    #[inline]
    fn bitand_assign(&mut self, rhs: Self) {
        self.0 &= rhs.0;
    }
}

/// Bitfield execution + cache-hazard barrier command (zero per-resource barrier lists).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct BarrierCmd {
    /// Producer stages that must complete before `after` stages begin.
    pub before: StageFlags,
    /// Consumer stages stalled until `before` stages complete.
    pub after: StageFlags,
    /// Non-coherent cache hazards to flush/invalidate (`HazardFlags::NONE` on coherent LLC paths).
    pub hazards: HazardFlags,
}

impl BarrierCmd {
    /// No-op barrier (`NONE -> NONE`, no hazards).
    pub const NOOP: Self = Self {
        before: StageFlags::NONE,
        after: StageFlags::NONE,
        hazards: HazardFlags::NONE,
    };

    /// Constructs a bitfield barrier.
    #[inline]
    pub const fn new(before: StageFlags, after: StageFlags, hazards: HazardFlags) -> Self {
        Self { before, after, hazards }
    }

    /// Returns `true` when either `before` or `after` is empty.
    #[inline]
    pub const fn is_noop(self) -> bool {
        self.before.is_empty() || self.after.is_empty()
    }

    /// Returns `true` if any non-coherent cache hazard bit is set.
    #[inline]
    pub const fn has_cache_flush(self) -> bool {
        !self.hazards.is_empty()
    }
}

/// Pointer-based GPU timeline split-barrier token.
///
/// Producers write `token` to a 64-bit monotonic counter at `counter_addr` once `stage` finishes
/// ([`TimelineSignal::signal_after`]); consumers stall `stage` until `*counter_addr >= token`
/// ([`TimelineSignal::wait_before`]).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct TimelineSignal {
    pub stage: StageFlags,
    pub counter_addr: GpuAddr,
    pub token: u64,
}

impl TimelineSignal {
    /// Creates a timeline signal emitted after `stage` completes.
    #[inline]
    pub const fn signal_after(stage: StageFlags, counter_addr: GpuAddr, token: u64) -> Self {
        Self { stage, counter_addr, token }
    }

    /// Creates a timeline wait executed before `stage` starts.
    #[inline]
    pub const fn wait_before(stage: StageFlags, counter_addr: GpuAddr, token: u64) -> Self {
        Self { stage, counter_addr, token }
    }
}

/// Memory hazard domain written by a GPU stage, tracked by [`HazardTracker`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum StageWriteKind {
    /// Coherent buffer/storage write (LLC-coherent: requires [`HazardFlags::NONE`]).
    ComputeBuffer,
    /// Indirect dispatch/draw argument buffer write (requires [`HazardFlags::INDIRECT_ARG`]).
    IndirectArgs,
    /// Bindless texture descriptor heap write (requires [`HazardFlags::DESCRIPTOR`]).
    DescriptorHeap,
    /// Color render-target attachment write (requires [`HazardFlags::COLOR_CACHE`]).
    ColorTarget,
    /// Depth/stencil attachment write (requires [`HazardFlags::DEPTH_CACHE`]).
    DepthTarget,
}

impl StageWriteKind {
    const COUNT: usize = 5;

    #[inline]
    const fn slot(self) -> usize {
        match self {
            Self::ComputeBuffer => 0,
            Self::IndirectArgs => 1,
            Self::DescriptorHeap => 2,
            Self::ColorTarget => 3,
            Self::DepthTarget => 4,
        }
    }

    #[inline]
    const fn read_hazard(self) -> HazardFlags {
        match self {
            Self::ComputeBuffer => HazardFlags::NONE,
            Self::IndirectArgs => HazardFlags::INDIRECT_ARG,
            Self::DescriptorHeap => HazardFlags::DESCRIPTOR,
            Self::ColorTarget => HazardFlags::COLOR_CACHE,
            Self::DepthTarget => HazardFlags::DEPTH_CACHE,
        }
    }
}

/// Memory hazard domain read by a consuming GPU stage or host CPU.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum StageReadKind {
    /// Coherent buffer/storage read (LLC-coherent: zero cache flush).
    ComputeBuffer,
    /// Indirect draw/dispatch argument fetch by the command processor.
    IndirectArgs,
    /// Bindless descriptor heap lookup.
    DescriptorHeap,
    /// Sampling a previously written color target (enables `COLOR_OUT -> FRAGMENT` tile overlap).
    ColorTarget,
    /// Sampling a previously written depth/stencil target.
    DepthTarget,
    /// Host CPU readback of GPU-written memory.
    HostRead,
}

/// Sans-IO compile-time/encode-time barrier synthesizer tracking pending stage writes per
/// hazard domain and emitting the **minimal** [`BarrierCmd`].
///
/// - Coherent compute → compute emits `HazardFlags::NONE` (zero cache flush).
/// - Compute → indirect draw emits `HazardFlags::INDIRECT_ARG`.
/// - Compute → descriptor read emits `HazardFlags::DESCRIPTOR`.
/// - Color output → fragment sampling emits `COLOR_OUT -> FRAGMENT` with `HazardFlags::COLOR_CACHE`,
///   leaving `VERTEX` unblocked for mobile tile overlap.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct HazardTracker {
    pending_writers: [StageFlags; StageWriteKind::COUNT],
}

impl HazardTracker {
    /// Creates an empty tracker with no pending writes.
    #[inline]
    pub const fn new() -> Self {
        Self { pending_writers: [StageFlags::NONE; StageWriteKind::COUNT] }
    }

    /// Clears all tracked pending writes.
    #[inline]
    pub fn clear(&mut self) {
        self.pending_writers = [StageFlags::NONE; StageWriteKind::COUNT];
    }

    /// Returns the pending writer stages for `kind`.
    #[inline]
    pub const fn pending_for(&self, kind: StageWriteKind) -> StageFlags {
        self.pending_writers[kind.slot()]
    }

    /// Returns `true` if any hazard domain has unsynchronized pending writes.
    #[inline]
    pub const fn has_pending(&self) -> bool {
        let mut i = 0;
        while i < StageWriteKind::COUNT {
            if !self.pending_writers[i].is_empty() {
                return true;
            }
            i += 1;
        }
        false
    }

    /// Records that `stage` wrote to the memory domain `kind`.
    #[inline]
    pub fn record_write(&mut self, stage: StageFlags, kind: StageWriteKind) {
        if !stage.is_empty() {
            self.pending_writers[kind.slot()] |= stage;
        }
    }

    /// Synthesizes the minimal [`BarrierCmd`] required before `reader_stage` performs a
    /// `read_kind` read, clearing the satisfied pending writes.
    ///
    /// Returns `None` if no pending writes conflict with `read_kind` or `reader_stage` is empty.
    pub fn synthesize_barrier(&mut self, reader_stage: StageFlags, read_kind: StageReadKind) -> Option<BarrierCmd> {
        self.synthesize_barrier_for_reads(reader_stage, &[read_kind])
    }

    /// Synthesizes one fused minimal [`BarrierCmd`] covering all `reads` performed by
    /// `reader_stage`, clearing every satisfied pending write domain.
    pub fn synthesize_barrier_for_reads(
        &mut self,
        reader_stage: StageFlags,
        reads: &[StageReadKind],
    ) -> Option<BarrierCmd> {
        if reader_stage.is_empty() || reads.is_empty() {
            return None;
        }

        let mut before = StageFlags::NONE;
        let mut hazards = HazardFlags::NONE;

        for &read in reads {
            match read {
                StageReadKind::ComputeBuffer => {
                    self.drain_domain(StageWriteKind::ComputeBuffer, &mut before, &mut hazards);
                }
                StageReadKind::IndirectArgs => {
                    self.drain_domain(StageWriteKind::IndirectArgs, &mut before, &mut hazards);
                }
                StageReadKind::DescriptorHeap => {
                    self.drain_domain(StageWriteKind::DescriptorHeap, &mut before, &mut hazards);
                }
                StageReadKind::ColorTarget => {
                    self.drain_domain(StageWriteKind::ColorTarget, &mut before, &mut hazards);
                }
                StageReadKind::DepthTarget => {
                    self.drain_domain(StageWriteKind::DepthTarget, &mut before, &mut hazards);
                }
                StageReadKind::HostRead => {
                    let mut any_host = false;
                    let all_kinds = [
                        StageWriteKind::ComputeBuffer,
                        StageWriteKind::IndirectArgs,
                        StageWriteKind::DescriptorHeap,
                        StageWriteKind::ColorTarget,
                        StageWriteKind::DepthTarget,
                    ];
                    for kind in all_kinds {
                        let writers = self.pending_writers[kind.slot()];
                        if !writers.is_empty() {
                            before |= writers;
                            if matches!(kind, StageWriteKind::ColorTarget | StageWriteKind::DepthTarget) {
                                hazards |= kind.read_hazard();
                            }
                            self.pending_writers[kind.slot()] = StageFlags::NONE;
                            any_host = true;
                        }
                    }
                    if any_host {
                        hazards |= HazardFlags::HOST_READ;
                    }
                }
            }
        }

        if before.is_empty() {
            return None;
        }

        Some(BarrierCmd { before, after: reader_stage, hazards })
    }

    /// Updates pending write tracking when a manual [`BarrierCmd`] is recorded directly.
    pub fn acknowledge_barrier(&mut self, barrier: BarrierCmd) {
        if barrier.is_noop() {
            return;
        }
        let all_kinds = [
            StageWriteKind::ComputeBuffer,
            StageWriteKind::IndirectArgs,
            StageWriteKind::DescriptorHeap,
            StageWriteKind::ColorTarget,
            StageWriteKind::DepthTarget,
        ];
        for kind in all_kinds {
            if barrier.hazards.contains(kind.read_hazard()) {
                let slot = kind.slot();
                self.pending_writers[slot] = self.pending_writers[slot].difference(barrier.before);
            }
        }
    }

    #[inline]
    fn drain_domain(&mut self, kind: StageWriteKind, before: &mut StageFlags, hazards: &mut HazardFlags) {
        let slot = kind.slot();
        let writers = self.pending_writers[slot];
        if !writers.is_empty() {
            *before |= writers;
            *hazards |= kind.read_hazard();
            self.pending_writers[slot] = StageFlags::NONE;
        }
    }
}

// ---------------------------------------------------------------------------
// 4. Thin PSOs (No Monolithic Permutation Explosion)
// ---------------------------------------------------------------------------

/// Maximum simultaneous color attachments supported by [`ThinRasterDesc`].
pub const MAX_COLOR_ATTACHMENTS: usize = 8;

/// Color render-target pixel format baked into a thin raster PSO.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum PixelFormat {
    Rgba8Unorm,
    Rgba8Srgb,
    Bgra8Unorm,
    Bgra8Srgb,
    Rgba16Float,
    Rgba32Float,
    R11g11b10Float,
    R8Unorm,
    Rg16Float,
    R32Uint,
    R32Float,
}

impl PixelFormat {
    #[inline]
    const fn tag(self) -> u8 {
        match self {
            Self::Rgba8Unorm => 1,
            Self::Rgba8Srgb => 2,
            Self::Bgra8Unorm => 3,
            Self::Bgra8Srgb => 4,
            Self::Rgba16Float => 5,
            Self::Rgba32Float => 6,
            Self::R11g11b10Float => 7,
            Self::R8Unorm => 8,
            Self::Rg16Float => 9,
            Self::R32Uint => 10,
            Self::R32Float => 11,
        }
    }
}

/// Depth/stencil render-target format baked into a thin raster PSO.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum DepthFormat {
    Depth16Unorm,
    Depth32Float,
    Depth24PlusStencil8,
    Depth32FloatStencil8,
}

impl DepthFormat {
    #[inline]
    const fn tag(self) -> u8 {
        match self {
            Self::Depth16Unorm => 1,
            Self::Depth32Float => 2,
            Self::Depth24PlusStencil8 => 3,
            Self::Depth32FloatStencil8 => 4,
        }
    }
}

/// Minimal hardware state baked into a raster PSO — everything else (culling, winding, viewport,
/// scissor, stencil ref, depth-stencil, blend) is set dynamically on the command buffer so
/// mirroring a mesh or toggling blend never compiles a new PSO.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct ThinRasterDesc {
    pub color_formats: [Option<PixelFormat>; MAX_COLOR_ATTACHMENTS],
    pub color_count: u8,
    pub depth_format: Option<DepthFormat>,
    pub msaa_samples: u8,
    pub alpha_to_coverage: bool,
}

impl ThinRasterDesc {
    /// Depth-only / attachmentless default (`msaa_samples = 1`).
    pub const EMPTY: Self = Self {
        color_formats: [None; MAX_COLOR_ATTACHMENTS],
        color_count: 0,
        depth_format: None,
        msaa_samples: 1,
        alpha_to_coverage: false,
    };

    /// Convenience constructor for a single color target plus optional depth target.
    #[inline]
    pub const fn single_color(color: PixelFormat, depth_format: Option<DepthFormat>) -> Self {
        let mut color_formats = [None; MAX_COLOR_ATTACHMENTS];
        color_formats[0] = Some(color);
        Self {
            color_formats,
            color_count: 1,
            depth_format,
            msaa_samples: 1,
            alpha_to_coverage: false,
        }
    }

    /// Convenience constructor for a depth-only pass (e.g. shadow map / Z-prepass).
    #[inline]
    pub const fn depth_only(depth_format: DepthFormat) -> Self {
        Self {
            color_formats: [None; MAX_COLOR_ATTACHMENTS],
            color_count: 0,
            depth_format: Some(depth_format),
            msaa_samples: 1,
            alpha_to_coverage: false,
        }
    }

    /// Returns a copy with `msaa_samples` set.
    #[inline]
    pub const fn with_msaa(mut self, samples: u8) -> Self {
        self.msaa_samples = samples;
        self
    }

    /// Returns a copy with `alpha_to_coverage` set.
    #[inline]
    pub const fn with_alpha_to_coverage(mut self, enabled: bool) -> Self {
        self.alpha_to_coverage = enabled;
        self
    }
}

impl Default for ThinRasterDesc {
    #[inline]
    fn default() -> Self {
        Self::EMPTY
    }
}

/// Depth/stencil comparison operator.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum CompareOp {
    Never,
    Less,
    Equal,
    LessEqual,
    Greater,
    NotEqual,
    GreaterEqual,
    Always,
}

/// Separate depth/stencil state (decoupled from [`PipelineKey`]).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct DepthStencilState {
    pub depth_test: bool,
    pub depth_write: bool,
    pub compare: CompareOp,
    pub stencil_enable: bool,
}

impl DepthStencilState {
    /// Depth test and write disabled.
    pub const DISABLED: Self = Self {
        depth_test: false,
        depth_write: false,
        compare: CompareOp::Always,
        stencil_enable: false,
    };

    /// Reverse-Z depth test and write (`GreaterEqual`, modern floating-point depth default).
    pub const REVERSE_Z: Self = Self {
        depth_test: true,
        depth_write: true,
        compare: CompareOp::GreaterEqual,
        stencil_enable: false,
    };

    /// Standard forward-Z depth test and write (`LessEqual`).
    pub const LESS_EQUAL: Self = Self {
        depth_test: true,
        depth_write: true,
        compare: CompareOp::LessEqual,
        stencil_enable: false,
    };
}

impl Default for DepthStencilState {
    #[inline]
    fn default() -> Self {
        Self::REVERSE_Z
    }
}

/// Color blend factor.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum BlendFactor {
    Zero,
    One,
    SrcAlpha,
    OneMinusSrcAlpha,
    DstAlpha,
    OneMinusDstAlpha,
    SrcColor,
    OneMinusSrcColor,
    DstColor,
    OneMinusDstColor,
}

/// Color blend arithmetic operation.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum BlendOp {
    Add,
    Subtract,
    ReverseSubtract,
    Min,
    Max,
}

/// Separate blend state (decoupled from [`PipelineKey`]).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct BlendState {
    pub enabled: bool,
    pub src_rgb: BlendFactor,
    pub dst_rgb: BlendFactor,
    pub op: BlendOp,
}

impl BlendState {
    /// Blending disabled (opaque overwrite).
    pub const OPAQUE: Self = Self {
        enabled: false,
        src_rgb: BlendFactor::One,
        dst_rgb: BlendFactor::Zero,
        op: BlendOp::Add,
    };

    /// Standard non-premultiplied alpha-over blending.
    pub const ALPHA_OVER: Self = Self {
        enabled: true,
        src_rgb: BlendFactor::SrcAlpha,
        dst_rgb: BlendFactor::OneMinusSrcAlpha,
        op: BlendOp::Add,
    };

    /// Premultiplied alpha blending.
    pub const PREMULTIPLIED_ALPHA: Self = Self {
        enabled: true,
        src_rgb: BlendFactor::One,
        dst_rgb: BlendFactor::OneMinusSrcAlpha,
        op: BlendOp::Add,
    };

    /// Additive blending (`src + dst`).
    pub const ADDITIVE: Self = Self {
        enabled: true,
        src_rgb: BlendFactor::One,
        dst_rgb: BlendFactor::One,
        op: BlendOp::Add,
    };
}

impl Default for BlendState {
    #[inline]
    fn default() -> Self {
        Self::OPAQUE
    }
}

/// Triangle face culling mode (dynamic command state, never baked into PSO).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum CullMode {
    None,
    Front,
    Back,
}

/// Dynamic raster viewport transform.
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct Viewport {
    pub x: f32,
    pub y: f32,
    pub width: f32,
    pub height: f32,
    pub min_depth: f32,
    pub max_depth: f32,
}

impl Viewport {
    /// Creates a full-depth (`0.0..=1.0`) viewport at `(0, 0)`.
    #[inline]
    pub const fn new(width: f32, height: f32) -> Self {
        Self { x: 0.0, y: 0.0, width, height, min_depth: 0.0, max_depth: 1.0 }
    }
}

impl Default for Viewport {
    #[inline]
    fn default() -> Self {
        Self::new(0.0, 0.0)
    }
}

/// Dynamic integer scissor clip rectangle.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ScissorRect {
    pub x: u32,
    pub y: u32,
    pub width: u32,
    pub height: u32,
}

impl ScissorRect {
    /// Creates a scissor rectangle at `(0, 0)` of size `width × height`.
    #[inline]
    pub const fn new(width: u32, height: u32) -> Self {
        Self { x: 0, y: 0, width, height }
    }
}

/// Per-draw dynamic state encoded directly in the command buffer — mirroring a mesh
/// (`front_face_ccw = !front_face_ccw`) or toggling culling NEVER creates a new PSO.
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct DynamicDrawState {
    pub cull_mode: CullMode,
    pub front_face_ccw: bool,
    pub viewport: Viewport,
    pub scissor: ScissorRect,
    pub stencil_ref: u32,
}

impl Default for DynamicDrawState {
    #[inline]
    fn default() -> Self {
        Self {
            cull_mode: CullMode::Back,
            front_face_ccw: true,
            viewport: Viewport::default(),
            scissor: ScissorRect::default(),
            stencil_ref: 0,
        }
    }
}

/// Complete draw configuration bundling a thin PSO descriptor with decoupled dynamic states.
///
/// Calling [`RasterState::pipeline_key`] hashes **only** `shader_hash` and `raster`, proving
/// that changing `depth_stencil`, `blend`, or `dynamic` never alters the compiled PSO key.
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct RasterState {
    pub shader_hash: u64,
    pub raster: ThinRasterDesc,
    pub depth_stencil: DepthStencilState,
    pub blend: BlendState,
    pub dynamic: DynamicDrawState,
}

impl RasterState {
    /// Computes the content-addressed [`PipelineKey`] from `shader_hash` and `raster` only.
    #[inline]
    pub const fn pipeline_key(&self) -> PipelineKey {
        PipelineKey::for_raster(self.shader_hash, &self.raster)
    }
}

/// Deterministic 64-bit content-addressed PSO key.
///
/// Computed in `const fn` over `shader_hash` and [`ThinRasterDesc`] ONLY (or `shader_hash`
/// alone for compute kernels), completely decoupled from culling, winding, depth-stencil,
/// blend, viewport, and scissor state.
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PipelineKey(pub u64);

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

#[inline]
const fn fnv_byte(hash: u64, byte: u8) -> u64 {
    (hash ^ (byte as u64)).wrapping_mul(FNV_PRIME)
}

#[inline]
const fn fnv_u64(mut hash: u64, value: u64) -> u64 {
    let bytes = value.to_le_bytes();
    let mut i = 0;
    while i < 8 {
        hash = fnv_byte(hash, bytes[i]);
        i += 1;
    }
    hash
}

#[inline]
const fn splitmix64_avalanche(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

impl PipelineKey {
    /// Domain separator tag for raster pipelines.
    const DOMAIN_RASTER: u8 = 0x01;
    /// Domain separator tag for compute / unified kernel pipelines.
    const DOMAIN_COMPUTE: u8 = 0x02;

    /// Computes a deterministic PSO key for a raster pipeline from `shader_hash` and
    /// [`ThinRasterDesc`] ONLY.
    pub const fn for_raster(shader_hash: u64, raster: &ThinRasterDesc) -> Self {
        let mut h = fnv_byte(FNV_OFFSET_BASIS, Self::DOMAIN_RASTER);
        h = fnv_u64(h, shader_hash);
        h = fnv_byte(h, raster.color_count);

        let active = if (raster.color_count as usize) < MAX_COLOR_ATTACHMENTS {
            raster.color_count as usize
        } else {
            MAX_COLOR_ATTACHMENTS
        };
        let mut i = 0;
        while i < active {
            match raster.color_formats[i] {
                Some(fmt) => {
                    h = fnv_byte(h, 1);
                    h = fnv_byte(h, fmt.tag());
                }
                None => {
                    h = fnv_byte(h, 0);
                    h = fnv_byte(h, 0);
                }
            }
            i += 1;
        }

        match raster.depth_format {
            Some(depth) => {
                h = fnv_byte(h, 1);
                h = fnv_byte(h, depth.tag());
            }
            None => {
                h = fnv_byte(h, 0);
                h = fnv_byte(h, 0);
            }
        }

        h = fnv_byte(h, raster.msaa_samples);
        h = fnv_byte(h, raster.alpha_to_coverage as u8);
        Self(splitmix64_avalanche(h))
    }

    /// Computes a deterministic PSO key for a compute or unified kernel pipeline from
    /// `shader_hash`.
    #[inline]
    pub const fn for_compute(shader_hash: u64) -> Self {
        let h = fnv_byte(FNV_OFFSET_BASIS, Self::DOMAIN_COMPUTE);
        let h = fnv_u64(h, shader_hash);
        Self(splitmix64_avalanche(h))
    }

    /// Returns the raw 64-bit key hash.
    #[inline]
    pub const fn raw(self) -> u64 {
        self.0
    }
}

// ---------------------------------------------------------------------------
// 5. Unified Kernel Command Buffer
// ---------------------------------------------------------------------------

/// A single hardware command in [`UnifiedCmdBuf`].
#[derive(Copy, Clone, Debug, PartialEq)]
pub enum UnifiedCmd {
    /// Compute kernel dispatch taking a single 64-bit `root` pointer.
    Dispatch {
        pipeline_id: PipelineKey,
        root: GpuAddr,
        groups: [u32; 3],
    },
    /// GPU-driven indirect draw taking a single 64-bit `root` pointer and `indirect_addr`.
    DrawIndirect {
        pipeline_id: PipelineKey,
        root: GpuAddr,
        indirect_addr: GpuAddr,
    },
    /// Unified meshlet rasterization kick (`meshlet_count` meshlets, bounded by `max_prims`).
    KickMeshlets {
        pipeline_id: PipelineKey,
        root: GpuAddr,
        meshlet_count: u32,
        max_prims: u32,
    },
    /// Bounded dynamic GPU wave spawn carrying the child's remaining spawn budget.
    SpawnWave {
        kernel_id: PipelineKey,
        root: GpuAddr,
        budget_remaining: u32,
    },
    /// Lightweight bitfield stage + hazard barrier.
    Barrier(BarrierCmd),
    /// Pointer-based timeline split-barrier signal emitted after `stage`.
    SignalAfter(TimelineSignal),
    /// Pointer-based timeline split-barrier wait executed before `stage`.
    WaitBefore(TimelineSignal),
    /// Dynamic raster draw state update (cull/winding/viewport/scissor/stencil_ref).
    SetDynamicState(DynamicDrawState),
    /// Dynamic depth/stencil state update (never recompiles a PSO).
    SetDepthStencil(DepthStencilState),
    /// Dynamic blend state update (never recompiles a PSO).
    SetBlendState(BlendState),
}

/// Errors returned while recording into [`UnifiedCmdBuf`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CmdError {
    /// Command buffer reached its compile-time capacity `MAX_CMDS`.
    BufferFull { capacity: usize },
    /// `spawn_wave` was called with `budget_remaining == 0` (refused to prevent GPU TDR hangs).
    WaveBudgetExhausted,
    /// `dispatch` received a zero workgroup count on one or more axes.
    ZeroDispatchGrid { groups: [u32; 3] },
    /// `kick_meshlets` received `meshlet_count == 0` or `max_prims == 0`.
    InvalidMeshletKick { meshlet_count: u32, max_prims: u32 },
    /// A null [`GpuAddr`] was provided where a valid GPU device pointer is required.
    NullGpuAddr,
}

impl fmt::Display for CmdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::BufferFull { capacity } => {
                write!(f, "unified command buffer full (capacity {capacity})")
            }
            Self::WaveBudgetExhausted => {
                write!(f, "spawn_wave refused: budget_remaining is 0 (bounded to prevent GPU TDR)")
            }
            Self::ZeroDispatchGrid { groups } => {
                write!(f, "dispatch refused: zero workgroup axis in grid {groups:?}")
            }
            Self::InvalidMeshletKick { meshlet_count, max_prims } => {
                write!(
                    f,
                    "kick_meshlets refused: meshlet_count ({meshlet_count}) and max_prims ({max_prims}) must be > 0"
                )
            }
            Self::NullGpuAddr => write!(f, "command refused: required GPU address is null"),
        }
    }
}

impl Error for CmdError {}

/// Fixed-capacity, zero-allocation unified kernel command buffer bound to frame lifetime `'frame`.
///
/// Every typed recording method (`dispatch`, `draw_indirect`, `kick_meshlets`, `spawn_wave`)
/// requires a [`RootPtr`], ensuring at compile time that no root pointer can outlive
/// the frame bump arena feeding this command buffer.
#[derive(Debug)]
pub struct UnifiedCmdBuf<'frame, const MAX_CMDS: usize> {
    cmds: [UnifiedCmd; MAX_CMDS],
    len: usize,
    hazards: HazardTracker,
    _frame: PhantomData<&'frame ()>,
}

impl<'frame, const MAX_CMDS: usize> UnifiedCmdBuf<'frame, MAX_CMDS> {
    /// Creates an empty command buffer with capacity `MAX_CMDS`.
    #[inline]
    pub const fn new() -> Self {
        Self {
            cmds: [UnifiedCmd::Barrier(BarrierCmd::NOOP); MAX_CMDS],
            len: 0,
            hazards: HazardTracker::new(),
            _frame: PhantomData,
        }
    }

    /// Creates an empty command buffer explicitly tied to `alloc`'s `'frame` lifetime.
    #[inline]
    pub fn for_frame(_alloc: &GpuFrameAlloc<'frame>) -> Self {
        Self::new()
    }

    /// Number of commands currently recorded.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when no commands have been recorded.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Compile-time maximum command capacity (`MAX_CMDS`).
    #[inline]
    pub const fn capacity(&self) -> usize {
        MAX_CMDS
    }

    /// Remaining command slots before [`CmdError::BufferFull`].
    #[inline]
    pub const fn remaining(&self) -> usize {
        MAX_CMDS - self.len
    }

    /// Slice of all recorded commands in submission order.
    #[inline]
    pub fn commands(&self) -> &[UnifiedCmd] {
        &self.cmds[..self.len]
    }

    /// Read-only view of the embedded [`HazardTracker`].
    #[inline]
    pub const fn hazards(&self) -> &HazardTracker {
        &self.hazards
    }

    /// Mutable access to the embedded [`HazardTracker`] for recording stage writes.
    #[inline]
    pub fn hazards_mut(&mut self) -> &mut HazardTracker {
        &mut self.hazards
    }

    /// Resets the command buffer and clears tracked hazards.
    #[inline]
    pub fn clear(&mut self) {
        self.len = 0;
        self.hazards.clear();
    }

    #[inline]
    fn push(&mut self, cmd: UnifiedCmd) -> Result<(), CmdError> {
        if self.len >= MAX_CMDS {
            return Err(CmdError::BufferFull { capacity: MAX_CMDS });
        }
        self.cmds[self.len] = cmd;
        self.len += 1;
        Ok(())
    }

    /// Records a compute kernel dispatch with a single frame-bound [`RootPtr`].
    pub fn dispatch<T: Pod>(
        &mut self,
        pipeline_id: PipelineKey,
        root: RootPtr<'frame, T>,
        groups: [u32; 3],
    ) -> Result<(), CmdError> {
        if groups[0] == 0 || groups[1] == 0 || groups[2] == 0 {
            return Err(CmdError::ZeroDispatchGrid { groups });
        }
        if root.is_null() {
            return Err(CmdError::NullGpuAddr);
        }
        self.push(UnifiedCmd::Dispatch { pipeline_id, root: root.addr(), groups })
    }

    /// Records a GPU-driven indirect draw with a frame-bound [`RootPtr`] and non-null
    /// `indirect_addr`.
    pub fn draw_indirect<T: Pod>(
        &mut self,
        pipeline_id: PipelineKey,
        root: RootPtr<'frame, T>,
        indirect_addr: GpuAddr,
    ) -> Result<(), CmdError> {
        if root.is_null() || indirect_addr.is_null() {
            return Err(CmdError::NullGpuAddr);
        }
        self.push(UnifiedCmd::DrawIndirect {
            pipeline_id,
            root: root.addr(),
            indirect_addr,
        })
    }

    /// Records a unified meshlet rasterization kick.
    pub fn kick_meshlets<T: Pod>(
        &mut self,
        pipeline_id: PipelineKey,
        root: RootPtr<'frame, T>,
        meshlet_count: u32,
        max_prims: u32,
    ) -> Result<(), CmdError> {
        if meshlet_count == 0 || max_prims == 0 {
            return Err(CmdError::InvalidMeshletKick { meshlet_count, max_prims });
        }
        if root.is_null() {
            return Err(CmdError::NullGpuAddr);
        }
        self.push(UnifiedCmd::KickMeshlets {
            pipeline_id,
            root: root.addr(),
            meshlet_count,
            max_prims,
        })
    }

    /// Records a bounded dynamic wave spawn, returning the child wave's decremented
    /// `budget_remaining` (`budget_remaining - 1`).
    ///
    /// Refuses `budget_remaining == 0` with [`CmdError::WaveBudgetExhausted`] to guarantee
    /// bounded work-graph depth and prevent GPU TDR hangs.
    pub fn spawn_wave<T: Pod>(
        &mut self,
        kernel_id: PipelineKey,
        root: RootPtr<'frame, T>,
        budget_remaining: u32,
    ) -> Result<u32, CmdError> {
        if budget_remaining == 0 {
            return Err(CmdError::WaveBudgetExhausted);
        }
        if root.is_null() {
            return Err(CmdError::NullGpuAddr);
        }
        let next_budget = budget_remaining - 1;
        self.push(UnifiedCmd::SpawnWave {
            kernel_id,
            root: root.addr(),
            budget_remaining: next_budget,
        })?;
        Ok(next_budget)
    }

    /// Records an explicit bitfield barrier (ignoring no-ops) and updates hazard tracking.
    pub fn barrier(&mut self, barrier: BarrierCmd) -> Result<(), CmdError> {
        if barrier.is_noop() {
            return Ok(());
        }
        self.push(UnifiedCmd::Barrier(barrier))?;
        self.hazards.acknowledge_barrier(barrier);
        Ok(())
    }

    /// Synthesizes and records the minimal barrier for `reader_stage` reading `read_kind`.
    ///
    /// Transactional: if the command buffer is full, tracked hazards remain unmodified.
    pub fn auto_barrier(
        &mut self,
        reader_stage: StageFlags,
        read_kind: StageReadKind,
    ) -> Result<Option<BarrierCmd>, CmdError> {
        self.auto_barrier_for_reads(reader_stage, &[read_kind])
    }

    /// Synthesizes and records one fused minimal barrier for `reader_stage` performing `reads`.
    ///
    /// Transactional: if the command buffer is full, tracked hazards remain unmodified.
    pub fn auto_barrier_for_reads(
        &mut self,
        reader_stage: StageFlags,
        reads: &[StageReadKind],
    ) -> Result<Option<BarrierCmd>, CmdError> {
        let mut preview = self.hazards;
        let Some(barrier) = preview.synthesize_barrier_for_reads(reader_stage, reads) else {
            return Ok(None);
        };
        self.push(UnifiedCmd::Barrier(barrier))?;
        self.hazards = preview;
        Ok(Some(barrier))
    }

    /// Records a pointer-based timeline split-barrier signal emitted after `stage`.
    pub fn signal_after(&mut self, stage: StageFlags, counter_addr: GpuAddr, token: u64) -> Result<(), CmdError> {
        if counter_addr.is_null() {
            return Err(CmdError::NullGpuAddr);
        }
        self.push(UnifiedCmd::SignalAfter(TimelineSignal::signal_after(
            stage,
            counter_addr,
            token,
        )))
    }

    /// Records a pointer-based timeline split-barrier wait executed before `stage`.
    pub fn wait_before(&mut self, stage: StageFlags, counter_addr: GpuAddr, token: u64) -> Result<(), CmdError> {
        if counter_addr.is_null() {
            return Err(CmdError::NullGpuAddr);
        }
        self.push(UnifiedCmd::WaitBefore(TimelineSignal::wait_before(
            stage,
            counter_addr,
            token,
        )))
    }

    /// Records dynamic raster draw state (cull, winding, viewport, scissor, stencil ref).
    #[inline]
    pub fn set_dynamic_state(&mut self, state: DynamicDrawState) -> Result<(), CmdError> {
        self.push(UnifiedCmd::SetDynamicState(state))
    }

    /// Records dynamic depth/stencil state without changing the bound PSO.
    #[inline]
    pub fn set_depth_stencil(&mut self, state: DepthStencilState) -> Result<(), CmdError> {
        self.push(UnifiedCmd::SetDepthStencil(state))
    }

    /// Records dynamic blend state without changing the bound PSO.
    #[inline]
    pub fn set_blend_state(&mut self, state: BlendState) -> Result<(), CmdError> {
        self.push(UnifiedCmd::SetBlendState(state))
    }
}

impl<'frame, const MAX_CMDS: usize> Default for UnifiedCmdBuf<'frame, MAX_CMDS> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// 6. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::{
        BarrierCmd, BlendState, CmdError, CompareOp, CullMode, DepthFormat, DepthStencilState, DescriptorHeap,
        DynamicDrawState, FrameAllocError, GpuAddr, GpuFrameAlloc, HazardFlags, HazardTracker, HeapOutOfBounds,
        PipelineKey, PixelFormat, RasterState, RootPtr, ScissorRect, StageFlags, StageReadKind, StageWriteKind,
        TexDesc256, TexId, ThinRasterDesc, TimelineSignal, UnifiedCmd, UnifiedCmdBuf, Viewport,
    };
    use crate::entry::Pod;
    use crate::vec::{Vec4, vec4};
    use core::mem::{align_of, size_of};

    #[test]
    fn frame_alloc_alignment_gpu_addr_and_oom() {
        assert_eq!(size_of::<GpuAddr>(), 8);
        assert_eq!(size_of::<RootPtr<'_, Vec4>>(), 8);

        let base = GpuAddr::new(0x0001_0000_0000);
        let mut backing = [0xAAu8; 48];
        let mut alloc = GpuFrameAlloc::new(&mut backing, base);

        // First allocation: 4-byte u32 at offset 0 (already 16-byte aligned).
        let scalar: u32 = 0x1122_3344;
        let p0 = alloc.alloc(&scalar).expect("first 4-byte allocation succeeds");
        assert_eq!(p0.addr(), GpuAddr(0x0001_0000_0000));
        assert!(p0.addr().is_aligned(16));
        assert_eq!(alloc.used(), 4);

        // Second allocation: 16-byte Vec4 must bump cursor from 4 -> 16 (alignas(16) for 128-bit loads).
        let v = vec4(1.0, 2.0, 3.0, 4.0);
        let p1 = alloc.alloc(&v).expect("second 16-byte aligned allocation succeeds");
        assert_eq!(p1.addr(), GpuAddr(0x0001_0000_0010));
        assert!(p1.addr().is_aligned(16));
        assert_eq!(alloc.used(), 32);

        // Padding bytes [4..16] must be deterministically zeroed; payload bytes match Pod verbatim.
        assert_eq!(&alloc.written_bytes()[0..4], scalar.as_bytes());
        assert_eq!(&alloc.written_bytes()[4..16], &[0u8; 12]);
        assert_eq!(&alloc.written_bytes()[16..32], v.as_bytes());

        // Third allocation: 16 bytes fits exactly into remaining 16 bytes (32..48).
        let arr: [u32; 4] = [1, 2, 3, 4];
        let p2 = alloc
            .alloc_aligned::<[u32; 4]>(16, arr.as_bytes())
            .expect("exact-fit 16-byte allocation succeeds");
        assert_eq!(p2.addr(), GpuAddr(0x0001_0000_0020));
        assert_eq!(alloc.remaining(), 0);

        // Fourth allocation fails cleanly with OutOfMemory without advancing cursor.
        let oom = alloc.alloc(&scalar);
        assert_eq!(oom, Err(FrameAllocError::OutOfMemory { requested: 4, available: 0 }));
        assert_eq!(alloc.used(), 48);

        // Invalid alignment and size mismatch errors.
        let mut small = [0u8; 64];
        let mut alloc2 = GpuFrameAlloc::new(&mut small, GpuAddr::new(0x1000_0004));
        assert_eq!(
            alloc2.alloc_aligned::<u32>(0, scalar.as_bytes()),
            Err(FrameAllocError::InvalidAlignment { align: 0 })
        );
        assert_eq!(
            alloc2.alloc_aligned::<u32>(6, scalar.as_bytes()),
            Err(FrameAllocError::InvalidAlignment { align: 6 })
        );
        assert_eq!(
            alloc2.alloc_aligned::<Vec4>(16, scalar.as_bytes()),
            Err(FrameAllocError::SizeMismatch { expected: 16, actual: 4 })
        );

        // Unaligned base GPU address still yields a 16-byte aligned GPU virtual address.
        let p_aligned = alloc2.alloc(&v).expect("aligns against base_gpu_addr");
        assert_eq!(p_aligned.addr(), GpuAddr(0x1000_0010));
        assert!(p_aligned.addr().is_aligned(16));
        assert_eq!(alloc2.used(), 12 + 16);

        // 64-bit GPU address overflow returns AddressOverflow.
        let mut overflow_buf = [0u8; 32];
        let mut alloc3 = GpuFrameAlloc::new(&mut overflow_buf, GpuAddr::new(u64::MAX - 4));
        assert_eq!(alloc3.alloc(&v), Err(FrameAllocError::AddressOverflow));
    }

    #[test]
    fn descriptor_heap_uniform_256bit_stride_and_material_indexing() {
        assert_eq!(size_of::<TexId>(), 4);
        assert_eq!(size_of::<TexDesc256>(), 32);
        assert_eq!(align_of::<TexDesc256>(), 32);

        let gpu_base = GpuAddr::new(0x0002_0000_0000);
        let mut storage = [TexDesc256::ZERO; 16];
        let mut heap = DescriptorHeap::new(&mut storage, gpu_base);

        // Material stores a single compact 32-bit base index; PBR textures occupy +0, +1, +2.
        let tex_base = TexId::new(4);
        let albedo_id = tex_base.offset(0);
        let normal_id = tex_base.offset(1);
        let rough_metal_id = tex_base.offset(2);
        assert_eq!(albedo_id, TexId(4));
        assert_eq!(normal_id, TexId(5));
        assert_eq!(rough_metal_id, TexId(6));
        assert_eq!(TexId::INVALID.checked_offset(1), None);

        let albedo_desc = TexDesc256::new([0x11u8; 32]);
        let normal_desc = TexDesc256::new([0x22u8; 32]);
        let rough_desc = TexDesc256::new([0x33u8; 32]);

        heap.write(albedo_id, albedo_desc).expect("albedo write succeeds");
        heap.write(normal_id, normal_desc).expect("normal write succeeds");
        heap.write(rough_metal_id, rough_desc).expect("roughness write succeeds");

        assert_eq!(heap.read(albedo_id), Some(&albedo_desc));
        assert_eq!(heap.read(normal_id), Some(&normal_desc));
        assert_eq!(heap.read(rough_metal_id), Some(&rough_desc));

        // Uniform 256-bit (32-byte) stride: gpu_base + idx * 32.
        assert_eq!(heap.gpu_addr_of(TexId(0)), Some(gpu_base));
        assert_eq!(heap.gpu_addr_of(albedo_id), Some(GpuAddr(0x0002_0000_0000 + 4 * 32)));
        assert_eq!(heap.gpu_addr_of(normal_id), Some(GpuAddr(0x0002_0000_0000 + 5 * 32)));
        assert_eq!(heap.gpu_addr_of(rough_metal_id), Some(GpuAddr(0x0002_0000_0000 + 6 * 32)));

        // Out-of-bounds write, read, and address lookup fail deterministically.
        let oob = TexId::new(16);
        assert_eq!(heap.write(oob, albedo_desc), Err(HeapOutOfBounds { id: oob, capacity: 16 }));
        assert_eq!(heap.read(oob), None);
        assert_eq!(heap.gpu_addr_of(oob), None);
    }

    #[test]
    fn hazard_tracker_synthesizes_minimal_barriers() {
        let mut tracker = HazardTracker::new();
        assert!(!tracker.has_pending());

        // 1. Coherent compute -> compute: HazardFlags::NONE (zero cache flush on coherent LLC).
        tracker.record_write(StageFlags::COMPUTE, StageWriteKind::ComputeBuffer);
        let b_compute = tracker.synthesize_barrier(StageFlags::COMPUTE, StageReadKind::ComputeBuffer);
        assert_eq!(
            b_compute,
            Some(BarrierCmd {
                before: StageFlags::COMPUTE,
                after: StageFlags::COMPUTE,
                hazards: HazardFlags::NONE,
            })
        );
        // Second read without a new write emits no redundant barrier.
        assert_eq!(tracker.synthesize_barrier(StageFlags::COMPUTE, StageReadKind::ComputeBuffer), None);

        // 2. Compute -> indirect draw: requires HazardFlags::INDIRECT_ARG.
        tracker.record_write(StageFlags::COMPUTE, StageWriteKind::IndirectArgs);
        let b_indirect = tracker.synthesize_barrier(StageFlags::VERTEX, StageReadKind::IndirectArgs);
        assert_eq!(
            b_indirect,
            Some(BarrierCmd {
                before: StageFlags::COMPUTE,
                after: StageFlags::VERTEX,
                hazards: HazardFlags::INDIRECT_ARG,
            })
        );

        // 3. Compute -> descriptor read: requires HazardFlags::DESCRIPTOR.
        tracker.record_write(StageFlags::COMPUTE, StageWriteKind::DescriptorHeap);
        let b_desc = tracker.synthesize_barrier(StageFlags::FRAGMENT, StageReadKind::DescriptorHeap);
        assert_eq!(
            b_desc,
            Some(BarrierCmd {
                before: StageFlags::COMPUTE,
                after: StageFlags::FRAGMENT,
                hazards: HazardFlags::DESCRIPTOR,
            })
        );

        // 4. Mobile tile overlap: COLOR_OUT -> FRAGMENT (leaves VERTEX unblocked!).
        tracker.record_write(StageFlags::COLOR_OUT, StageWriteKind::ColorTarget);
        let b_color = tracker.synthesize_barrier(StageFlags::FRAGMENT, StageReadKind::ColorTarget);
        assert_eq!(
            b_color,
            Some(BarrierCmd {
                before: StageFlags::COLOR_OUT,
                after: StageFlags::FRAGMENT,
                hazards: HazardFlags::COLOR_CACHE,
            })
        );
        assert!(!b_color.expect("color barrier present").after.contains(StageFlags::VERTEX));

        // 5. Depth target -> fragment read: DEPTH_OUT -> FRAGMENT with DEPTH_CACHE.
        tracker.record_write(StageFlags::DEPTH_OUT, StageWriteKind::DepthTarget);
        let b_depth = tracker.synthesize_barrier(StageFlags::FRAGMENT, StageReadKind::DepthTarget);
        assert_eq!(
            b_depth,
            Some(BarrierCmd {
                before: StageFlags::DEPTH_OUT,
                after: StageFlags::FRAGMENT,
                hazards: HazardFlags::DEPTH_CACHE,
            })
        );

        // 6. Multi-read fuses distinct domains into one minimal barrier.
        tracker.record_write(StageFlags::COMPUTE, StageWriteKind::ComputeBuffer);
        tracker.record_write(StageFlags::COPY, StageWriteKind::DescriptorHeap);
        let b_fused = tracker.synthesize_barrier_for_reads(
            StageFlags::FRAGMENT,
            &[StageReadKind::ComputeBuffer, StageReadKind::DescriptorHeap],
        );
        assert_eq!(
            b_fused,
            Some(BarrierCmd {
                before: StageFlags::COMPUTE | StageFlags::COPY,
                after: StageFlags::FRAGMENT,
                hazards: HazardFlags::DESCRIPTOR,
            })
        );
        assert!(!tracker.has_pending());

        // 7. Host readback flushes all pending writers with HOST_READ (+ ROP cache if dirty).
        tracker.record_write(StageFlags::COLOR_OUT, StageWriteKind::ColorTarget);
        tracker.record_write(StageFlags::COMPUTE, StageWriteKind::ComputeBuffer);
        let b_host = tracker.synthesize_barrier(StageFlags::COPY, StageReadKind::HostRead);
        assert_eq!(
            b_host,
            Some(BarrierCmd {
                before: StageFlags::COMPUTE | StageFlags::COLOR_OUT,
                after: StageFlags::COPY,
                hazards: HazardFlags::COLOR_CACHE | HazardFlags::HOST_READ,
            })
        );
        assert!(!tracker.has_pending());
    }

    #[test]
    fn thin_pso_pipeline_key_ignores_dynamic_state_and_tracks_targets() {
        const SHADER_A: u64 = 0xDEAD_BEEF_CAFE_BABE;
        const SHADER_B: u64 = 0x0123_4567_89AB_CDEF;
        const RASTER_CONST: ThinRasterDesc =
            ThinRasterDesc::single_color(PixelFormat::Rgba16Float, Some(DepthFormat::Depth32Float));
        const CONST_RASTER_KEY: PipelineKey = PipelineKey::for_raster(SHADER_A, &RASTER_CONST);
        const CONST_COMPUTE_KEY: PipelineKey = PipelineKey::for_compute(SHADER_A);
        assert_ne!(CONST_RASTER_KEY, CONST_COMPUTE_KEY);

        let base_state = RasterState {
            shader_hash: SHADER_A,
            raster: RASTER_CONST,
            depth_stencil: DepthStencilState::REVERSE_Z,
            blend: BlendState::OPAQUE,
            dynamic: DynamicDrawState {
                cull_mode: CullMode::Back,
                front_face_ccw: true,
                viewport: Viewport::new(1920.0, 1080.0),
                scissor: ScissorRect::new(1920, 1080),
                stencil_ref: 0,
            },
        };
        let base_key = base_state.pipeline_key();
        assert_eq!(base_key, CONST_RASTER_KEY);

        // Flipping winding (mirrored mesh), culling, viewport, scissor, stencil ref, depth-stencil,
        // and blend state MUST produce the EXACT SAME PipelineKey (zero PSO permutation explosion!).
        let mut mutated = base_state;
        mutated.dynamic.front_face_ccw = false;
        mutated.dynamic.cull_mode = CullMode::Front;
        mutated.dynamic.viewport = Viewport::new(3840.0, 2160.0);
        mutated.dynamic.scissor = ScissorRect { x: 10, y: 20, width: 640, height: 480 };
        mutated.dynamic.stencil_ref = 0xFF;
        mutated.depth_stencil = DepthStencilState {
            depth_test: true,
            depth_write: false,
            compare: CompareOp::Less,
            stencil_enable: true,
        };
        mutated.blend = BlendState::ALPHA_OVER;
        assert_eq!(mutated.pipeline_key(), base_key);

        mutated.dynamic.cull_mode = CullMode::None;
        mutated.depth_stencil = DepthStencilState::DISABLED;
        mutated.blend = BlendState::ADDITIVE;
        assert_eq!(mutated.pipeline_key(), base_key);

        // Changing any PSO-baked render-target format, MSAA, alpha-to-coverage, or shader hash
        // MUST produce a distinct PipelineKey.
        let mut diff_color = base_state;
        diff_color.raster.color_formats[0] = Some(PixelFormat::Bgra8Srgb);
        assert_ne!(diff_color.pipeline_key(), base_key);

        let mut diff_mrt = base_state;
        diff_mrt.raster.color_formats[1] = Some(PixelFormat::Rgba8Unorm);
        diff_mrt.raster.color_count = 2;
        assert_ne!(diff_mrt.pipeline_key(), base_key);

        let mut diff_depth = base_state;
        diff_depth.raster.depth_format = Some(DepthFormat::Depth24PlusStencil8);
        assert_ne!(diff_depth.pipeline_key(), base_key);

        let mut no_depth = base_state;
        no_depth.raster.depth_format = None;
        assert_ne!(no_depth.pipeline_key(), base_key);

        let mut diff_msaa = base_state;
        diff_msaa.raster = diff_msaa.raster.with_msaa(4);
        assert_ne!(diff_msaa.pipeline_key(), base_key);

        let mut diff_a2c = base_state;
        diff_a2c.raster = diff_a2c.raster.with_alpha_to_coverage(true);
        assert_ne!(diff_a2c.pipeline_key(), base_key);

        let mut diff_shader = base_state;
        diff_shader.shader_hash = SHADER_B;
        assert_ne!(diff_shader.pipeline_key(), base_key);
    }

    #[test]
    fn unified_cmd_buf_bounded_spawn_wave_and_validation() {
        let mut frame_mem = [0u8; 128];
        let mut alloc = GpuFrameAlloc::new(&mut frame_mem, GpuAddr::new(0x0004_0000_0000));
        let mut cmd: UnifiedCmdBuf<'_, 8> = UnifiedCmdBuf::for_frame(&alloc);

        let kernel = PipelineKey::for_compute(0xABCD_1234);
        let root = alloc.alloc(&vec4(1.0, 0.0, 0.0, 1.0)).expect("root alloc succeeds");

        // Bounded spawn_wave succeeds while budget > 0 and decrements remaining budget each step.
        let b2 = cmd.spawn_wave(kernel, root, 3).expect("spawn at budget 3 succeeds");
        assert_eq!(b2, 2);
        let b1 = cmd.spawn_wave(kernel, root, b2).expect("spawn at budget 2 succeeds");
        assert_eq!(b1, 1);
        let b0 = cmd.spawn_wave(kernel, root, b1).expect("spawn at budget 1 succeeds");
        assert_eq!(b0, 0);

        // At budget 0, spawn_wave deterministically refuses with WaveBudgetExhausted (anti-TDR).
        assert_eq!(cmd.spawn_wave(kernel, root, b0), Err(CmdError::WaveBudgetExhausted));
        assert_eq!(cmd.len(), 3);
        assert_eq!(
            cmd.commands(),
            &[
                UnifiedCmd::SpawnWave { kernel_id: kernel, root: root.addr(), budget_remaining: 2 },
                UnifiedCmd::SpawnWave { kernel_id: kernel, root: root.addr(), budget_remaining: 1 },
                UnifiedCmd::SpawnWave { kernel_id: kernel, root: root.addr(), budget_remaining: 0 },
            ]
        );

        // Input validation guards.
        assert_eq!(
            cmd.dispatch(kernel, root, [0, 1, 1]),
            Err(CmdError::ZeroDispatchGrid { groups: [0, 1, 1] })
        );
        assert_eq!(
            cmd.kick_meshlets(kernel, root, 0, 128),
            Err(CmdError::InvalidMeshletKick { meshlet_count: 0, max_prims: 128 })
        );
        assert_eq!(cmd.draw_indirect(kernel, root, GpuAddr::NULL), Err(CmdError::NullGpuAddr));
        assert_eq!(
            cmd.signal_after(StageFlags::COMPUTE, GpuAddr::NULL, 1),
            Err(CmdError::NullGpuAddr)
        );

        // Capacity exhaustion returns BufferFull cleanly.
        let mut tiny: UnifiedCmdBuf<'_, 1> = UnifiedCmdBuf::for_frame(&alloc);
        tiny.dispatch(kernel, root, [4, 1, 1]).expect("first cmd fits");
        assert_eq!(
            tiny.dispatch(kernel, root, [4, 1, 1]),
            Err(CmdError::BufferFull { capacity: 1 })
        );
    }

    #[test]
    fn unified_cmd_buf_end_to_end_gpu_driven_frame() {
        let mut frame_mem = [0u8; 256];
        let mut alloc = GpuFrameAlloc::new(&mut frame_mem, GpuAddr::new(0x0008_0000_0000));
        let mut cmd: UnifiedCmdBuf<'_, 16> = UnifiedCmdBuf::for_frame(&alloc);

        let cull_pso = PipelineKey::for_compute(0x1111_2222);
        let mesh_pso = PipelineKey::for_raster(
            0x3333_4444,
            &ThinRasterDesc::single_color(PixelFormat::Rgba16Float, Some(DepthFormat::Depth32Float)),
        );
        let counter_addr = GpuAddr::new(0x0009_0000_0000);
        let indirect_addr = GpuAddr::new(0x0009_0000_0100);

        let cull_root = alloc.alloc(&vec4(1024.0, 0.0, 0.0, 0.0)).expect("cull root alloc");
        let draw_root = alloc.alloc(&vec4(0.0, 1.0, 0.0, 1.0)).expect("draw root alloc");

        // Pass 1: Compute culling writes indirect draw args and updates descriptor heap.
        cmd.dispatch(cull_pso, cull_root, [16, 1, 1]).expect("dispatch cull");
        cmd.hazards_mut().record_write(StageFlags::COMPUTE, StageWriteKind::IndirectArgs);
        cmd.hazards_mut().record_write(StageFlags::COMPUTE, StageWriteKind::DescriptorHeap);
        cmd.signal_after(StageFlags::COMPUTE, counter_addr, 42).expect("signal timeline");

        // Auto-synthesize minimal barriers for indirect vertex fetch + fragment descriptor reads.
        let b_ind = cmd
            .auto_barrier(StageFlags::VERTEX, StageReadKind::IndirectArgs)
            .expect("auto indirect barrier");
        assert_eq!(
            b_ind,
            Some(BarrierCmd::new(
                StageFlags::COMPUTE,
                StageFlags::VERTEX,
                HazardFlags::INDIRECT_ARG
            ))
        );
        let b_desc = cmd
            .auto_barrier(StageFlags::FRAGMENT, StageReadKind::DescriptorHeap)
            .expect("auto descriptor barrier");
        assert_eq!(
            b_desc,
            Some(BarrierCmd::new(
                StageFlags::COMPUTE,
                StageFlags::FRAGMENT,
                HazardFlags::DESCRIPTOR
            ))
        );

        // Pass 2: Wait on timeline, configure mirrored dynamic state, draw indirect + kick meshlets.
        cmd.wait_before(StageFlags::VERTEX, counter_addr, 42).expect("wait timeline");
        let mirrored_state = DynamicDrawState {
            cull_mode: CullMode::Back,
            front_face_ccw: false,
            viewport: Viewport::new(1280.0, 720.0),
            scissor: ScissorRect::new(1280, 720),
            stencil_ref: 1,
        };
        cmd.set_dynamic_state(mirrored_state).expect("set dynamic state");
        cmd.set_depth_stencil(DepthStencilState::REVERSE_Z).expect("set depth stencil");
        cmd.set_blend_state(BlendState::OPAQUE).expect("set blend state");
        cmd.draw_indirect(mesh_pso, draw_root, indirect_addr).expect("draw indirect");
        cmd.kick_meshlets(mesh_pso, draw_root, 256, 126).expect("kick meshlets");

        assert_eq!(cmd.len(), 10);
        assert_eq!(
            cmd.commands()[1],
            UnifiedCmd::SignalAfter(TimelineSignal::signal_after(
                StageFlags::COMPUTE,
                counter_addr,
                42
            ))
        );
        assert_eq!(
            cmd.commands()[4],
            UnifiedCmd::WaitBefore(TimelineSignal::wait_before(
                StageFlags::VERTEX,
                counter_addr,
                42
            ))
        );
        assert_eq!(
            cmd.commands()[9],
            UnifiedCmd::KickMeshlets {
                pipeline_id: mesh_pso,
                root: draw_root.addr(),
                meshlet_count: 256,
                max_prims: 126,
            }
        );
    }
}
