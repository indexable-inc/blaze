//! Clean-slate "No Graphics API" hardware ABI with Blaze compile-time safety:
//!
//! - **Zero-binding single root pointer & frame bump memory** ([`Pod`], [`GpuAddr`], [`RootPtr`],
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

use bstd::int::Int;
use bstd::safety::{Align, SliceSafeExt};
use core::hash::{Hash, Hasher};
use core::marker::PhantomData;
use core::mem::{align_of, size_of};
use core::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign};

// ---------------------------------------------------------------------------
// 0. Plain Old Data (Pod) Contract
// ---------------------------------------------------------------------------

/// Plain old data: any bit pattern of its size is a value and it has no padding, so the host may
/// write its bytes into a GPU buffer and the device read them back (`#[derive(gpu::Pod)]`, which
/// checks the fields and the padding).
///
/// # Safety
///
/// Every bit pattern of `size_of::<Self>()` bytes is a valid `Self`, and every byte of every value
/// must be initialized, including after moves and copies. This excludes padding, `MaybeUninit`,
/// references, pointers, enums, `bool`, `char`, and nonzero integers. All fields must be Pod.
pub unsafe trait Pod: Copy + 'static {
    /// Views `self` as its exact byte representation (zero copy, no uninitialized padding).
    #[inline]
    fn as_bytes(&self) -> &[u8] {
        let ptr = core::ptr::from_ref(self).cast::<u8>();
        let len = size_of::<Self>();
        // SAFETY: The reference supplies non-null storage even for a ZST.
        // Pod has no padding, so its full extent is readable for this borrow.
        unsafe { core::slice::from_raw_parts(ptr, len) }
    }

    /// Views `self` as a mutable byte slice.
    #[inline]
    fn as_bytes_mut(&mut self) -> &mut [u8] {
        let ptr = core::ptr::from_mut(self).cast::<u8>();
        let len = size_of::<Self>();
        // SAFETY: The exclusive reference supplies non-null storage even for a ZST.
        // Pod initializes all bytes and every replacement bit pattern is valid.
        unsafe { core::slice::from_raw_parts_mut(ptr, len) }
    }

    /// Zero-copy borrows `bytes` as `&Self` if its length equals `size_of::<Self>()` and its
    /// pointer meets `align_of::<Self>()`.
    #[inline]
    fn from_bytes(bytes: &[u8]) -> Option<&Self> {
        if bytes.len() != size_of::<Self>() {
            return None;
        }
        let ptr = bytes.as_ptr().cast::<Self>();
        if !Align::new(align_of::<Self>())?.is_aligned(ptr.addr()) {
            return None;
        }
        // SAFETY: `bytes.len() == size_of::<Self>()`, `ptr` is aligned to `align_of::<Self>()`,
        // all bytes are initialized, and `Self: Pod` allows any bit pattern.
        Some(unsafe { &*ptr })
    }

    /// Copies a `Self` from `bytes` (alignment-independent) if `bytes.len() == size_of::<Self>()`.
    #[inline]
    fn from_bytes_copy(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != size_of::<Self>() {
            return None;
        }
        let ptr = bytes.as_ptr().cast::<Self>();
        // SAFETY: `bytes.len() == size_of::<Self>()` and `Self: Pod` accepts every bit pattern.
        Some(unsafe { core::ptr::read_unaligned(ptr) })
    }
}

// SAFETY: These numeric primitives have no padding and accept every bit pattern.
unsafe impl Pod for u8 {}
unsafe impl Pod for i8 {}
unsafe impl Pod for u16 {}
unsafe impl Pod for i16 {}
unsafe impl Pod for u32 {}
unsafe impl Pod for i32 {}
unsafe impl Pod for u64 {}
unsafe impl Pod for i64 {}
unsafe impl Pod for u128 {}
unsafe impl Pod for i128 {}
unsafe impl Pod for usize {}
unsafe impl Pod for isize {}
unsafe impl Pod for f32 {}
unsafe impl Pod for f64 {}

// SAFETY: An array of `Pod` has no padding between its elements and every bit pattern is valid.
unsafe impl<T: Pod, const N: usize> Pod for [T; N] {}

// ---------------------------------------------------------------------------
// 1. Zero-Binding Single Root Pointer & Frame Bump Memory
// ---------------------------------------------------------------------------

/// A 64-bit virtual GPU device address.
#[repr(transparent)]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct GpuAddr(pub u64);

// SAFETY: Transparent over a Pod u64.
unsafe impl Pod for GpuAddr {}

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
#[derive(Debug)]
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

impl From<core::num::TryFromIntError> for FrameAllocError {
    fn from(_overflow: core::num::TryFromIntError) -> Self {
        Self::AddressOverflow
    }
}

impl FrameAllocError {
    /// Static diagnostic label without `core::fmt`.
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::InvalidAlignment { .. } => "invalid GPU frame alignment (must be a power of two)",
            Self::SizeMismatch { .. } => "GPU root byte length mismatch",
            Self::OutOfMemory { .. } => "GPU frame allocator out of memory",
            Self::AddressOverflow => "GPU virtual address overflowed 64-bit space",
        }
    }
}

// A live frame cannot retain a mutable slice while a command accesses its bytes. Keep
// the buffer itself borrowed and map only for individual host operations.
enum FrameStorage<'frame> {
    Slice(&'frame mut [u8]),
    Metal(&'frame mut crate::metal::MetalBuffer),
}

/// Deterministic per-frame bump allocator over caller-owned memory paired with its GPU base
/// virtual address.
///
/// Every allocation returns a [`RootPtr`] tied to `'frame`. Memory is reclaimed as a
/// whole when the allocator (and every [`RootPtr`] referencing `'frame`) goes out of scope at
/// frame end — zero heap allocations, zero per-object frees.
pub struct GpuFrameAlloc<'frame> {
    storage: FrameStorage<'frame>,
    base_gpu_addr: GpuAddr,
    cursor: usize,
}

impl<'frame> GpuFrameAlloc<'frame> {
    /// Default 16-byte alignment matching 128-bit GPU vector loads (`float4` / `uint4`).
    pub const DEFAULT_ALIGN: usize = 16;

    /// Creates a new frame bump allocator over `storage` mapped at `base_gpu_addr` on the GPU.
    #[inline]
    pub fn new(storage: &'frame mut [u8], base_gpu_addr: GpuAddr) -> Self {
        Self { storage: FrameStorage::Slice(storage), base_gpu_addr, cursor: 0 }
    }

    pub(crate) fn from_metal(
        buffer: &'frame mut crate::metal::MetalBuffer,
    ) -> Result<Self, crate::error::SiliconError> {
        // Validate the mapping before handing out an infallible frame view.
        // The exclusive borrow prevents new async leases until the frame ends.
        buffer.try_as_mut_slice::<u8>()?;
        Ok(Self { base_gpu_addr: buffer.gpu_addr(), storage: FrameStorage::Metal(buffer), cursor: 0 })
    }

    #[cfg(target_os = "macos")]
    pub(crate) fn metal_buffer(&self) -> Option<&crate::metal::MetalBuffer> {
        match &self.storage {
            FrameStorage::Slice(_) => None,
            FrameStorage::Metal(buffer) => Some(buffer),
        }
    }

    pub(crate) fn reclaim_for_gpu(&mut self) {
        if let FrameStorage::Metal(buffer) = &mut self.storage {
            buffer.reclaim_for_gpu();
        }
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
        match &self.storage {
            FrameStorage::Slice(bytes) => bytes.len(),
            FrameStorage::Metal(buffer) => buffer.len_bytes(),
        }
    }

    /// Remaining unallocated bytes in the backing slice.
    #[inline]
    pub const fn remaining(&self) -> usize {
        self.capacity() - self.cursor
    }

    /// Slice of all bytes written so far in this frame.
    #[inline]
    pub fn written_bytes(&self) -> &[u8] {
        let bytes: &[u8] = match &self.storage {
            FrameStorage::Slice(bytes) => bytes,
            FrameStorage::Metal(buffer) => buffer.as_slice(),
        };
        // Only successful writes advance the cursor. Metal frame ownership
        // excludes async submission and the mapping length cannot change.
        bytes.get(..self.cursor).unwrap_or_default()
    }

    /// Bump-allocates a [`Pod`] root struct from its raw bytes at the requested power-of-two
    /// `align` (elevated to at least `align_of::<T>()`), returning a frame-bound [`RootPtr`].
    ///
    /// Alignment is computed against the actual GPU virtual address (`base_gpu_addr + cursor`)
    /// so the resulting [`GpuAddr`] is guaranteed aligned even if `base_gpu_addr` is not a
    /// multiple of `align`. Padding bytes are deterministically zeroed. A zero-sized root
    /// reserves one zero byte so its binding lies inside the used frame even when allocated last.
    pub fn alloc_aligned<T: Pod>(
        &mut self,
        align: usize,
        value_bytes: &[u8],
    ) -> Result<RootPtr<'frame, T>, FrameAllocError> {
        let requested = Align::new(align).ok_or(FrameAllocError::InvalidAlignment { align })?;
        let size = size_of::<T>();
        if value_bytes.len() != size {
            return Err(FrameAllocError::SizeMismatch { expected: size, actual: value_bytes.len() });
        }
        let root_bytes: &[u8] = if size == 0 { &[0] } else { value_bytes };

        let effective_align = requested.get().max(align_of::<T>());
        let cursor_u64 = self.cursor.widen_to::<u64>();
        let align_u64 = effective_align.widen_to::<u64>();
        let cur_gpu = self
            .base_gpu_addr
            .checked_add(cursor_u64)
            .ok_or(FrameAllocError::AddressOverflow)?;
        let mask = align_u64 - 1;
        let aligned_gpu = cur_gpu
            .0
            .checked_add(mask)
            .ok_or(FrameAllocError::AddressOverflow)?
            & !mask;
        let pad = usize::try_from(aligned_gpu - cur_gpu.0)?;

        let available = self.remaining();
        let total = pad.checked_add(root_bytes.len()).ok_or(FrameAllocError::OutOfMemory {
            requested: usize::MAX,
            available,
        })?;
        let end = self.cursor.checked_add(total).ok_or(FrameAllocError::OutOfMemory {
            requested: total,
            available,
        })?;
        if end > self.capacity() {
            return Err(FrameAllocError::OutOfMemory { requested: total, available });
        }

        // Checking the aligned start alone misses roots spanning the end of GPU VA space.
        let last = (root_bytes.len() - 1).widen_to::<u64>();
        aligned_gpu.checked_add(last).ok_or(FrameAllocError::AddressOverflow)?;
        let bytes: &mut [u8] = match &mut self.storage {
            FrameStorage::Slice(bytes) => bytes,
            FrameStorage::Metal(buffer) => buffer.as_mut_slice(),
        };
        let (padding, root) = bytes
            .try_subslice_mut(self.cursor, end)
            .and_then(|region| region.try_split_mut(pad))
            .ok_or(FrameAllocError::OutOfMemory { requested: total, available })?;
        root.try_copy_from(root_bytes).map_err(|len| FrameAllocError::SizeMismatch {
            expected: len.expected,
            actual: len.actual,
        })?;
        padding.fill(0);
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
    pub fn alloc_with_align<T: Pod>(
        &mut self,
        align: usize,
        value: &T,
    ) -> Result<RootPtr<'frame, T>, FrameAllocError> {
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

// SAFETY: Transparent over a Pod u32, including the invalid descriptor sentinel.
unsafe impl Pod for TexId {}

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

    fn slot(self) -> Option<usize> {
        if self == Self::INVALID {
            return None;
        }
        match usize::try_from(self.0) {
            Ok(index) => Some(index),
            Err(_) => None,
        }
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
    /// Returns [`Self::INVALID`] on overflow instead of wrapping to an unrelated slot.
    #[inline]
    pub const fn offset(self, delta: u32) -> Self {
        Self(self.0.saturating_add(delta))
    }
}

/// Uniform 256-bit (32-byte, 32-byte aligned) hardware texture descriptor blob.
#[repr(C, align(32))]
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct TexDesc256(pub [u8; 32]);

// SAFETY: The 32 bytes of Pod data fill the entire aligned object as asserted below.
unsafe impl Pod for TexDesc256 {}

const _: [(); 32] = [(); size_of::<TexDesc256>()];
const _: [(); 32] = [(); align_of::<TexDesc256>()];

impl TexDesc256 {
    /// Byte stride of one descriptor in the GPU heap.
    pub const SIZE: usize = 32;
    const SIZE_U64: u64 = 32;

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

/// Pure-memory bindless texture descriptor heap over caller-owned 256-bit slots.
///
/// Every slot `id` resides at `gpu_base + id.0 * 32` with uniform stride and zero driver
/// indirection tables.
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
        let capacity = self.slots.len();
        let idx = id.slot().ok_or(HeapOutOfBounds { id, capacity })?;
        let slot = self.slots.get_mut(idx).ok_or(HeapOutOfBounds { id, capacity })?;
        *slot = desc;
        Ok(())
    }

    /// Reads the descriptor stored at slot `id`, or `None` if out of bounds.
    #[inline]
    pub fn read(&self, id: TexId) -> Option<&TexDesc256> {
        self.slots.get(id.slot()?)
    }

    /// Computes the GPU virtual address of slot `id` (`gpu_base + id * 32`), or `None` if out
    /// of bounds, on a misaligned GPU base or on 64-bit address overflow.
    #[inline]
    pub fn gpu_addr_of(&self, id: TexId) -> Option<GpuAddr> {
        self.read(id)?;
        if !self.gpu_base.is_aligned(TexDesc256::SIZE_U64) {
            return None;
        }
        let byte_offset = u64::from(id.0).checked_mul(TexDesc256::SIZE_U64)?;
        let start = self.gpu_base.checked_add(byte_offset)?;
        start.checked_add(TexDesc256::SIZE_U64 - 1)?;
        Some(start)
    }

    /// Views all slots in the heap as a read-only slice.
    #[inline]
    pub fn as_slice(&self) -> &[TexDesc256] {
        self.slots
    }
}

#[test]
fn gpu_allocations_require_addressable_last_byte() {
    let mut storage = [0xa5; 4];
    let mut frame = GpuFrameAlloc::new(&mut storage, GpuAddr::new(u64::MAX - 2));
    assert!(matches!(
        frame.alloc_with_align(1, &[0u8; 4]),
        Err(FrameAllocError::AddressOverflow)
    ));
    assert_eq!(frame.used(), 0);
    assert!(frame.alloc_with_align(1, &[0u8; 3]).is_ok());
    let mut slots = [TexDesc256::ZERO];
    let heap = DescriptorHeap::new(&mut slots, GpuAddr::new(u64::MAX - 30));
    assert!(heap.gpu_addr_of(TexId::new(0)).is_none());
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
#[derive(Copy, Clone, PartialEq, Eq, Hash)]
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
#[derive(Copy, Clone, PartialEq, Eq, Hash)]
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
#[derive(Copy, Clone, Default, PartialEq, Eq)]
pub struct HazardTracker {
    compute_buffer: StageFlags,
    indirect_args: StageFlags,
    descriptor_heap: StageFlags,
    color_target: StageFlags,
    depth_target: StageFlags,
}

impl HazardTracker {
    /// Creates an empty tracker with no pending writes.
    #[inline]
    pub const fn new() -> Self {
        Self {
            compute_buffer: StageFlags::NONE,
            indirect_args: StageFlags::NONE,
            descriptor_heap: StageFlags::NONE,
            color_target: StageFlags::NONE,
            depth_target: StageFlags::NONE,
        }
    }

    /// Clears all tracked pending writes.
    #[inline]
    pub fn clear(&mut self) {
        *self = Self::new();
    }

    /// Returns the pending writer stages for `kind`.
    #[inline]
    pub const fn pending_for(&self, kind: StageWriteKind) -> StageFlags {
        match kind {
            StageWriteKind::ComputeBuffer => self.compute_buffer,
            StageWriteKind::IndirectArgs => self.indirect_args,
            StageWriteKind::DescriptorHeap => self.descriptor_heap,
            StageWriteKind::ColorTarget => self.color_target,
            StageWriteKind::DepthTarget => self.depth_target,
        }
    }

    #[inline]
    fn slot_mut(&mut self, kind: StageWriteKind) -> &mut StageFlags {
        match kind {
            StageWriteKind::ComputeBuffer => &mut self.compute_buffer,
            StageWriteKind::IndirectArgs => &mut self.indirect_args,
            StageWriteKind::DescriptorHeap => &mut self.descriptor_heap,
            StageWriteKind::ColorTarget => &mut self.color_target,
            StageWriteKind::DepthTarget => &mut self.depth_target,
        }
    }

    /// Returns `true` if any hazard domain has unsynchronized pending writes.
    #[inline]
    pub const fn has_pending(&self) -> bool {
        !self.compute_buffer.is_empty()
            || !self.indirect_args.is_empty()
            || !self.descriptor_heap.is_empty()
            || !self.color_target.is_empty()
            || !self.depth_target.is_empty()
    }

    /// Records that `stage` wrote to the memory domain `kind`.
    #[inline]
    pub fn record_write(&mut self, stage: StageFlags, kind: StageWriteKind) {
        if !stage.is_empty() {
            *self.slot_mut(kind) |= stage;
        }
    }

    /// Synthesizes the minimal [`BarrierCmd`] required before `reader_stage` performs a
    /// `read_kind` read, clearing the satisfied pending writes.
    ///
    /// Returns `None` if no pending writes conflict with `read_kind` or `reader_stage` is empty.
    pub fn synthesize_barrier(
        &mut self,
        reader_stage: StageFlags,
        read_kind: StageReadKind,
    ) -> Option<BarrierCmd> {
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
        let mut host_read = false;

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
                StageReadKind::HostRead => host_read = true,
            }
        }

        // Host readback covers every domain. Drain it last so it cannot hide
        // descriptor/indirect invalidations or lose HOST_READ to an earlier drain.
        if host_read {
            before |= self.compute_buffer | self.indirect_args | self.descriptor_heap;
            self.drain_domain(StageWriteKind::ColorTarget, &mut before, &mut hazards);
            self.drain_domain(StageWriteKind::DepthTarget, &mut before, &mut hazards);
            self.clear();
            hazards |= HazardFlags::HOST_READ;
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
                let slot = self.slot_mut(kind);
                *slot = slot.difference(barrier.before);
            }
        }
    }

    #[inline]
    fn drain_domain(
        &mut self,
        kind: StageWriteKind,
        before: &mut StageFlags,
        hazards: &mut HazardFlags,
    ) {
        let writers = self.pending_for(kind);
        if !writers.is_empty() {
            *before |= writers;
            *hazards |= kind.read_hazard();
            *self.slot_mut(kind) = StageFlags::NONE;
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
        Self {
            color_formats: [Some(color), None, None, None, None, None, None, None],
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
#[derive(Copy, Clone, PartialEq)]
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
    (hash ^ u64::from_le_bytes([byte, 0, 0, 0, 0, 0, 0, 0])).wrapping_mul(FNV_PRIME)
}

#[inline]
const fn fnv_u64(hash: u64, value: u64) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7] = value.to_le_bytes();
    let h = fnv_byte(hash, b0);
    let h = fnv_byte(h, b1);
    let h = fnv_byte(h, b2);
    let h = fnv_byte(h, b3);
    let h = fnv_byte(h, b4);
    let h = fnv_byte(h, b5);
    let h = fnv_byte(h, b6);
    fnv_byte(h, b7)
}

#[inline]
const fn hash_opt_color(hash: u64, color: Option<PixelFormat>) -> u64 {
    match color {
        Some(pf) => fnv_byte(fnv_byte(hash, 1), pf.tag()),
        None => fnv_byte(fnv_byte(hash, 0), 0),
    }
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

        let [c0, c1, c2, c3, c4, c5, c6, c7] = raster.color_formats;
        if raster.color_count > 0 {
            h = hash_opt_color(h, c0);
        }
        if raster.color_count > 1 {
            h = hash_opt_color(h, c1);
        }
        if raster.color_count > 2 {
            h = hash_opt_color(h, c2);
        }
        if raster.color_count > 3 {
            h = hash_opt_color(h, c3);
        }
        if raster.color_count > 4 {
            h = hash_opt_color(h, c4);
        }
        if raster.color_count > 5 {
            h = hash_opt_color(h, c5);
        }
        if raster.color_count > 6 {
            h = hash_opt_color(h, c6);
        }
        if raster.color_count > 7 {
            h = hash_opt_color(h, c7);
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
        h = fnv_byte(h, if raster.alpha_to_coverage { 1 } else { 0 });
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

/// Fixed-capacity, zero-allocation unified kernel command buffer bound to frame lifetime `'frame`.
///
/// Every typed recording method (`dispatch`, `draw_indirect`, `kick_meshlets`, `spawn_wave`)
/// requires a [`RootPtr`], ensuring at compile time that no root pointer can outlive
/// the frame bump arena feeding this command buffer.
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
        match self.cmds.get(..self.len) {
            Some(s) => s,
            None => &self.cmds,
        }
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
        let Some(slot) = self.cmds.get_mut(self.len) else {
            return Err(CmdError::BufferFull { capacity: MAX_CMDS });
        };
        *slot = cmd;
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
        if groups.contains(&0) {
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
    pub fn signal_after(
        &mut self,
        stage: StageFlags,
        counter_addr: GpuAddr,
        token: u64,
    ) -> Result<(), CmdError> {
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
    pub fn wait_before(
        &mut self,
        stage: StageFlags,
        counter_addr: GpuAddr,
        token: u64,
    ) -> Result<(), CmdError> {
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
