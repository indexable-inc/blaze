//! Compile-time format-typed GPU texture handles, ping-pong temporal/fluid texture pairs,
//! zero-stall N-slot GPU→CPU readback rings, and zero-heap declarative compute/RT pass graphs.
//!
//! All types are strictly `#![no_std]` with zero heap allocation and zero silent CPU fallbacks
//! (Rules 3, 11, 73).

use core::marker::PhantomData;
use core::mem::MaybeUninit;

use crate::abi::Pod;
use crate::error::{ErrorMsg, SiliconError};
use crate::metal::{MetalBuf, MetalBuffer, MetalDevice, MetalSliceGuard, MetalTexFormat, MetalTexture2d};
use crate::rt::MetalAccelStruct;
use crate::window::{FRAME_RING_LEN, FramePresentTiming, LiveMetalWindow, RtComputePass};

/// Compile-time proof of a GPU 2D texture's [`MetalTexFormat`] (Rule 73: type-then-lint-then-rule).
pub trait TexFormatMarker {
    /// Exact [`MetalTexFormat`] proven by this zero-sized marker type.
    const FORMAT: MetalTexFormat;
}

/// Zero-sized marker for `MTLPixelFormatRGBA32Float` (`125`) — 128-bit full-precision HDR/reservoir textures.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Rgba32F;

impl TexFormatMarker for Rgba32F {
    const FORMAT: MetalTexFormat = MetalTexFormat::Rgba32Float;
}

/// Zero-sized marker for `MTLPixelFormatRGBA16Float` (`115`) — 64-bit linear HDR/temporal history textures.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Rgba16F;

impl TexFormatMarker for Rgba16F {
    const FORMAT: MetalTexFormat = MetalTexFormat::Rgba16Float;
}

/// Zero-sized marker for `MTLPixelFormatRGBA8Unorm` (`70`) — 32-bit normalized RGBA textures.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Rgba8Unorm;

impl TexFormatMarker for Rgba8Unorm {
    const FORMAT: MetalTexFormat = MetalTexFormat::Rgba8Unorm;
}

/// Zero-sized marker for `MTLPixelFormatR32Float` (`55`) — 32-bit scalar float depth/moment/variance textures.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct R32F;

impl TexFormatMarker for R32F {
    const FORMAT: MetalTexFormat = MetalTexFormat::R32Float;
}

/// Zero-sized marker for `MTLPixelFormatRG16Float` (`65`) — 32-bit two-channel motion/normal textures.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Rg16F;

impl TexFormatMarker for Rg16F {
    const FORMAT: MetalTexFormat = MetalTexFormat::Rg16Float;
}

/// GPU-private 2D Metal texture whose [`MetalTexFormat`] is proven at compile time by `F`.
pub struct TypedTex2d<F: TexFormatMarker> {
    inner: MetalTexture2d,
    _fmt: PhantomData<F>,
}

impl<F: TexFormatMarker> TypedTex2d<F> {
    /// Allocates a GPU-private 2D texture on `metal` with format [`F::FORMAT`].
    pub fn new(metal: &MetalDevice, width: u32, height: u32) -> Result<Self, SiliconError> {
        let inner = metal.new_texture_2d(width, height, F::FORMAT)?;
        Ok(Self { inner, _fmt: PhantomData })
    }

    /// Texture width in pixels.
    #[inline]
    pub fn width(&self) -> u32 {
        self.inner.width()
    }

    /// Texture height in pixels.
    #[inline]
    pub fn height(&self) -> u32 {
        self.inner.height()
    }

    /// Compile-time proven [`MetalTexFormat`] of this texture.
    #[inline]
    pub const fn format(&self) -> MetalTexFormat {
        F::FORMAT
    }

    /// Borrows the underlying [`MetalTexture2d`] for compute encoder texture bindings.
    #[inline]
    pub fn raw(&self) -> &MetalTexture2d {
        &self.inner
    }

    /// Consumes this typed wrapper and returns the underlying [`MetalTexture2d`].
    #[inline]
    pub fn into_raw(self) -> MetalTexture2d {
        self.inner
    }
}

impl MetalDevice {
    /// Allocates a format-typed GPU-private 2D texture proving [`F::FORMAT`] at compile time.
    pub fn new_typed_texture_2d<F: TexFormatMarker>(
        &self,
        width: u32,
        height: u32,
    ) -> Result<TypedTex2d<F>, SiliconError> {
        TypedTex2d::new(self, width, height)
    }
}

/// Double-buffered GPU texture pair for stateful temporal accumulation, SVGF history, or fluid
/// simulation passes.
///
/// Guarantees `read()` and `write()` always reference distinct textures by construction and
/// tracks whether at least one frame has been committed via [`Self::swap`].
pub struct PingPongTex2d<F: TexFormatMarker> {
    textures: [TypedTex2d<F>; 2],
    parity: usize,
    initialized: bool,
}

impl<F: TexFormatMarker> PingPongTex2d<F> {
    /// Allocates a matched pair of GPU-private `width × height` textures of format `F`.
    pub fn new(metal: &MetalDevice, width: u32, height: u32) -> Result<Self, SiliconError> {
        let a = metal.new_typed_texture_2d::<F>(width, height)?;
        let b = metal.new_typed_texture_2d::<F>(width, height)?;
        Ok(Self { textures: [a, b], parity: 0, initialized: false })
    }

    /// Wraps two pre-allocated format-typed textures after verifying matching dimensions.
    pub fn from_pair(a: TypedTex2d<F>, b: TypedTex2d<F>) -> Result<Self, SiliconError> {
        if a.width() != b.width() || a.height() != b.height() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "PingPongTex2d requires identical texture dimensions ({}x{} vs {}x{})",
                a.width(),
                a.height(),
                b.width(),
                b.height()
            ))));
        }
        Ok(Self { textures: [a, b], parity: 0, initialized: false })
    }

    /// Texture width in pixels.
    #[inline]
    pub fn width(&self) -> u32 {
        self.textures[0].width()
    }

    /// Texture height in pixels.
    #[inline]
    pub fn height(&self) -> u32 {
        self.textures[0].height()
    }

    /// Compile-time proven [`MetalTexFormat`] of both ping-pong textures.
    #[inline]
    pub const fn format(&self) -> MetalTexFormat {
        F::FORMAT
    }

    /// Returns the raw [`MetalTexture2d`] bound as the read-only history input for this frame.
    #[inline]
    pub fn read(&self) -> &MetalTexture2d {
        self.textures[self.parity].raw()
    }

    /// Returns the raw [`MetalTexture2d`] bound as the write-only output target for this frame.
    #[inline]
    pub fn write(&self) -> &MetalTexture2d {
        self.textures[self.parity ^ 1].raw()
    }

    /// Returns the typed read-only history texture for this frame.
    #[inline]
    pub fn read_typed(&self) -> &TypedTex2d<F> {
        &self.textures[self.parity]
    }

    /// Returns the typed write-only output texture for this frame.
    #[inline]
    pub fn write_typed(&self) -> &TypedTex2d<F> {
        &self.textures[self.parity ^ 1]
    }

    /// Marks the written texture as valid history and flips read/write parity for the next frame.
    #[inline]
    pub fn swap(&mut self) {
        self.initialized = true;
        self.parity ^= 1;
    }

    /// Invalidates history (e.g. after a camera cut or resize) and resets parity to `0`.
    #[inline]
    pub fn reset(&mut self) {
        self.initialized = false;
        self.parity = 0;
    }

    /// Returns `true` once [`Self::swap`] has been called at least once since creation/reset.
    #[inline]
    pub const fn is_initialized(&self) -> bool {
        self.initialized
    }

    /// Current read-texture parity (`0` or `1`).
    #[inline]
    pub const fn parity(&self) -> usize {
        self.parity
    }
}

/// Zero-stall `N`-slot GPU→CPU shared-memory readback ring (`N >= FRAME_RING_LEN + 1`).
///
/// For pipelined live frames, GPU pass `frame_idx` writes into slot `frame_idx % N`, while the
/// CPU reads completed results from slot `(frame_idx - in_flight_depth) % N` only once
/// `frame_idx >= in_flight_depth`. With `N >= FRAME_RING_LEN + 1` (e.g. `N = 4` for triple
/// buffering with `in_flight_depth = 3`), the read slot differs from the current write slot.
/// The caller must still synchronize with the earlier GPU write before reading.
pub struct ReadbackRing<T: Pod + Default, const N: usize> {
    slots: [MetalBuf<T>; N],
    elems_per_slot: usize,
}

impl<T: Pod + Default, const N: usize> ReadbackRing<T, N> {
    /// Returns the ring slot index written by GPU frame `frame_idx` (`frame_idx % N`).
    #[inline]
    pub const fn write_slot_index(frame_idx: u64) -> usize {
        assert!(N > 0, "ReadbackRing requires N > 0");
        (frame_idx % (N as u64)) as usize
    }

    /// Returns the previous slot for a pipeline depth in `1..N`, or `None` during
    /// warmup or for an invalid depth. Zero would select the current write slot.
    #[inline]
    pub const fn read_slot_index(frame_idx: u64, in_flight_depth: u64) -> Option<usize> {
        if in_flight_depth == 0 || in_flight_depth >= (N as u64) || frame_idx < in_flight_depth {
            return None;
        }
        Some(((frame_idx - in_flight_depth) % (N as u64)) as usize)
    }

    /// Allocates `N` default-initialized (`T::default()`) shared readback buffers of `elems_per_slot`
    /// elements each.
    ///
    /// Rejects `N < FRAME_RING_LEN + 1` (triple-buffered live windows require at least 4 slots)
    /// and `elems_per_slot == 0` with [`SiliconError::InvalidArgument`].
    pub fn new(metal: &MetalDevice, elems_per_slot: usize) -> Result<Self, SiliconError> {
        if N < FRAME_RING_LEN + 1 {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "ReadbackRing requires N >= {} slots for zero-stall triple-buffered readback (got {N})",
                FRAME_RING_LEN + 1
            ))));
        }
        if elems_per_slot == 0 {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "ReadbackRing::new requires elems_per_slot > 0",
            )));
        }
        let mut init_slots: [Option<MetalBuf<T>>; N] = core::array::from_fn(|_| None);
        for slot in &mut init_slots {
            let mut buf = metal.new_typed_buffer::<T>(elems_per_slot)?;
            buf.as_mut_slice().fill(T::default());
            *slot = Some(buf);
        }
        let slots = init_slots.map(|opt| match opt {
            Some(buf) => buf,
            None => unreachable!("all N readback ring slots were initialized above"),
        });
        Ok(Self { slots, elems_per_slot })
    }

    /// Returns the untyped [`MetalBuffer`] for GPU writes during `frame_idx` (`frame_idx % N`).
    #[inline]
    pub fn write_buf(&self, frame_idx: u64) -> &MetalBuffer {
        self.slots[Self::write_slot_index(frame_idx)].raw_buffer_ref()
    }

    /// Returns the typed [`MetalBuf<T>`] for `frame_idx` (`frame_idx % N`).
    #[inline]
    pub fn write_buf_typed(&self, frame_idx: u64) -> &MetalBuf<T> {
        &self.slots[Self::write_slot_index(frame_idx)]
    }

    /// Returns a mutable reference to the typed [`MetalBuf<T>`] for `frame_idx` (`frame_idx % N`).
    #[inline]
    pub fn write_buf_typed_mut(&mut self, frame_idx: u64) -> &mut MetalBuf<T> {
        &mut self.slots[Self::write_slot_index(frame_idx)]
    }

    /// Reads the completed GPU→CPU readback slice from `(frame_idx - in_flight_depth) % N`.
    ///
    /// The caller must first wait for the corresponding submission (for example,
    /// acquire the live window's ring slot at depth three). Frame arithmetic
    /// alone cannot establish GPU completion. Use `read_latest_sync` for depth zero.
    #[inline]
    pub fn read_completed(
        &self,
        frame_idx: u64,
        in_flight_depth: u64,
    ) -> Option<MetalSliceGuard<'_, T>> {
        let slot = Self::read_slot_index(frame_idx, in_flight_depth)?;
        match self.slots[slot].try_borrow_slice() {
            Ok(guard) => Some(guard),
            Err(_) => None,
        }
    }

    /// Reads the slice written by synchronous headless dispatch `frame_idx` (`frame_idx % N`).
    #[inline]
    pub fn read_latest_sync(&self, frame_idx: u64) -> MetalSliceGuard<'_, T> {
        self.slots[Self::write_slot_index(frame_idx)].borrow_slice()
    }

    /// Number of `T` elements per ring slot.
    #[inline]
    pub const fn elems_per_slot(&self) -> usize {
        self.elems_per_slot
    }

    /// Total number of ring slots (`N`).
    #[inline]
    pub const fn slot_count(&self) -> usize {
        N
    }
}

/// Parameters for an inline hardware TLAS rebuild encoded at the start of a pass graph:
/// `(tlas, instance_descriptors_buf, instance_count, scratch_buf)`.
pub type TlasRebuild<'a> = (&'a MetalAccelStruct, &'a MetalBuffer, usize, &'a MetalBuffer);

/// Zero-heap fixed-capacity declarative compute/RT pass graph.
///
/// Collects up to `MAX_PASSES` [`RtComputePass`] stages on the stack and executes them in a
/// single Metal command buffer — either pipelined to a live 120 Hz [`LiveMetalWindow`] or
/// synchronously headless on [`MetalDevice`].
pub struct PassGraph<'a, const MAX_PASSES: usize> {
    passes: [MaybeUninit<RtComputePass<'a>>; MAX_PASSES],
    len: usize,
}

impl<'a, const MAX_PASSES: usize> PassGraph<'a, MAX_PASSES> {
    /// Creates an empty fixed-capacity [`PassGraph`] on the stack with zero heap allocation.
    #[inline]
    pub fn new() -> Self {
        Self { passes: core::array::from_fn(|_| MaybeUninit::uninit()), len: 0 }
    }

    /// Appends `pass` to the graph, returning [`SiliconError::InvalidArgument`] if `MAX_PASSES`
    /// would be exceeded.
    pub fn push(&mut self, pass: RtComputePass<'a>) -> Result<(), SiliconError> {
        if self.len >= MAX_PASSES {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                "PassGraph capacity exceeded (max {MAX_PASSES} passes)"
            ))));
        }
        self.passes[self.len].write(pass);
        self.len += 1;
        Ok(())
    }

    /// Clears all recorded passes from the graph for reuse on the next frame.
    #[inline]
    pub fn clear(&mut self) {
        self.len = 0;
    }

    /// Number of passes currently recorded in the graph.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if no passes have been pushed.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Maximum number of passes this graph can hold (`MAX_PASSES`).
    #[inline]
    pub const fn capacity(&self) -> usize {
        MAX_PASSES
    }

    /// Views the recorded passes in execution order as a contiguous slice.
    #[inline]
    pub fn as_slice(&self) -> &[RtComputePass<'a>] {
        // SAFETY: MaybeUninit has the size and alignment of its element.
        // push initializes the entire prefix before increasing len, and
        // the borrow prevents that prefix being overwritten during access.
        unsafe {
            core::slice::from_raw_parts(self.passes.as_ptr().cast::<RtComputePass<'a>>(), self.len)
        }
    }

    /// Executes the recorded pass graph pipelined onto a live 120 Hz [`LiveMetalWindow`] in one
    /// Metal command buffer, optionally rebuilding the hardware TLAS first.
    pub fn execute_live(
        &self,
        window: &mut LiveMetalWindow,
        metal: &MetalDevice,
        blases: &[&MetalAccelStruct],
        tlas_rebuild: Option<TlasRebuild<'_>>,
    ) -> Result<FramePresentTiming, SiliconError> {
        if self.is_empty() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "PassGraph::execute_live requires at least one compute pass",
            )));
        }
        window.present_rt_passes(metal, self.as_slice(), blases, tlas_rebuild)
    }

    /// Executes the recorded pass graph synchronously and headless on `metal` in one Metal command
    /// buffer, returning hardware GPU execution time in nanoseconds.
    ///
    /// Rejects an empty graph or any pass with `bind_drawable_slot.is_some()` with
    /// [`SiliconError::InvalidArgument`] (Rule 3: never silently skips passes).
    pub fn execute_headless(
        &self,
        metal: &MetalDevice,
        blases: &[&MetalAccelStruct],
        tlas_rebuild: Option<TlasRebuild<'_>>,
    ) -> Result<u64, SiliconError> {
        if self.is_empty() {
            return Err(SiliconError::InvalidArgument(ErrorMsg::from_str_trunc(
                "PassGraph::execute_headless requires at least one compute pass",
            )));
        }
        for (idx, pass) in self.as_slice().iter().enumerate() {
            if pass.bind_drawable_slot.is_some() {
                return Err(SiliconError::InvalidArgument(ErrorMsg::from_fmt(format_args!(
                    "PassGraph::execute_headless rejected pass {idx}: bind_drawable_slot is unsupported headless"
                ))));
            }
        }
        metal.dispatch_rt_passes_headless(self.as_slice(), blases, tlas_rebuild)
    }
}

impl<'a, const MAX_PASSES: usize> Default for PassGraph<'a, MAX_PASSES> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}
