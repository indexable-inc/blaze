//! Unified CuTe-style 2D and hierarchical N-D tile layouts ([`CuteLayout`], [`TvLayout`]),
//! address-space markers, XOR shared-memory swizzling, static bank-conflict verification
//! ([`CuteLayout::check_bank_conflicts`] → [`ConflictFreeProof`]),
//! TileLang 3-stage layout inference ([`infer_tile_layouts`]), typed [`TileView`]s, and linear
//! async DMA tokens ([`AsyncCopyToken`] → `.wait()` → `TileView<Shared>`).
//!
//! Strictly `#![no_std]`, zero heap allocations, and zero `unsafe`.

#![forbid(unsafe_code)]

use crate::schedule::{TargetModel, Vendor};
use crate::{u32_from_u8, u64_from_u32, u64_from_usize, usize_from_u8, usize_from_u32};
use core::marker::PhantomData;

/// Classification of a GPU/accelerator memory address space.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum SpaceKind {
    /// Device/unified global memory (HBM / DRAM).
    Global,
    /// Workgroup/CTA on-chip SRAM (CUDA shared memory / AMD LDS / Metal threadgroup memory).
    Shared,
    /// Dedicated matrix/tensor memory (e.g. Blackwell TMEM / Arm SME ZA array).
    TensorMem,
    /// Per-thread register file.
    Reg,
}

mod sealed {
    pub trait Sealed {}
}

/// Sealed marker trait for GPU/accelerator memory address spaces.
pub trait MemorySpace: sealed::Sealed + Copy + 'static {
    const KIND: SpaceKind;
    const NAME: &'static str;
}

/// Global device/unified memory address space.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Global;

/// Workgroup-shared SRAM address space.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Shared;

/// Dedicated tensor/matrix memory address space (TMEM / SME ZA).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct TensorMem;

/// Per-thread register file address space.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Reg;

impl sealed::Sealed for Global {}
impl sealed::Sealed for Shared {}
impl sealed::Sealed for TensorMem {}
impl sealed::Sealed for Reg {}

impl MemorySpace for Global {
    const KIND: SpaceKind = SpaceKind::Global;
    const NAME: &'static str = "global";
}

impl MemorySpace for Shared {
    const KIND: SpaceKind = SpaceKind::Shared;
    const NAME: &'static str = "shared";
}

impl MemorySpace for TensorMem {
    const KIND: SpaceKind = SpaceKind::TensorMem;
    const NAME: &'static str = "tmem";
}

impl MemorySpace for Reg {
    const KIND: SpaceKind = SpaceKind::Reg;
    const NAME: &'static str = "reg";
}

/// CuTe-style XOR address swizzle `Swizzle<bits, base, shift>`.
///
/// Leaves the low `base` bits untouched (preserving vector/atom alignment) and XORs the `bits`
/// bits at `[base + shift .. base + shift + bits)` into `[base .. base + bits)`:
///
/// `swizzled = offset ^ (((offset >> (base + shift)) & ((1 << bits) - 1)) << base)`.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Swizzle {
    pub bits: u8,
    pub base: u8,
    pub shift: u8,
}

impl Swizzle {
    /// Identity swizzle (no bit permutation).
    pub const NONE: Self = Self { bits: 0, base: 0, shift: 0 };

    /// Constructs an XOR swizzle with `bits` mask width, `base` unswizzled LSB count, and `shift`
    /// source-bit displacement.
    #[inline]
    pub const fn xor(bits: u8, base: u8, shift: u8) -> Self {
        Self { bits, base, shift }
    }

    /// Returns `true` when this swizzle performs no permutation.
    #[inline]
    pub const fn is_none(self) -> bool {
        self.bits == 0 || self.shift == 0 || u32_from_u8(self.bits) >= usize::BITS
            || u32_from_u8(self.base) + u32_from_u8(self.shift) >= usize::BITS
    }

    /// Applies the XOR swizzle to a linear element `offset`.
    #[inline]
    pub const fn apply(self, offset: usize) -> usize {
        if self.is_none() {
            return offset;
        }
        // is_none ruled out a sum at or above the pointer width.
        let src_shift = self.base + self.shift;
        let mask = (1usize << self.bits) - 1;
        let hi = (offset >> src_shift) & mask;
        offset ^ (hi << self.base)
    }
}

/// Shared-memory bank geometry for a target architecture.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct BankConfig {
    /// Number of independent SRAM banks (0 disables bank-conflict checks, e.g. CPU cache).
    pub banks: u32,
    /// Width of one SRAM bank word in bytes (typically 4 bytes).
    pub word_bytes: u32,
    /// Number of lanes issuing simultaneous bank accesses in a single warp/wavefront phase.
    pub warp_lanes: u32,
}

impl BankConfig {
    /// NVIDIA shared memory: 32 banks × 4-byte words, 32-lane warp.
    pub const NVIDIA_32: Self = Self { banks: 32, word_bytes: 4, warp_lanes: 32 };
    /// AMD LDS: 32 banks × 4-byte words, 32-lane wave/half-wave LDS issue phase.
    pub const AMD_32: Self = Self { banks: 32, word_bytes: 4, warp_lanes: 32 };
    /// Apple GPU threadgroup memory: 32 banks × 4-byte words, 32-lane SIMD-group.
    pub const APPLE_32: Self = Self { banks: 32, word_bytes: 4, warp_lanes: 32 };
}

/// Access direction verified across a warp/wavefront.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AccessAxis {
    /// Lanes access consecutive columns within a fixed row.
    Row,
    /// Lanes access consecutive rows within a fixed column.
    Col,
}

/// Diagnostic describing the worst shared-memory bank conflict found in a layout.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct BankConflict {
    pub access_axis: AccessAxis,
    /// Zero means the geometry or address range cannot be verified.
    pub worst_way: u32,
    pub bank: u32,
}

impl BankConflict {
    const INVALID: Self = Self { access_axis: AccessAxis::Row, worst_way: 0, bank: 0 };
}

/// Zero-sized unforgeable proof token returned by [`CuteLayout::check_bank_conflicts`] certifying
/// that every warp transaction is 1-way bank-conflict-free.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct ConflictFreeProof {
    _private: (),
}

/// Read-only tile view backed by a slice, tagged with its [`MemorySpace`] and [`CuteLayout`].
#[derive(Debug, PartialEq, Eq)]
pub struct TileView<'a, T, S: MemorySpace> {
    data: &'a [T],
    layout: CuteLayout,
    _space: PhantomData<S>,
}

impl<T, S: MemorySpace> Copy for TileView<'_, T, S> {}

impl<T, S: MemorySpace> Clone for TileView<'_, T, S> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<'a, T, S: MemorySpace> TileView<'a, T, S> {
    /// Creates a typed tile view if `data` is large enough to cover `layout.span_elems()`.
    #[inline]
    pub const fn new(data: &'a [T], layout: CuteLayout) -> Option<Self> {
        let Some(span) = layout.checked_span_elems() else {
            return None;
        };
        if data.len() < span {
            return None;
        }
        Some(Self { data, layout, _space: PhantomData })
    }

    /// Returns the tile's [`CuteLayout`].
    #[inline]
    pub const fn layout(&self) -> CuteLayout {
        self.layout
    }

    /// Logical row count.
    #[inline]
    pub const fn rows(&self) -> u32 {
        self.layout.rows()
    }

    /// Logical column count.
    #[inline]
    pub const fn cols(&self) -> u32 {
        self.layout.cols()
    }

    /// Memory address space kind of this tile.
    #[inline]
    pub const fn space(&self) -> SpaceKind {
        S::KIND
    }

    /// Underlying backing slice.
    #[inline]
    pub const fn as_slice(&self) -> &'a [T] {
        self.data
    }

    /// Reads the element at logical coordinate `(r, c)`, applying bounds checking and swizzling.
    #[inline]
    pub fn get(&self, r: u32, c: u32) -> Option<&'a T> {
        let idx = self.layout.offset(r, c)?;
        self.data.get(idx)
    }

    /// Returns a transposed view over the same backing memory, or `None` if the underlying
    /// [`CuteLayout`] does not admit a 2D transpose.
    #[inline]
    pub const fn transpose(self) -> Option<Self> {
        match self.layout.transpose_2d() {
            Ok(layout) => Some(Self { data: self.data, layout, _space: PhantomData }),
            Err(_) => None,
        }
    }
}

/// Linear in-flight async DMA token representing a copy into shared memory (`cp.async` / TMA).
///
/// The destination buffer remains exclusively borrowed until [`Self::wait`] consumes the token
/// and yields a safe readable [`TileView<'a, T, Shared>`].
#[must_use = "async copy token must be awaited with .wait() before reading the tile"]
#[cfg_attr(blaze, blaze::linear)]
#[derive(Debug)]
pub struct AsyncCopyToken<'a, T> {
    dst: &'a [T],
    layout: CuteLayout,
    stage: u8,
}

impl<'a, T> AsyncCopyToken<'a, T> {
    /// Pipeline stage index associated with this async copy.
    #[inline]
    pub const fn stage(&self) -> u8 {
        self.stage
    }

    /// Destination shared-memory [`CuteLayout`].
    #[inline]
    pub const fn layout(&self) -> CuteLayout {
        self.layout
    }

    /// Waits for the async DMA transaction to complete, consuming this linear token and yielding
    /// a safe readable [`TileView`] in [`Shared`] memory space.
    #[inline]
    pub fn wait(self) -> TileView<'a, T, Shared> {
        TileView { data: self.dst, layout: self.layout, _space: PhantomData }
    }
}

/// Initiates an async DMA transfer of `layout` from `src` into shared-memory buffer `dst` for
/// pipeline `stage`, returning a linear [`AsyncCopyToken`].
///
/// On the CPU oracle this performs the deterministic copy of `layout.span_elems()` elements
/// (scattering into swizzled shared-memory slots when `layout.swizzle` is active so that
/// [`TileView::get`] reads back exact logical coordinates after [`AsyncCopyToken::wait`]).
/// Returns `None` if `src` or `dst` is smaller than `layout.span_elems()`.
pub fn start_async_copy<'a, T: Copy>(
    src: &[T],
    dst: &'a mut [T],
    layout: CuteLayout,
    stage: u8,
) -> Option<AsyncCopyToken<'a, T>> {
    let span = layout.checked_span_elems()?;
    let src = src.get(..span)?;
    let dst = dst.get_mut(..span)?;
    if layout.swizzle.is_none() {
        dst.copy_from_slice(src);
    } else {
        for idx in 0..layout.size() {
            let src_idx = layout.eval_1d_linear(idx)?;
            let dst_idx = layout.swizzle.apply(src_idx);
            *dst.get_mut(dst_idx)? = *src.get(src_idx)?;
        }
    }
    Some(AsyncCopyToken { dst, layout, stage })
}

// ===========================================================================
// Hierarchical CuTe Layout Algebra (`Shape : Stride`)
// ===========================================================================

/// Fixed maximum number of modes in a `#![no_std]` zero-allocation [`CuteLayout`].
pub const MAX_MODES: usize = 8;

/// One `(shape : stride)` mode in a hierarchical [`CuteLayout`].
///
/// A `stride` of `0` denotes a broadcast mode (all coordinates along this mode map to offset `0`).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Mode {
    pub shape: u32,
    pub stride: u32,
}

impl Mode {
    /// Canonical unit mode `1 : 0` (single coordinate `0` mapped to offset `0`).
    pub const UNIT: Self = Self { shape: 1, stride: 0 };

    /// Constructs a mode `shape : stride`.
    #[inline]
    pub const fn new(shape: u32, stride: u32) -> Self {
        Self { shape, stride }
    }

    fn from_wide(shape: u64, stride: u64) -> Result<Self, LayoutAlgebraError> {
        let (Ok(shape), Ok(stride)) = (u32::try_from(shape), u32::try_from(stride)) else {
            return Err(LayoutAlgebraError::Overflow);
        };
        Ok(Self { shape, stride })
    }

    const fn term(self, coord: u32) -> Option<usize> {
        usize_from_u32(coord).checked_mul(usize_from_u32(self.stride))
    }
}

/// Typed error returned by hierarchical CuTe layout algebra operations.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum LayoutAlgebraError {
    /// Operation would exceed [`MAX_MODES`] fixed-capacity modes.
    TooManyModes,
    /// A mode shape or target extent was zero.
    ZeroShape,
    /// Composition or complement straddles an indivisible mode boundary or non-identity inner
    /// swizzle.
    NonDivisibleComposition,
    /// Operation requires an injective (non-overlapping, non-broadcast) layout.
    NonInjective,
    /// Intermediate shape, stride, or offset arithmetic overflowed `u32` / `usize`.
    Overflow,
    /// Layout rank, tiling divisor, or target hardware capability is incompatible with the
    /// requested operation.
    IncompatibleTarget,
}

/// Fixed-capacity hierarchical CuTe layout `(s_0, ..., s_{r-1}) : (d_0, ..., d_{r-1})` with
/// optional outer XOR [`Swizzle`] and optional 2-group hierarchical boundary `group_split`.
///
/// Coordinates follow CuTe co-lexicographical ordering: mode `0` varies fastest in 1D index space
/// (`c_0 = idx % s_0`, `c_1 = (idx / s_0) % s_1`, ...), and `eval_1d(idx)` computes
/// `swizzle.apply(sum_i c_i * d_i)`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct CuteLayout {
    pub modes: [Mode; MAX_MODES],
    pub rank: u8,
    pub swizzle: Swizzle,
    /// Optional hierarchical group split separating modes `[0..group_split)` from
    /// `[group_split..rank)`. `0` denotes an ungrouped flat mode tuple.
    pub group_split: u8,
}

impl Default for CuteLayout {
    #[inline]
    fn default() -> Self {
        Self {
            modes: [Mode::UNIT; MAX_MODES],
            rank: 1,
            swizzle: Swizzle::NONE,
            group_split: 0,
        }
    }
}

#[inline]
fn push_mode(buf: &mut [Mode; MAX_MODES], len: &mut usize, mode: Mode) -> Result<(), LayoutAlgebraError> {
    *buf.get_mut(*len).ok_or(LayoutAlgebraError::TooManyModes)? = mode;
    *len += 1;
    Ok(())
}

/// Coalesces a raw mode slice in place (dropping size-1 modes and fusing contiguous `s_i * d_i ==
/// d_{i+1}` modes), returning `(modes, rank)`.
fn coalesce_slice(modes: &[Mode]) -> ([Mode; MAX_MODES], u8) {
    let mut out = [Mode::UNIT; MAX_MODES];
    let mut len = 0u8;

    for &m in modes {
        if m.shape == 0 {
            let [first, ..] = &mut out;
            *first = m;
            return (out, 1);
        }
        if m.shape == 1 {
            continue;
        }
        if let Some(prev) = out.get_mut(..usize::from(len)).and_then(|prefix| prefix.last_mut()) {
            if prev.shape.checked_mul(prev.stride) == Some(m.stride) {
                if let Some(merged_shape) = prev.shape.checked_mul(m.shape) {
                    prev.shape = merged_shape;
                    continue;
                }
            }
        }
        if let Some(slot) = out.get_mut(usize::from(len)) {
            *slot = m;
            len += 1;
        }
    }
    (out, len.max(1))
}

// Slice::get and get_mut are not const on the bootstrap toolchain.
#[inline]
pub(crate) const fn const_get<T>(slice: &[T], index: usize) -> Option<&T> {
    match slice.split_at_checked(index) {
        Some((_, [item, ..])) => Some(item),
        Some((_, [])) | None => None,
    }
}

#[inline]
const fn const_get_mut<T>(slice: &mut [T], index: usize) -> Option<&mut T> {
    match slice.split_at_mut_checked(index) {
        Some((_, [item, ..])) => Some(item),
        Some((_, [])) | None => None,
    }
}

/// Evaluates the worst shared-memory bank conflict for a single warp transaction across `count`
/// linear element offsets in `offsets[..count]` (same-word broadcasts do not conflict).
const fn check_bank_transaction_offsets(
    offsets: &[usize; 64],
    count: usize,
    elem_bytes: u32,
    cfg: BankConfig,
) -> Result<(u32, u32), BankConflict> {
    // The caller checks nonzero bank geometry and bounds each offset by u32.
    let banks = u64_from_u32(cfg.banks);
    let word_bytes = u64_from_u32(cfg.word_bytes);
    let elem_bytes = u64_from_u32(elem_bytes);
    let Some((mut lanes, _)) = offsets.split_at_checked(count) else {
        return Err(BankConflict::INVALID);
    };
    let mut worst_way = 1u32;
    let mut worst_bank = 0u32;
    let mut worst_first = 0usize;
    let mut words = [0u64; 64];
    let mut counts = [0u32; 64];
    let mut used = 0usize;

    while let Some((&offset, rest)) = lanes.split_first() {
        lanes = rest;
        let word = u64_from_usize(offset) * elem_bytes / word_bytes;
        // The remainder is strictly smaller than the u32 bank count.
        let bank_index = word % banks;
        let [a, b, c, d, 0, 0, 0, 0] = bank_index.to_le_bytes() else {
            return Err(BankConflict::INVALID);
        };
        let bank = u32::from_le_bytes([a, b, c, d]);
        let Some((previous, [slot, ..])) = words.split_at_mut_checked(used) else {
            return Err(BankConflict::INVALID);
        };
        let mut way = 1u32;
        let mut duplicate = false;
        let mut first = used;
        // For small bank sets a first hit needs no scan. Larger sets count
        // previous distinct words in the same bank without a bank-sized table.
        let mut seen: &[u64] = previous;
        let bank_count = if banks <= 64 {
            let Some(count) = const_get_mut(&mut counts, usize_from_u32(bank)) else {
                return Err(BankConflict::INVALID);
            };
            way = *count + 1;
            if way == 1 {
                seen = &[];
            }
            Some(count)
        } else {
            None
        };
        while let Some((&old, rest)) = seen.split_first() {
            if old == word {
                duplicate = true;
                break;
            }
            if banks > 64 && old % banks == bank_index {
                if way == 1 {
                    first = used - seen.len();
                }
                way += 1;
            }
            seen = rest;
        }
        if duplicate {
            continue;
        }
        *slot = word;
        used += 1;
        if let Some(count) = bank_count {
            *count = way;
        }
        // Large bank sets break ties by the first lane to touch a bank.
        if way > worst_way || (banks > 64 && way == worst_way && first < worst_first) {
            worst_way = way;
            worst_bank = bank;
            worst_first = first;
        }
    }
    Ok((worst_way, worst_bank))
}

impl CuteLayout {
    /// Contiguous row-major `rows × cols` 2D layout (`(rows : cols, cols : 1)`).
    #[inline]
    pub const fn row_major(rows: u32, cols: u32) -> Self {
        Self::strided_2d(rows, cols, cols, 1)
    }

    /// Contiguous column-major `rows × cols` 2D layout (`(rows : 1, cols : rows)`).
    #[inline]
    pub const fn col_major(rows: u32, cols: u32) -> Self {
        Self::strided_2d(rows, cols, 1, rows)
    }

    /// General 2D strided layout `(rows : row_stride, cols : col_stride)`.
    #[inline]
    pub const fn strided_2d(rows: u32, cols: u32, row_stride: u32, col_stride: u32) -> Self {
        let mut modes = [Mode::UNIT; MAX_MODES];
        let [row, col, ..] = &mut modes;
        *row = Mode { shape: rows, stride: row_stride };
        *col = Mode { shape: cols, stride: col_stride };
        Self { modes, rank: 2, swizzle: Swizzle::NONE, group_split: 1 }
    }

    /// Constructs a validated [`CuteLayout`] from `modes` (0..=[`MAX_MODES`]).
    ///
    /// Rejects zero-shaped modes, `modes.len() > MAX_MODES`, and `u32` size/cosize overflow.
    pub fn new(modes: &[Mode]) -> Result<Self, LayoutAlgebraError> {
        let mut arr = [Mode::UNIT; MAX_MODES];
        arr.get_mut(..modes.len()).ok_or(LayoutAlgebraError::TooManyModes)?.copy_from_slice(modes);
        let Ok(rank) = u8::try_from(modes.len()) else {
            return Err(LayoutAlgebraError::TooManyModes);
        };
        let layout = Self { modes: arr, rank, swizzle: Swizzle::NONE, group_split: 0 };
        if layout.checked_span_elems().ok_or(LayoutAlgebraError::Overflow)? == 0 {
            return Err(LayoutAlgebraError::ZeroShape);
        }
        Ok(layout)
    }

    /// Returns a copy of this layout with `swizzle` attached.
    #[inline]
    pub const fn with_swizzle(mut self, swizzle: Swizzle) -> Self {
        self.swizzle = swizzle;
        self
    }

    /// Returns a copy of this layout with hierarchical 2-group boundary `group_split`.
    #[inline]
    pub const fn with_group_split(mut self, group_split: u8) -> Result<Self, LayoutAlgebraError> {
        if group_split > self.rank {
            return Err(LayoutAlgebraError::IncompatibleTarget);
        }
        self.group_split = group_split;
        Ok(self)
    }

    /// Active prefix of the modes array.
    #[inline]
    pub fn active_modes(&self) -> &[Mode] {
        self.modes.get(..usize::from(self.rank)).unwrap_or(&self.modes)
    }

    /// Total number of logical coordinates in the domain (`prod_i shape_i`; `1` for rank 0, `0`
    /// if any mode has shape `0`).
    #[inline]
    pub const fn size(&self) -> u32 {
        self.group_extent(0, usize_from_u8(self.rank))
    }

    /// Codomain extent (`1 + sum_i (shape_i - 1) * stride_i`, or `0` if empty).
    #[inline]
    pub const fn cosize(&self) -> u32 {
        let len = usize_from_u8(self.rank);
        let mut max_off = 0u32;
        let mut i = 0usize;
        while i < len {
            let Some(m) = const_get(&self.modes, i) else { break };
            if m.shape == 0 {
                return 0;
            }
            max_off = max_off.saturating_add((m.shape - 1).saturating_mul(m.stride));
            i += 1;
        }
        max_off.saturating_add(1)
    }

    /// Backing length including swizzle padding, or `usize::MAX` for an unrepresentable layout.
    #[inline]
    pub const fn span_elems(&self) -> usize {
        match self.checked_span_elems() {
            Some(span) => span,
            None => usize::MAX,
        }
    }

    // Public fields and infallible 2D constructors bypass new(). Saturated size/cosize
    // cannot establish either complete iteration or sufficient backing storage.
    pub(crate) const fn checked_span_elems(&self) -> Option<usize> {
        let rank = usize_from_u8(self.rank);
        if rank > MAX_MODES || self.group_split > self.rank {
            return None;
        }
        let mut count = 1u32;
        let mut extent = 1u32;
        let mut i = 0;
        while i < rank {
            let Some(mode) = const_get(&self.modes, i) else { return None };
            if mode.shape == 0 {
                return Some(0);
            }
            let Some(next) = count.checked_mul(mode.shape) else {
                return None;
            };
            count = next;
            let Some(delta) = (mode.shape - 1).checked_mul(mode.stride) else {
                return None;
            };
            let Some(end) = extent.checked_add(delta) else {
                return None;
            };
            extent = end;
            i += 1;
        }
        let base_span = usize_from_u32(extent);
        if self.swizzle.is_none() {
            return Some(base_span);
        }
        let width = u32_from_u8(self.swizzle.base) + u32_from_u8(self.swizzle.bits);
        if width < usize::BITS {
            let block = 1usize << width;
            let blocks = base_span / block + if base_span % block == 0 { 0 } else { 1 };
            blocks.checked_mul(block)
        } else {
            // XOR with right-shifted bits cannot raise the highest occupied bit.
            base_span.checked_next_power_of_two()
        }
    }

    /// Returns `(split, rank)` when this layout has a 2D or 2-group hierarchical partition.
    #[inline]
    const fn split_2d(&self) -> Option<(usize, usize)> {
        let rank = usize_from_u8(self.rank);
        if rank > MAX_MODES || self.group_split > self.rank {
            return None;
        }
        let split = usize_from_u8(self.group_split);
        if split > 0 && split < rank {
            Some((split, rank))
        } else if rank == 2 {
            Some((1, 2))
        } else {
            None
        }
    }

    #[inline]
    const fn group_extent(&self, start: usize, end: usize) -> u32 {
        let mut prod = 1u32;
        let mut i = start;
        while i < end {
            let Some(mode) = const_get(&self.modes, i) else { break };
            let s = mode.shape;
            if s == 0 {
                return 0;
            }
            prod = prod.saturating_mul(s);
            i += 1;
        }
        prod
    }

    #[inline]
    const fn eval_group_linear(&self, start: usize, end: usize, coord: u32) -> Option<usize> {
        let mut rem = coord;
        let mut acc = 0usize;
        let mut i = start;
        while i < end {
            let Some(m) = const_get(&self.modes, i) else { return None };
            if m.shape == 0 {
                return None;
            }
            let c = rem % m.shape;
            rem /= m.shape;
            let Some(term) = m.term(c) else {
                return None;
            };
            let Some(next) = acc.checked_add(term) else {
                return None;
            };
            acc = next;
            i += 1;
        }
        if rem != 0 {
            return None;
        }
        Some(acc)
    }

    /// Logical row count for a 2D, 2-group hierarchical, or 1D (`1 × cols`) layout (`0` otherwise).
    #[inline]
    pub const fn rows(&self) -> u32 {
        if let Some((split, _rank)) = self.split_2d() {
            self.group_extent(0, split)
        } else if self.rank == 1 {
            if self.cols() == 0 { 0 } else { 1 }
        } else {
            0
        }
    }

    /// Logical column count for a 2D, 2-group hierarchical, or 1D (`1 × cols`) layout (`0` otherwise).
    #[inline]
    pub const fn cols(&self) -> u32 {
        if let Some((split, rank)) = self.split_2d() {
            self.group_extent(split, rank)
        } else if self.rank == 1 {
            let [first, ..] = &self.modes;
            first.shape
        } else {
            0
        }
    }

    /// Computes the bounds-checked, swizzled linear element offset for 2D coordinate `(r, c)`.
    ///
    /// Works on rank-2 layouts, 2-group hierarchical layouts (`group_split` partitioning row and
    /// column modes), and 1D layouts (as `1 × cols`).
    #[inline]
    pub const fn offset(&self, r: u32, c: u32) -> Option<usize> {
        let linear = if let Some((split, rank)) = self.split_2d() {
            let Some(ro) = self.eval_group_linear(0, split, r) else {
                return None;
            };
            let Some(co) = self.eval_group_linear(split, rank, c) else {
                return None;
            };
            let Some(sum) = ro.checked_add(co) else {
                return None;
            };
            sum
        } else if self.rank == 1 {
            if r != 0 {
                return None;
            }
            let Some(co) = self.eval_group_linear(0, 1, c) else {
                return None;
            };
            co
        } else {
            return None;
        };
        Some(self.swizzle.apply(linear))
    }

    const fn eval_nd_buf(&self, coords: &[u32; MAX_MODES], rank: usize) -> Option<usize> {
        let mut acc = 0usize;
        let mut i = 0usize;
        while i < rank {
            let Some(&c) = const_get(coords, i) else { return None };
            let Some(m) = const_get(&self.modes, i) else { return None };
            if c >= m.shape {
                return None;
            }
            let Some(term) = m.term(c) else {
                return None;
            };
            let Some(next) = acc.checked_add(term) else {
                return None;
            };
            acc = next;
            i += 1;
        }
        Some(self.swizzle.apply(acc))
    }

    /// Decomposes 1D co-lexicographical coordinate `idx` (`0 <= idx < self.size()`) into
    /// per-mode coordinates written to `out[..rank]`, returning `Some(rank)`.
    pub fn idx2crd(&self, idx: u32, out: &mut [u32]) -> Option<usize> {
        let rank = usize::from(self.rank);
        if idx >= self.size() {
            return None;
        }
        let mut rem = idx;
        for (dst, &m) in out.get_mut(..rank)?.iter_mut().zip(self.modes.get(..rank)?) {
            *dst = rem % m.shape;
            rem /= m.shape;
        }
        Some(rank)
    }

    /// Evaluates the unswizzled affine offset for 1D co-lexicographical index `idx`.
    fn eval_1d_linear(&self, idx: u32) -> Option<usize> {
        let rank = usize::from(self.rank);
        if idx >= self.size() {
            return None;
        }
        let mut rem = idx;
        let mut acc = 0usize;
        for &m in self.modes.get(..rank)? {
            let c = rem % m.shape;
            rem /= m.shape;
            let term = m.term(c)?;
            acc = acc.checked_add(term)?;
        }
        Some(acc)
    }

    /// Evaluates the swizzled linear element offset for 1D co-lexicographical index `idx`.
    #[inline]
    pub fn eval_1d(&self, idx: u32) -> Option<usize> {
        let linear = self.eval_1d_linear(idx)?;
        Some(self.swizzle.apply(linear))
    }

    /// Evaluates the swizzled linear element offset for N-D coordinates `coords` (`coords.len() ==
    /// self.rank`).
    pub fn eval_nd(&self, coords: &[u32]) -> Option<usize> {
        let rank = usize::from(self.rank);
        if coords.len() != rank {
            return None;
        }
        let mut acc = 0usize;
        for (&c, &m) in coords.iter().zip(self.modes.get(..rank)?) {
            if c >= m.shape {
                return None;
            }
            let term = m.term(c)?;
            acc = acc.checked_add(term)?;
        }
        Some(self.swizzle.apply(acc))
    }

    /// CuTe `coalesce`: drops unit modes (`shape == 1`) and fuses adjacent contiguous modes
    /// (`s_i * d_i == d_{i+1}`) while preserving `eval_1d(i)` identically for all `i in 0..size()`.
    pub fn coalesce(&self) -> CuteLayout {
        let (modes, rank) = coalesce_slice(self.active_modes());
        CuteLayout { modes, rank, swizzle: self.swizzle, group_split: 0 }
    }

    /// CuTe functional composition `A ∘ B` satisfying `(A ∘ B)(c) == A(B(c))` for every `c` in
    /// `B`'s domain whose image lies in `A`.
    ///
    /// Performs exact mode splitting across `A`'s mode boundaries and cleanly refuses straddling,
    /// non-divisible, carry-violating, or inner-swizzled compositions with
    /// [`LayoutAlgebraError::NonDivisibleComposition`].
    pub fn compose(&self, rhs: &CuteLayout) -> Result<CuteLayout, LayoutAlgebraError> {
        if !rhs.swizzle.is_none() {
            return Err(LayoutAlgebraError::NonDivisibleComposition);
        }
        if self.size() == 0 || rhs.size() == 0 {
            return Err(LayoutAlgebraError::ZeroShape);
        }

        self.checked_span_elems().ok_or(LayoutAlgebraError::Overflow)?;
        rhs.checked_span_elems().ok_or(LayoutAlgebraError::Overflow)?;
        let a = self.coalesce();
        let a_modes = a.active_modes();
        let (last_mode, lower_modes) = a_modes.split_last().ok_or(LayoutAlgebraError::ZeroShape)?;
        let b_modes = rhs.active_modes();

        if b_modes.is_empty() {
            return Ok(CuteLayout {
                modes: [Mode::UNIT; MAX_MODES],
                rank: 0,
                swizzle: self.swizzle,
                group_split: 0,
            });
        }

        let mut out = [Mode::UNIT; MAX_MODES];
        let mut out_len = 0usize;

        // 1. Exact single-mode composition for every mode `B_j = (sb : db)` of `rhs`.
        for &bm in b_modes {
            if bm.shape == 0 {
                return Err(LayoutAlgebraError::ZeroShape);
            }
            if bm.shape == 1 {
                push_mode(&mut out, &mut out_len, Mode::UNIT)?;
                continue;
            }
            if bm.stride == 0 {
                push_mode(&mut out, &mut out_len, Mode { shape: bm.shape, stride: 0 })?;
                continue;
            }

            let mut rem_s = bm.shape;
            let mut rem_d = bm.stride;

            for &am in lower_modes {
                if rem_s == 1 {
                    break;
                }
                let sa = am.shape;
                let da = am.stride;
                if rem_d >= sa {
                    if rem_d % sa != 0 {
                        return Err(LayoutAlgebraError::NonDivisibleComposition);
                    }
                    rem_d /= sa;
                } else {
                    let max_step = u64::from(rem_s - 1) * u64::from(rem_d);
                    let out_stride = da.checked_mul(rem_d).ok_or(LayoutAlgebraError::Overflow)?;
                    if max_step < u64::from(sa) {
                        push_mode(&mut out, &mut out_len, Mode { shape: rem_s, stride: out_stride })?;
                        rem_s = 1;
                        break;
                    }
                    if sa % rem_d != 0 {
                        return Err(LayoutAlgebraError::NonDivisibleComposition);
                    }
                    let avail = sa / rem_d;
                    if rem_s % avail != 0 {
                        return Err(LayoutAlgebraError::NonDivisibleComposition);
                    }
                    push_mode(&mut out, &mut out_len, Mode { shape: avail, stride: out_stride })?;
                    rem_s /= avail;
                    rem_d = 1;
                }
            }

            if rem_s > 1 {
                let da_last = last_mode.stride;
                let out_stride = da_last.checked_mul(rem_d).ok_or(LayoutAlgebraError::Overflow)?;
                push_mode(&mut out, &mut out_len, Mode { shape: rem_s, stride: out_stride })?;
            }
        }

        // 2. Multi-mode carry-freedom check across every internal mode boundary `P_i = prod_{k<i} sa_k`
        //    of coalesced `A`, guaranteeing `A(sum_j c_j * db_j) == sum_j (A ∘ B_j)(c_j)`.
        if b_modes.len() > 1 && !lower_modes.is_empty() {
            let mut boundary = 1u64;
            for &am in lower_modes {
                boundary = boundary.checked_mul(u64::from(am.shape)).ok_or(LayoutAlgebraError::Overflow)?;
                let mut lower_sum = 0u64;
                for &bm in b_modes {
                    if bm.shape <= 1 || bm.stride == 0 {
                        continue;
                    }
                    let db = u64::from(bm.stride);
                    if db % boundary == 0 {
                        continue;
                    }
                    let span = u64::from(bm.shape - 1).checked_mul(db).ok_or(LayoutAlgebraError::Overflow)?;
                    let l_max = if span < boundary {
                        span
                    } else {
                        if boundary % db != 0 {
                            return Err(LayoutAlgebraError::NonDivisibleComposition);
                        }
                        boundary - db
                    };
                    lower_sum = lower_sum.checked_add(l_max).ok_or(LayoutAlgebraError::Overflow)?;
                    if lower_sum >= boundary {
                        return Err(LayoutAlgebraError::NonDivisibleComposition);
                    }
                }
            }
        }

        // Validate resulting total size and cosize fit in `u32`.
        let mut res = CuteLayout::new(out.get(..out_len).ok_or(LayoutAlgebraError::TooManyModes)?)?;
        res.swizzle = self.swizzle;
        Ok(res)
    }

    /// CuTe `complement(self, cotarget)`: sorts non-broadcast modes by ascending stride and fills
    /// every stride gap plus the outer tail up to `cotarget` so `(self, complement)` covers
    /// `[0..cotarget)` cleanly.
    pub fn complement(&self, cotarget: u32) -> Result<CuteLayout, LayoutAlgebraError> {
        if cotarget == 0 {
            return Err(LayoutAlgebraError::ZeroShape);
        }
        if !self.swizzle.is_none() {
            return Err(LayoutAlgebraError::NonDivisibleComposition);
        }

        self.checked_span_elems().ok_or(LayoutAlgebraError::Overflow)?;
        let mut active = [Mode::UNIT; MAX_MODES];
        let mut active_len = 0usize;
        for &m in self.active_modes() {
            if m.shape == 0 {
                return Err(LayoutAlgebraError::ZeroShape);
            }
            if m.shape > 1 && m.stride > 0 {
                push_mode(&mut active, &mut active_len, m)?;
            }
        }

        let active = active.get_mut(..active_len).ok_or(LayoutAlgebraError::TooManyModes)?;
        active.sort_unstable_by_key(|mode| mode.stride);

        let mut out = [Mode::UNIT; MAX_MODES];
        let mut out_len = 0usize;
        let mut curr_stride = 1u64;

        for &m in active.iter() {
            let d = u64::from(m.stride);
            if d < curr_stride {
                return Err(LayoutAlgebraError::NonInjective);
            }
            if d % curr_stride != 0 {
                return Err(LayoutAlgebraError::NonDivisibleComposition);
            }
            let gap = d / curr_stride;
            if gap > 1 {
                push_mode(&mut out, &mut out_len, Mode::from_wide(gap, curr_stride)?)?;
            }
            curr_stride = d.checked_mul(u64::from(m.shape)).ok_or(LayoutAlgebraError::Overflow)?;
        }

        let target = u64::from(cotarget);
        if curr_stride < target {
            let tail = target / curr_stride + u64::from(target % curr_stride != 0);
            push_mode(&mut out, &mut out_len, Mode::from_wide(tail, curr_stride)?)?;
        }

        if out_len == 0 {
            return Ok(CuteLayout::default());
        }

        let raw = CuteLayout::new(out.get(..out_len).ok_or(LayoutAlgebraError::TooManyModes)?)?;
        Ok(raw.coalesce())
    }

    /// CuTe `logical_divide(A, B) = (A ∘ B, A ∘ complement(B, size(A)))`, partitioning `self`
    /// into `(intra_tile_layout, inter_tile_layout)`.
    pub fn logical_divide(&self, tiler: &CuteLayout) -> Result<(CuteLayout, CuteLayout), LayoutAlgebraError> {
        let total = self.size();
        if total == 0 {
            return Err(LayoutAlgebraError::ZeroShape);
        }
        let comp = tiler.complement(total)?;
        let tile = self.compose(tiler)?;
        let rest = self.compose(&comp)?;
        Ok((tile, rest))
    }

    /// CuTe `right_inverse(A)`: produces the largest layout `R` such that `A(R(k)) == k` for every
    /// `k in 0..R.size()`.
    pub fn right_inverse(&self) -> Result<CuteLayout, LayoutAlgebraError> {
        if !self.swizzle.is_none() {
            return Err(LayoutAlgebraError::NonDivisibleComposition);
        }
        if self.size() == 0 {
            return Err(LayoutAlgebraError::ZeroShape);
        }

        // Collect `(shape, stride, pre_stride)` where `pre_stride = prod_{j < i} s_j`.
        self.checked_span_elems().ok_or(LayoutAlgebraError::Overflow)?;
        let mut items = [(0u32, 0u32, 0u32); MAX_MODES];
        let mut count = 0usize;
        let mut pre = 1u32;
        for &m in self.active_modes() {
            if m.shape == 0 {
                return Err(LayoutAlgebraError::ZeroShape);
            }
            if m.shape > 1 && m.stride > 0 {
                *items.get_mut(count).ok_or(LayoutAlgebraError::TooManyModes)? =
                    (m.shape, m.stride, pre);
                count += 1;
            }
            pre = pre.checked_mul(m.shape).ok_or(LayoutAlgebraError::Overflow)?;
        }

        let items = items.get_mut(..count).ok_or(LayoutAlgebraError::TooManyModes)?;
        // Prefix strides increase in input order, preserving equal-stride order.
        items.sort_unstable_by_key(|&(_, stride, prefix)| (stride, prefix));

        let mut out = [Mode::UNIT; MAX_MODES];
        let mut out_len = 0usize;
        let mut curr_offset = 1u64;

        for &(s, d, r) in items.iter() {
            let d64 = u64::from(d);
            if d64 < curr_offset {
                continue;
            }
            if d64 > curr_offset {
                break;
            }
            push_mode(&mut out, &mut out_len, Mode { shape: s, stride: r })?;
            curr_offset = curr_offset.checked_mul(u64::from(s)).ok_or(LayoutAlgebraError::Overflow)?;
        }

        if out_len == 0 {
            return Ok(CuteLayout::default());
        }
        let raw = CuteLayout::new(out.get(..out_len).ok_or(LayoutAlgebraError::TooManyModes)?)?;
        Ok(raw.coalesce())
    }

    /// CuTe `left_inverse(A)`: produces layout `L` such that `L(A(i)) == i` for every
    /// `i in 0..A.size()`.
    ///
    /// Returns [`LayoutAlgebraError::NonInjective`] if `self` has broadcast or overlapping modes.
    pub fn left_inverse(&self) -> Result<CuteLayout, LayoutAlgebraError> {
        if !self.swizzle.is_none() {
            return Err(LayoutAlgebraError::NonDivisibleComposition);
        }
        if self.size() == 0 {
            return Err(LayoutAlgebraError::ZeroShape);
        }

        self.checked_span_elems().ok_or(LayoutAlgebraError::Overflow)?;
        let mut items = [(0u32, 0u32, 0u32); MAX_MODES];
        let mut count = 0usize;
        let mut pre = 1u32;
        for &m in self.active_modes() {
            if m.shape == 0 {
                return Err(LayoutAlgebraError::ZeroShape);
            }
            if m.shape > 1 {
                if m.stride == 0 {
                    return Err(LayoutAlgebraError::NonInjective);
                }
                *items.get_mut(count).ok_or(LayoutAlgebraError::TooManyModes)? =
                    (m.shape, m.stride, pre);
                count += 1;
            }
            pre = pre.checked_mul(m.shape).ok_or(LayoutAlgebraError::Overflow)?;
        }

        if count == 0 {
            return Ok(CuteLayout::default());
        }

        let items = items.get_mut(..count).ok_or(LayoutAlgebraError::TooManyModes)?;
        // Prefix strides increase in input order, preserving equal-stride order.
        items.sort_unstable_by_key(|&(_, stride, prefix)| (stride, prefix));

        let mut out = [Mode::UNIT; MAX_MODES];
        let mut out_len = 0usize;
        let mut curr_offset = 1u64;

        for &(s, d, r) in items.iter() {
            let d64 = u64::from(d);
            if d64 < curr_offset {
                return Err(LayoutAlgebraError::NonInjective);
            }
            if d64 % curr_offset != 0 {
                return Err(LayoutAlgebraError::NonDivisibleComposition);
            }
            let gap = d64 / curr_offset;
            if gap > 1 {
                push_mode(&mut out, &mut out_len, Mode::from_wide(gap, 0)?)?;
            }
            push_mode(&mut out, &mut out_len, Mode { shape: s, stride: r })?;
            curr_offset = d64.checked_mul(u64::from(s)).ok_or(LayoutAlgebraError::Overflow)?;
        }

        let raw = CuteLayout::new(out.get(..out_len).ok_or(LayoutAlgebraError::TooManyModes)?)?;
        Ok(raw.coalesce())
    }

    /// Logical 2D transpose: swaps the two modes of a rank-2 layout, or swaps the two mode groups
    /// `[0..group_split)` and `[group_split..rank)` of a 2-group hierarchical layout (such as an
    /// SME2 ZA tile).
    pub const fn transpose_2d(&self) -> Result<CuteLayout, LayoutAlgebraError> {
        let rank = usize_from_u8(self.rank);
        if rank > MAX_MODES {
            return Err(LayoutAlgebraError::TooManyModes);
        }
        if self.group_split > self.rank {
            return Err(LayoutAlgebraError::IncompatibleTarget);
        }
        let split = if rank == 2 { 1 } else { usize_from_u8(self.group_split) };
        if split > 0 && split < rank {
            let mut modes = [Mode::UNIT; MAX_MODES];
            let right_len = rank - split;
            let mut i = 0usize;
            while i < rank {
                let src = if i < right_len { split + i } else { i - right_len };
                let Some(mode) = const_get(&self.modes, src) else {
                    return Err(LayoutAlgebraError::TooManyModes);
                };
                let Some(dst) = const_get_mut(&mut modes, i) else {
                    return Err(LayoutAlgebraError::TooManyModes);
                };
                *dst = *mode;
                i += 1;
            }
            return Ok(CuteLayout {
                modes,
                rank: self.rank,
                swizzle: self.swizzle,
                group_split: if rank == 2 { self.group_split } else { self.rank - self.group_split },
            });
        }
        Err(LayoutAlgebraError::IncompatibleTarget)
    }

    /// CPU SIMD AoSoA (Array of Structures of Arrays) blocked layout for `count` entities,
    /// `fields` fields per entity, and `simd_width` vector lanes (e.g. 4 for NEON f32, 8 for
    /// AVX2, 16 for AVX-512 / SVE).
    ///
    /// Mode order: `(simd_width : 1, fields : simd_width, blocks : fields * simd_width)` where
    /// `blocks = ceil(count / simd_width)`. Consecutive lanes of the same field are stride-1
    /// contiguous for single-instruction vector loads/stores.
    pub fn aosoa(count: u32, fields: u32, simd_width: u32) -> Result<Self, LayoutAlgebraError> {
        if count == 0 || fields == 0 || simd_width == 0 {
            return Err(LayoutAlgebraError::ZeroShape);
        }
        let blocks = crate::ceil_div(count, simd_width);
        let block_stride = fields.checked_mul(simd_width).ok_or(LayoutAlgebraError::Overflow)?;
        let mut layout = Self::new(&[
            Mode { shape: simd_width, stride: 1 },
            Mode { shape: fields, stride: simd_width },
            Mode { shape: blocks, stride: block_stride },
        ])?;
        layout.group_split = 2;
        Ok(layout)
    }

    /// Arm SME2 ZA hierarchical tile layout partitioning a `tile_m × tile_n` matrix into
    /// `(tile_m / sub_m) × (tile_n / sub_n)` contiguous `sub_m × sub_n` ZA sub-tiles.
    ///
    /// Mode order (`group_split = 2`, separating M-modes from N-modes):
    /// `((sub_m : sub_n, outer_m : outer_n * sub_m * sub_n), (sub_n : 1, outer_n : sub_m * sub_n))`.
    /// Each ZA sub-tile is contiguous in memory with stride-1 horizontal `MOVA` slices, and
    /// [`Self::transpose_2d`] cleanly swaps the M and N mode groups.
    pub fn sme2_za_tile(
        tile_m: u32,
        tile_n: u32,
        sub_m: u32,
        sub_n: u32,
    ) -> Result<Self, LayoutAlgebraError> {
        if tile_m == 0 || tile_n == 0 || sub_m == 0 || sub_n == 0 {
            return Err(LayoutAlgebraError::ZeroShape);
        }
        if tile_m % sub_m != 0 || tile_n % sub_n != 0 {
            return Err(LayoutAlgebraError::IncompatibleTarget);
        }
        let outer_m = tile_m / sub_m;
        let outer_n = tile_n / sub_n;
        let sub_elems = sub_m.checked_mul(sub_n).ok_or(LayoutAlgebraError::Overflow)?;
        let outer_m_stride = outer_n.checked_mul(sub_elems).ok_or(LayoutAlgebraError::Overflow)?;
        let mut layout = Self::new(&[
            Mode { shape: sub_m, stride: sub_n },
            Mode { shape: outer_m, stride: outer_m_stride },
            Mode { shape: sub_n, stride: 1 },
            Mode { shape: outer_n, stride: sub_elems },
        ])?;
        layout.group_split = 2;
        Ok(layout)
    }

    const fn check_2d_axis(
        &self,
        elem_bytes: u32,
        axis: AccessAxis,
        cfg: BankConfig,
    ) -> Result<ConflictFreeProof, BankConflict> {
        let rows = self.rows();
        let cols = self.cols();
        if rows == 0 || cols == 0 {
            return Ok(ConflictFreeProof { _private: () });
        }
        let (outer_dim, inner_dim) = match axis {
            AccessAxis::Row => (rows, cols),
            AccessAxis::Col => (cols, rows),
        };
        let lanes = if cfg.warp_lanes < 64 { cfg.warp_lanes } else { 64 };
        let mut offsets = [0usize; 64];
        let mut worst_way = 1u32;
        let mut worst_bank = 0u32;

        let mut outer = 0u32;
        while outer < outer_dim {
            let mut inner_start = 0u32;
            while inner_start < inner_dim {
                let remaining = inner_dim - inner_start;
                let count = if remaining < lanes { remaining } else { lanes };
                let mut filled = 0usize;
                let mut lane = 0u32;
                while lane < count {
                    let (r, c) = match axis {
                        AccessAxis::Row => (outer, inner_start + lane),
                        AccessAxis::Col => (inner_start + lane, outer),
                    };
                    let Some(off) = self.offset(r, c) else {
                        return Err(BankConflict::INVALID);
                    };
                    let Some(slot) = const_get_mut(&mut offsets, filled) else {
                        return Err(BankConflict::INVALID);
                    };
                    *slot = off;
                    filled += 1;
                    lane += 1;
                }
                let (way, bank) = match check_bank_transaction_offsets(&offsets, filled, elem_bytes, cfg) {
                    Ok(result) => result,
                    Err(err) => return Err(err),
                };
                if way > worst_way {
                    worst_way = way;
                    worst_bank = bank;
                }
                inner_start = inner_start.saturating_add(lanes);
            }
            outer += 1;
        }

        if worst_way > 1 {
            Err(BankConflict { access_axis: axis, worst_way, bank: worst_bank })
        } else {
            Ok(ConflictFreeProof { _private: () })
        }
    }

    /// Statically verifies that warp/wavefront accesses across this [`CuteLayout`] are 1-way
    /// shared-memory bank-conflict-free under `cfg`.
    ///
    /// - For 2D and 2-group hierarchical layouts, checks both [`AccessAxis::Row`] and
    ///   [`AccessAxis::Col`].
    /// - For targets without banked SRAM (`cfg.banks <= 1`, e.g. CPU L1 cache), returns
    ///   `Ok(ConflictFreeProof)` immediately.
    pub const fn check_bank_conflicts(
        &self,
        elem_bytes: u32,
        cfg: BankConfig,
    ) -> Result<ConflictFreeProof, BankConflict> {
        if self.checked_span_elems().is_none() || elem_bytes == 0 {
            return Err(BankConflict::INVALID);
        }
        if self.size() == 0 || cfg.banks <= 1 {
            return Ok(ConflictFreeProof { _private: () });
        }
        if cfg.word_bytes == 0 || cfg.warp_lanes == 0 || cfg.warp_lanes > 64 {
            return Err(BankConflict::INVALID);
        }
        if cfg.warp_lanes == 1 {
            return Ok(ConflictFreeProof { _private: () });
        }
        // A first-word check covers packed subwords or whole-word lanes (each
        // subsequent word shifts every bank equally). Straddling lanes can
        // touch different numbers of banks and require a different proof.
        if elem_bytes % cfg.word_bytes != 0 && cfg.word_bytes % elem_bytes != 0 {
            return Err(BankConflict::INVALID);
        }

        if self.split_2d().is_some() {
            if let Err(conflict) = self.check_2d_axis(elem_bytes, AccessAxis::Row, cfg) {
                return Err(conflict);
            }
            return self.check_2d_axis(elem_bytes, AccessAxis::Col, cfg);
        }

        // checked_span_elems already bounded the rank by MAX_MODES.
        let rank = usize_from_u8(self.rank);
        if rank == 1 {
            return self.check_2d_axis(elem_bytes, AccessAxis::Row, cfg);
        }

        // General N-D check: verify warp transactions along each non-trivial mode axis.
        let lanes = if cfg.warp_lanes < 64 { cfg.warp_lanes } else { 64 };
        let mut offsets = [0usize; 64];
        let mut coords = [0u32; MAX_MODES];
        let total_size = self.size();

        let mut axis_idx = 0usize;
        while axis_idx < rank {
            let Some(axis) = const_get(&self.modes, axis_idx) else {
                return Err(BankConflict::INVALID);
            };
            let dim = axis.shape;
            if dim <= 1 {
                axis_idx += 1;
                continue;
            }
            let axis_tag = if axis_idx == 0 { AccessAxis::Col } else { AccessAxis::Row };
            // A high swizzle source bit can change banks beyond the first few warps.
            let outer_total = total_size / dim;

            let mut outer = 0u32;
            while outer < outer_total {
                // Decode `outer` into all coordinates except `axis_idx`.
                let mut rem = outer;
                let mut m_idx = 0usize;
                while m_idx < rank {
                    if m_idx != axis_idx {
                        let Some(mode) = const_get(&self.modes, m_idx) else {
                            return Err(BankConflict::INVALID);
                        };
                        let Some(coord) = const_get_mut(&mut coords, m_idx) else {
                            return Err(BankConflict::INVALID);
                        };
                        *coord = rem % mode.shape;
                        rem /= mode.shape;
                    }
                    m_idx += 1;
                }

                let mut start = 0u32;
                while start < dim {
                    let remaining = dim - start;
                    let count = if remaining < lanes { remaining } else { lanes };
                    let mut lane = 0u32;
                    while lane < count {
                        let Some(coord) = const_get_mut(&mut coords, axis_idx) else {
                            return Err(BankConflict::INVALID);
                        };
                        *coord = start + lane;
                        let Some(slot) = const_get_mut(&mut offsets, usize_from_u32(lane)) else {
                            return Err(BankConflict::INVALID);
                        };
                        *slot = match self.eval_nd_buf(&coords, rank) {
                            Some(off) => off,
                            None => return Err(BankConflict::INVALID),
                        };
                        lane += 1;
                    }
                    let (way, bank) =
                        match check_bank_transaction_offsets(&offsets, usize_from_u32(count), elem_bytes, cfg) {
                            Ok(result) => result,
                            Err(err) => return Err(err),
                        };
                    if way > 1 {
                        return Err(BankConflict { access_axis: axis_tag, worst_way: way, bank });
                    }
                    start = start.saturating_add(lanes);
                }
                outer += 1;
            }
            axis_idx += 1;
        }

        Ok(ConflictFreeProof { _private: () })
    }
}

/// Thread-Value (TV) partition layout mapping `(thread_id, value_id)` into tile offsets
/// (CuTe `make_tv_layout` semantics).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct TvLayout {
    pub thr: CuteLayout,
    pub val: CuteLayout,
}

impl TvLayout {
    /// Total number of threads in this TV partition (`thr.size()`).
    #[inline]
    pub const fn num_threads(&self) -> u32 {
        self.thr.size()
    }

    /// Number of values owned per thread (`val.size()`).
    #[inline]
    pub const fn vals_per_thread(&self) -> u32 {
        self.val.size()
    }

    /// Constructs a canonical 2D Thread-Value partition of a `(thr_m * val_m) × (thr_n * val_n)`
    /// row-major tile where each thread `(tm, tn)` owns a `val_m × val_n` micro-tile.
    pub fn from_2d_partition(
        thr_m: u32,
        thr_n: u32,
        val_m: u32,
        val_n: u32,
    ) -> Result<Self, LayoutAlgebraError> {
        if thr_m == 0 || thr_n == 0 || val_m == 0 || val_n == 0 {
            return Err(LayoutAlgebraError::ZeroShape);
        }
        let total_n = thr_n.checked_mul(val_n).ok_or(LayoutAlgebraError::Overflow)?;
        let thr_row_stride = val_m.checked_mul(total_n).ok_or(LayoutAlgebraError::Overflow)?;
        let thr = CuteLayout::new(&[
            Mode { shape: thr_m, stride: thr_row_stride },
            Mode { shape: thr_n, stride: val_n },
        ])?;
        let val = CuteLayout::new(&[
            Mode { shape: val_m, stride: total_n },
            Mode { shape: val_n, stride: 1 },
        ])?;
        make_tv_layout(thr, val)
    }

    /// Evaluates the tile element offset owned by thread `tid` at local value index `vid`.
    #[inline]
    pub fn coord_for(&self, tid: u32, vid: u32) -> Option<usize> {
        let t_lin = self.thr.eval_1d_linear(tid)?;
        let v_lin = self.val.eval_1d_linear(vid)?;
        let sum = t_lin.checked_add(v_lin)?;
        let sw = if !self.thr.swizzle.is_none() { self.thr.swizzle } else { self.val.swizzle };
        Some(sw.apply(sum))
    }
}

/// Validates and constructs a [`TvLayout`] pairing a thread layout `thr` and value layout `val`.
pub fn make_tv_layout(thr: CuteLayout, val: CuteLayout) -> Result<TvLayout, LayoutAlgebraError> {
    thr.checked_span_elems().ok_or(LayoutAlgebraError::Overflow)?;
    val.checked_span_elems().ok_or(LayoutAlgebraError::Overflow)?;
    let t_sz = thr.size();
    let v_sz = val.size();
    if t_sz == 0 || v_sz == 0 {
        return Err(LayoutAlgebraError::ZeroShape);
    }
    t_sz.checked_mul(v_sz).ok_or(LayoutAlgebraError::Overflow)?;
    if !thr.swizzle.is_none() && !val.swizzle.is_none() && thr.swizzle != val.swizzle {
        return Err(LayoutAlgebraError::IncompatibleTarget);
    }
    Ok(TvLayout { thr, val })
}

// ===========================================================================
// TileLang 3-Stage Layout Inference (`Strict -> Common -> Free`)
// ===========================================================================

/// Fixed maximum number of tile nodes in a [`LayoutGraph`].
pub const MAX_NODES: usize = 32;

/// Fixed maximum number of constraint edges in a [`LayoutGraph`].
pub const MAX_EDGES: usize = 64;

/// TileLang 3-stage layout constraint priority for one tile node.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum LayoutConstraintKind {
    /// Stage 1: hardware-pinned layout (WGMMA / tcgen05 / MFMA / TMA / SME2 ZA).
    Strict(CuteLayout),
    /// Stage 2: layout derived via monotone propagation from `Strict` or sibling nodes.
    Common,
    /// Stage 3: unconstrained tile synthesized for zero bank conflicts (GPU) or SIMD AoSoA (CPU).
    Free,
}

/// Dataflow edge kind connecting two tiles in a [`LayoutGraph`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum LayoutEdgeKind {
    Copy,
    Elementwise,
    Transpose,
    MatMulA,
    MatMulB,
    MatMulC,
}

/// One tile node in a [`LayoutGraph`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct LayoutNode {
    pub rows: u32,
    pub cols: u32,
    pub elem_bytes: u32,
    pub space: SpaceKind,
    pub constraint: LayoutConstraintKind,
}

/// Directed constraint edge between two nodes in a [`LayoutGraph`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct LayoutEdge {
    pub from: u8,
    pub to: u8,
    pub kind: LayoutEdgeKind,
}

/// Fixed-capacity `#![no_std]` tile layout inference graph (`<= MAX_NODES`, `<= MAX_EDGES`).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct LayoutGraph {
    pub nodes: [Option<LayoutNode>; MAX_NODES],
    pub num_nodes: u8,
    pub edges: [Option<LayoutEdge>; MAX_EDGES],
    pub num_edges: u8,
}

impl Default for LayoutGraph {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl LayoutGraph {
    /// Creates an empty [`LayoutGraph`].
    #[inline]
    pub const fn new() -> Self {
        Self {
            nodes: [None; MAX_NODES],
            num_nodes: 0,
            edges: [None; MAX_EDGES],
            num_edges: 0,
        }
    }

    /// Appends `node` to the graph and returns its dense node index.
    pub fn add_node(&mut self, node: LayoutNode) -> Result<u8, LayoutInferError> {
        let idx = self.num_nodes;
        *self.nodes.get_mut(usize::from(idx)).ok_or(LayoutInferError::TooManyNodes)? = Some(node);
        self.num_nodes += 1;
        Ok(idx)
    }

    /// Appends an edge `from -> to` of `kind` to the graph and returns its edge index.
    pub fn add_edge(&mut self, from: u8, to: u8, kind: LayoutEdgeKind) -> Result<u8, LayoutInferError> {
        if from >= self.num_nodes {
            return Err(LayoutInferError::InvalidNodeIndex(from));
        }
        if to >= self.num_nodes {
            return Err(LayoutInferError::InvalidNodeIndex(to));
        }
        let idx = self.num_edges;
        *self.edges.get_mut(usize::from(idx)).ok_or(LayoutInferError::TooManyEdges)? =
            Some(LayoutEdge { from, to, kind });
        self.num_edges += 1;
        Ok(idx)
    }
}

/// Solved layouts for every node in a [`LayoutGraph`], carrying an unforgeable
/// [`ConflictFreeProof`] certifying every shared-memory tile is bank-conflict-free on the target.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct LayoutSolution {
    pub layouts: [Option<CuteLayout>; MAX_NODES],
    pub num_nodes: u8,
    pub bank_proof: ConflictFreeProof,
}

impl LayoutSolution {
    /// Returns the inferred [`CuteLayout`] for `node`, if `node < self.num_nodes`.
    #[inline]
    pub const fn layout(&self, node: u8) -> Option<CuteLayout> {
        if node >= self.num_nodes {
            return None;
        }
        match const_get(&self.layouts, usize_from_u8(node)) {
            Some(slot) => *slot,
            None => None,
        }
    }
}

/// Typed failure returned by [`infer_tile_layouts`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum LayoutInferError {
    TooManyNodes,
    TooManyEdges,
    InvalidNodeIndex(u8),
    InvalidNodeShape { node: u8 },
    Algebra { node: u8, err: LayoutAlgebraError },
    StrictConflict { edge: u8, from: u8, to: u8 },
    BankConflict { node: u8, conflict: BankConflict },
    SharedMemExceeded { node: u8, required: u64, available: u32 },
    CannotSynthesize { node: u8 },
}

/// Validates one resolved tile layout against its node's address space, target capacity, and
/// SRAM bank geometry.
fn validate_node_layout(
    node_idx: u8,
    node: &LayoutNode,
    layout: &CuteLayout,
    target: &TargetModel,
) -> Result<ConflictFreeProof, LayoutInferError> {
    if layout.size() == 0 {
        return Err(LayoutInferError::Algebra { node: node_idx, err: LayoutAlgebraError::ZeroShape });
    }
    let span = layout.checked_span_elems().ok_or(LayoutInferError::Algebra {
        node: node_idx,
        err: LayoutAlgebraError::Overflow,
    })?;
    // Padding is allowed, but spare rows cannot cover missing columns or vice versa.
    if node.rows > layout.rows() || node.cols > layout.cols() {
        return Err(LayoutInferError::InvalidNodeShape { node: node_idx });
    }
    let required = u64_from_usize(span).checked_mul(u64::from(node.elem_bytes)).ok_or(LayoutInferError::Algebra {
        node: node_idx,
        err: LayoutAlgebraError::Overflow,
    })?;
    match node.space {
        SpaceKind::Shared => {
            if required > u64::from(target.shared_mem_bytes) {
                return Err(LayoutInferError::SharedMemExceeded {
                    node: node_idx,
                    required,
                    available: target.shared_mem_bytes,
                });
            }
            if target.banks > 0 {
                return layout
                    .check_bank_conflicts(node.elem_bytes, target.bank_config())
                    .map_err(|conflict| LayoutInferError::BankConflict { node: node_idx, conflict });
            }
            Ok(ConflictFreeProof { _private: () })
        }
        SpaceKind::TensorMem => {
            if target.tensor_mem_bytes == 0 {
                return Err(LayoutInferError::Algebra {
                    node: node_idx,
                    err: LayoutAlgebraError::IncompatibleTarget,
                });
            }
            if required > u64::from(target.tensor_mem_bytes) {
                return Err(LayoutInferError::SharedMemExceeded {
                    node: node_idx,
                    required,
                    available: target.tensor_mem_bytes,
                });
            }
            Ok(ConflictFreeProof { _private: () })
        }
        SpaceKind::Global | SpaceKind::Reg => Ok(ConflictFreeProof { _private: () }),
    }
}

/// Synthesizes a conflict-free swizzled (or bank-padded) 2D [`CuteLayout`] for GPU targets, or a
/// cache-line-aligned AoSoA / SME2 ZA [`CuteLayout`] for CPU targets.
fn synthesize_free_layout(
    node_idx: u8,
    node: &LayoutNode,
    target: &TargetModel,
) -> Result<(CuteLayout, ConflictFreeProof), LayoutInferError> {
    if node.space == SpaceKind::TensorMem && target.tensor_mem_bytes == 0 {
        return Err(LayoutInferError::Algebra {
            node: node_idx,
            err: LayoutAlgebraError::IncompatibleTarget,
        });
    }
    if target.banks > 0 {
        let cfg = target.bank_config();
        let plain = CuteLayout::row_major(node.rows, node.cols);
        let candidate = |layout: CuteLayout| {
            let proof = validate_node_layout(node_idx, node, &layout, target)?;
            if node.space == SpaceKind::Shared {
                return Ok((layout, proof));
            }
            layout.check_bank_conflicts(node.elem_bytes, cfg)
                .map(|proof| (layout, proof))
                .map_err(|conflict| LayoutInferError::BankConflict { node: node_idx, conflict })
        };
        // 1. Zero-overhead unswizzled fast path when already conflict-free.
        match candidate(plain) {
            Ok(result) => return Ok(result),
            Err(LayoutInferError::BankConflict { .. }) => {}
            Err(err) => return Err(err),
        }

        // 2. Search bijective XOR swizzles (`shift >= bits`) that preserve exact SRAM footprint.
        let elems_per_word = (cfg.word_bytes / node.elem_bytes.max(1)).max(1);
        let Ok(default_base) = u8::try_from(elems_per_word.trailing_zeros().min(3)) else {
            return Err(LayoutInferError::CannotSynthesize { node: node_idx });
        };
        let base_candidates = [default_base, 0u8, 1u8, 2u8, 3u8];
        let Ok(max_bits) = u8::try_from(cfg.banks.trailing_zeros().min(6)) else {
            return Err(LayoutInferError::CannotSynthesize { node: node_idx });
        };

        for &base in &base_candidates {
            let mut bits = max_bits;
            while bits >= 1 {
                for shift in bits..=10u8 {
                    let cand = plain.with_swizzle(Swizzle::xor(bits, base, shift));
                    if let Ok(result) = candidate(cand) {
                        return Ok(result);
                    }
                }
                bits -= 1;
            }
        }

        // 3. Fallback to minimal row-stride bank padding for non-power-of-two / narrow tiles.
        let max_pad = elems_per_word.saturating_mul(4).max(4);
        for pad in 1..=max_pad {
            let Some(row_stride) = node.cols.checked_add(pad) else {
                break;
            };
            let padded = CuteLayout::strided_2d(node.rows, node.cols, row_stride, 1);
            if let Ok(result) = candidate(padded) {
                return Ok(result);
            }
        }

        return Err(LayoutInferError::CannotSynthesize { node: node_idx });
    }

    // CPU target (`target.banks == 0`): SME2 ZA tiles for TensorMem, cache-line-aligned AoSoA
    // for all other spaces.
    let layout = if target.vendor == Vendor::Cpu
        && node.space == SpaceKind::TensorMem
        && target.matrix_tile_m > 0
        && target.matrix_tile_n > 0
        && node.rows % target.matrix_tile_m == 0
        && node.cols % target.matrix_tile_n == 0
    {
        CuteLayout::sme2_za_tile(node.rows, node.cols, target.matrix_tile_m, target.matrix_tile_n)
            .map_err(|err| LayoutInferError::Algebra { node: node_idx, err })?
    } else {
        let cache_line_elems = (64u32 / node.elem_bytes.max(1)).max(1);
        let simd_width = target.warp_size.max(cache_line_elems);
        let mut blocked = CuteLayout::aosoa(node.rows, node.cols, simd_width)
            .map_err(|err| LayoutInferError::Algebra { node: node_idx, err })?;
        // Group (lane, block) as the entity row and leave field as the column.
        // Preserve the physical strides of the native (lane, field, block) layout.
        let [_, field, block, ..] = &mut blocked.modes;
        core::mem::swap(field, block);
        blocked
    };

    let proof = validate_node_layout(node_idx, node, &layout, target)?;
    Ok((layout, proof))
}

/// Runs monotone fixed-point propagation over `Copy`, `Elementwise`, and `Transpose` edges into
/// unresolved `Common` nodes, rejecting conflicting resolved endpoints with
/// [`LayoutInferError::StrictConflict`].
fn propagate_common(
    graph: &LayoutGraph,
    target: &TargetModel,
    resolved: &mut [Option<CuteLayout>; MAX_NODES],
    check_conflicts: bool,
) -> Result<(), LayoutInferError> {
    let edges = graph.edges.get(..usize::from(graph.num_edges)).ok_or(LayoutInferError::TooManyEdges)?;

    for _ in 0..=graph.num_nodes {
        let mut changed = false;
        for (edge_idx, &slot) in (0..graph.num_edges).zip(edges) {
            let Some(edge) = slot else {
                continue;
            };
            let u = usize::from(edge.from);
            let v = usize::from(edge.to);
            let Some(Some(node_u)) = graph.nodes.get(u) else {
                return Err(LayoutInferError::InvalidNodeIndex(edge.from));
            };
            let Some(Some(node_v)) = graph.nodes.get(v) else {
                return Err(LayoutInferError::InvalidNodeIndex(edge.to));
            };
            let endpoints = (
                *resolved.get(u).ok_or(LayoutInferError::InvalidNodeIndex(edge.from))?,
                *resolved.get(v).ok_or(LayoutInferError::InvalidNodeIndex(edge.to))?,
            );

            match edge.kind {
                LayoutEdgeKind::Copy | LayoutEdgeKind::Elementwise => match endpoints {
                    (Some(lu), Some(lv)) => {
                        if check_conflicts && lu != lv {
                            return Err(LayoutInferError::StrictConflict {
                                edge: edge_idx,
                                from: edge.from,
                                to: edge.to,
                            });
                        }
                    }
                    (Some(lu), None) => {
                        if matches!(node_v.constraint, LayoutConstraintKind::Common) {
                            validate_node_layout(edge.to, node_v, &lu, target)?;
                            *resolved.get_mut(v).ok_or(LayoutInferError::InvalidNodeIndex(edge.to))? = Some(lu);
                            changed = true;
                        }
                    }
                    (None, Some(lv)) => {
                        if matches!(node_u.constraint, LayoutConstraintKind::Common) {
                            validate_node_layout(edge.from, node_u, &lv, target)?;
                            *resolved.get_mut(u).ok_or(LayoutInferError::InvalidNodeIndex(edge.from))? = Some(lv);
                            changed = true;
                        }
                    }
                    (None, None) => {}
                },
                LayoutEdgeKind::Transpose => match endpoints {
                    (Some(lu), Some(lv)) => {
                        if check_conflicts {
                            let expected = lu
                                .transpose_2d()
                                .map_err(|err| LayoutInferError::Algebra { node: edge.from, err })?;
                            if expected != lv {
                                return Err(LayoutInferError::StrictConflict {
                                    edge: edge_idx,
                                    from: edge.from,
                                    to: edge.to,
                                });
                            }
                        }
                    }
                    (Some(lu), None) => {
                        if matches!(node_v.constraint, LayoutConstraintKind::Common) {
                            let lv = lu
                                .transpose_2d()
                                .map_err(|err| LayoutInferError::Algebra { node: edge.from, err })?;
                            validate_node_layout(edge.to, node_v, &lv, target)?;
                            *resolved.get_mut(v).ok_or(LayoutInferError::InvalidNodeIndex(edge.to))? = Some(lv);
                            changed = true;
                        }
                    }
                    (None, Some(lv)) => {
                        if matches!(node_u.constraint, LayoutConstraintKind::Common) {
                            let lu = lv
                                .transpose_2d()
                                .map_err(|err| LayoutInferError::Algebra { node: edge.to, err })?;
                            validate_node_layout(edge.from, node_u, &lu, target)?;
                            *resolved.get_mut(u).ok_or(LayoutInferError::InvalidNodeIndex(edge.from))? = Some(lu);
                            changed = true;
                        }
                    }
                    (None, None) => {}
                },
                LayoutEdgeKind::MatMulA | LayoutEdgeKind::MatMulB | LayoutEdgeKind::MatMulC => {}
            }
        }
        if !changed {
            break;
        }
    }
    Ok(())
}

/// Executes TileLang-style 3-stage layout inference (`Strict -> Common -> Free`) over `graph` for
/// hardware target `target`:
///
/// 1. **Stage 1 (`Strict`)**: validates pinned hardware layouts (MMA / SME2 ZA / TMA) against
///    `target` capacity and SRAM bank geometry.
/// 2. **Stage 2 (`Common`)**: monotone fixed-point propagation across `Copy`, `Elementwise`, and
///    `Transpose` edges, rejecting incompatible `Strict` endpoints with
///    [`LayoutInferError::StrictConflict`].
/// 3. **Stage 3 (`Free`)**: synthesizes bank-conflict-free swizzled/padded [`CuteLayout`]s for GPU
///    targets (`target.banks > 0`) or cache-line-aligned AoSoA / SME2 ZA [`CuteLayout`]s for CPU
///    targets (`target.banks == 0`), proving every shared tile conflict-free.
pub fn infer_tile_layouts(
    graph: &LayoutGraph,
    target: &TargetModel,
) -> Result<LayoutSolution, LayoutInferError> {
    let nodes = graph.nodes.get(..usize::from(graph.num_nodes)).ok_or(LayoutInferError::TooManyNodes)?;
    let edges = graph.edges.get(..usize::from(graph.num_edges)).ok_or(LayoutInferError::TooManyEdges)?;
    let indexed = (0..graph.num_nodes).zip(nodes);
    let mut resolved = [None; MAX_NODES];

    // Validate graph structure + Stage 1 (`Strict`).
    for ((i, node), slot) in indexed.clone().zip(&mut resolved) {
        let node = node.as_ref().ok_or(LayoutInferError::InvalidNodeIndex(i))?;
        if node.rows == 0 || node.cols == 0 || node.elem_bytes == 0 {
            return Err(LayoutInferError::InvalidNodeShape { node: i });
        }
        if node.rows.checked_mul(node.cols).is_none() {
            return Err(LayoutInferError::Algebra { node: i, err: LayoutAlgebraError::Overflow });
        }
        if let LayoutConstraintKind::Strict(layout) = node.constraint {
            validate_node_layout(i, node, &layout, target)?;
            *slot = Some(layout);
        }
    }
    for edge in edges.iter().flatten() {
        if edge.from >= graph.num_nodes {
            return Err(LayoutInferError::InvalidNodeIndex(edge.from));
        }
        if edge.to >= graph.num_nodes {
            return Err(LayoutInferError::InvalidNodeIndex(edge.to));
        }
    }

    // Stage 2 (`Common`): monotone propagation + strict-conflict verification.
    propagate_common(graph, target, &mut resolved, true)?;

    // Stage 3a (`Free`): synthesize all `Free` nodes and propagate into any unresolved `Common`
    // neighbors.
    for ((i, node), slot) in indexed.clone().zip(&mut resolved) {
        if slot.is_some() {
            continue;
        }
        let node = node.as_ref().ok_or(LayoutInferError::InvalidNodeIndex(i))?;
        if matches!(node.constraint, LayoutConstraintKind::Free) {
            let (layout, _proof) = synthesize_free_layout(i, node, target)?;
            *slot = Some(layout);
        }
    }
    propagate_common(graph, target, &mut resolved, false)?;

    // Stage 3b: synthesize any remaining isolated `Common` components and propagate within them.
    for (i, node) in indexed.clone() {
        let slot = resolved.get_mut(usize::from(i)).ok_or(LayoutInferError::InvalidNodeIndex(i))?;
        if slot.is_some() {
            continue;
        }
        let node = node.as_ref().ok_or(LayoutInferError::InvalidNodeIndex(i))?;
        let (layout, _proof) = synthesize_free_layout(i, node, target)?;
        *slot = Some(layout);
        propagate_common(graph, target, &mut resolved, false)?;
    }

    // Final verification: prove every resolved tile satisfies target space and SRAM bank rules.
    let mut bank_proof = ConflictFreeProof { _private: () };
    for ((i, node), slot) in indexed.zip(&resolved) {
        let node = node.as_ref().ok_or(LayoutInferError::InvalidNodeIndex(i))?;
        let layout = slot.as_ref().ok_or(LayoutInferError::CannotSynthesize { node: i })?;
        bank_proof = validate_node_layout(i, node, layout, target)?;
    }

    Ok(LayoutSolution { layouts: resolved, num_nodes: graph.num_nodes, bank_proof })
}

#[cfg(test)]
mod cute_tests {
    use super::*;
    use crate::schedule::TargetModel;
    use blaze_sim::Config;

    #[test]
    fn unchecked_tile_extents_cannot_authorize_copies_or_inference() {
        // A broadcast fits in one element but its logical iteration count wraps u32.
        let broadcast = CuteLayout::strided_2d(65536, 65536, 0, 0);
        let mut dst = [7u8];
        assert!(start_async_copy(&[1], &mut dst, broadcast, 0).is_none());
        assert_eq!(dst, [7]);
        assert!(TileView::<u8, Shared>::new(&dst, broadcast).is_none());

        let last = CuteLayout::strided_2d(2, 1, u32::MAX - 1, 1);
        assert_eq!(last.checked_span_elems(), Some(crate::usize_from_u32(u32::MAX)));
        let past = CuteLayout::strided_2d(2, 1, u32::MAX, 1);
        assert_eq!(past.checked_span_elems(), None);
        let mut undersized = LayoutGraph::new();
        let node = undersized.add_node(LayoutNode {
            rows: 32,
            cols: 32,
            elem_bytes: 4,
            space: SpaceKind::Shared,
            constraint: LayoutConstraintKind::Strict(CuteLayout::row_major(64, 16)),
        }).expect("strict tile");
        assert_eq!(
            infer_tile_layouts(&undersized, &TargetModel::NVIDIA_SM90),
            Err(LayoutInferError::InvalidNodeShape { node })
        );
        let mut graph = LayoutGraph::new();
        let node = graph.add_node(LayoutNode {
            rows: 65536,
            cols: 65536,
            elem_bytes: 1,
            space: SpaceKind::Shared,
            constraint: LayoutConstraintKind::Free,
        }).expect("free tile");
        assert_eq!(
            infer_tile_layouts(&graph, &TargetModel::NVIDIA_SM90),
            Err(LayoutInferError::Algebra { node, err: LayoutAlgebraError::Overflow })
        );
    }

    #[test]
    fn malformed_layouts_cannot_earn_a_bank_proof() {
        let invalid = CuteLayout { rank: u8::MAX, ..CuteLayout::default() };
        assert!(invalid.eval_1d(0).is_none());
        assert!(invalid.check_bank_conflicts(4, BankConfig::NVIDIA_32).is_err());
        let huge = CuteLayout::strided_2d(2, 1, u32::MAX, 1);
        assert!(huge.check_bank_conflicts(4, BankConfig::NVIDIA_32).is_err());
        let tile = CuteLayout::row_major(2, 2);
        assert!(tile.check_bank_conflicts(3, BankConfig::NVIDIA_32).is_err());
        for cfg in [
            BankConfig { word_bytes: 0, ..BankConfig::NVIDIA_32 },
            BankConfig { warp_lanes: 0, ..BankConfig::NVIDIA_32 },
            BankConfig { warp_lanes: 65, ..BankConfig::NVIDIA_32 },
        ] {
            assert!(tile.check_bank_conflicts(4, cfg).is_err());
        }
    }

    #[test]
    fn swizzle_covering_the_address_width_reserves_the_partial_block() {
        let bits = u8::try_from(usize::BITS).expect("GPU hosts use 32- or 64-bit pointers");
        let layout = CuteLayout::row_major(1, 9)
            .with_swizzle(Swizzle::xor(bits - 1, 1, 1));
        assert_eq!(layout.offset(0, 8), Some(12));
        assert!(TileView::<u8, Shared>::new(&[0; 9], layout).is_none());
        let mut dst = [0; 16];
        let tile = start_async_copy(&[1; 16], &mut dst, layout, 0).expect("copy").wait();
        assert_eq!(tile.get(0, 8), Some(&1));
        for identity in [
            Swizzle::xor(1, 0, bits),
            Swizzle::xor(bits, 0, 1),
            Swizzle::xor(1, bits - 1, 1),
        ] {
            let unchanged = layout.with_swizzle(identity);
            assert_eq!(unchanged.span_elems(), 9);
            assert_eq!(unchanged.offset(0, 8), Some(8));
        }
    }

    #[test]
    fn cute_2d_constructors_idx2crd_offset_and_transpose() {
        let c = CuteLayout::row_major(4, 8).with_swizzle(Swizzle::xor(2, 0, 3));
        assert_eq!(c.rank, 2);
        assert_eq!((c.rows(), c.cols()), (4, 8));
        assert_eq!(c.size(), 32);

        let mut crd = [0u32; MAX_MODES];
        for idx in 0..c.size() {
            let r = c.idx2crd(idx, &mut crd).expect("in bounds");
            assert_eq!(r, 2);
            assert_eq!(c.eval_1d(idx), c.eval_nd(&crd[..2]));
            assert_eq!(c.eval_nd(&crd[..2]), c.offset(crd[0], crd[1]));
        }
        assert_eq!(c.eval_1d(32), None);
        assert_eq!(c.idx2crd(32, &mut crd), None);

        let ct = c.transpose_2d().expect("transpose 2d");
        assert_eq!((ct.rows(), ct.cols()), (8, 4));
        for r in 0..4 {
            for col in 0..8 {
                assert_eq!(ct.eval_nd(&[col, r]), c.eval_nd(&[r, col]));
                assert_eq!(ct.offset(col, r), c.offset(r, col));
            }
        }
    }

    #[test]
    fn coalesce_and_compose_exact_examples() {
        // Col-major (4, 8):(1, 4) coalesces to 32:1; row-major (4, 8):(8, 1) does not.
        let cm = CuteLayout::col_major(4, 8);
        let cm_c = cm.coalesce();
        assert_eq!(cm_c.active_modes(), &[Mode::new(32, 1)]);

        let rm = CuteLayout::row_major(4, 8);
        let rm_c = rm.coalesce();
        assert_eq!(rm_c.active_modes(), &[Mode::new(4, 8), Mode::new(8, 1)]);

        // Mode-splitting composition: A = (4, 8):(8, 1), B = 8:2 -> (2, 4):(16, 1).
        let b = CuteLayout::new(&[Mode::new(8, 2)]).expect("b");
        let ab = rm.compose(&b).expect("compose");
        assert_eq!(ab.active_modes(), &[Mode::new(2, 16), Mode::new(4, 1)]);
        for idx in 0..b.size() {
            let b_off = u32::try_from(b.eval_1d(idx).expect("b_off")).expect("small layout");
            assert_eq!(ab.eval_1d(idx), rm.eval_1d(b_off));
        }

        // Non-divisible straddling composition is refused cleanly.
        let bad_b = CuteLayout::new(&[Mode::new(5, 2)]).expect("bad_b");
        assert_eq!(rm.compose(&bad_b), Err(LayoutAlgebraError::NonDivisibleComposition));

        // Carry-violating multi-mode composition `(3, 2):(1, 2)` on `(4, 8):(8, 1)` is refused.
        let carry_b = CuteLayout::new(&[Mode::new(3, 1), Mode::new(2, 2)]).expect("carry_b");
        assert_eq!(rm.compose(&carry_b), Err(LayoutAlgebraError::NonDivisibleComposition));
    }

    #[test]
    fn complement_logical_divide_and_inverses_exact() {
        let a = CuteLayout::row_major(4, 8); // (4, 8):(8, 1), size 32
        let tiler = CuteLayout::new(&[Mode::new(2, 1), Mode::new(4, 4)]).expect("tiler");
        let (tile, rest) = a.logical_divide(&tiler).expect("logical_divide");
        assert_eq!(tile.size() * rest.size(), a.size());

        let mut seen = [false; 32];
        for t in 0..tile.size() {
            for r in 0..rest.size() {
                let off = tile.eval_1d(t).expect("t") + rest.eval_1d(r).expect("r");
                assert!(!seen[off], "duplicate offset {off} at ({t}, {r})");
                seen[off] = true;
            }
        }
        assert!(seen.iter().all(|&x| x));

        // Right & left inverse of compact transpose `(4, 8):(8, 1)` are both `(8, 4):(4, 1)`.
        let rinv = a.right_inverse().expect("right_inverse");
        let linv = a.left_inverse().expect("left_inverse");
        assert_eq!(rinv, linv);
        for k in 0..rinv.size() {
            let idx = u32::try_from(rinv.eval_1d(k).expect("rinv")).expect("small layout");
            assert_eq!(a.eval_1d(idx), Some(crate::usize_from_u32(k)));
        }
        for i in 0..a.size() {
            let off = u32::try_from(a.eval_1d(i).expect("a")).expect("small layout");
            assert_eq!(linv.eval_1d(off), Some(crate::usize_from_u32(i)));
        }

        // Strided injective layout `(2, 3):(2, 12)` has an exact left inverse.
        let strided = CuteLayout::new(&[Mode::new(2, 2), Mode::new(3, 12)]).expect("strided");
        let s_linv = strided.left_inverse().expect("strided left_inverse");
        for i in 0..strided.size() {
            let off = u32::try_from(strided.eval_1d(i).expect("off")).expect("small layout");
            assert_eq!(s_linv.eval_1d(off), Some(crate::usize_from_u32(i)));
        }

        // Broadcast layout `(2, 4):(0, 1)` has a valid right inverse `4:2` but no left inverse.
        let bcast = CuteLayout::new(&[Mode::new(2, 0), Mode::new(4, 1)]).expect("bcast");
        let b_rinv = bcast.right_inverse().expect("bcast right_inverse");
        assert_eq!(b_rinv.size(), 4);
        for k in 0..b_rinv.size() {
            let idx = u32::try_from(b_rinv.eval_1d(k).expect("idx")).expect("small layout");
            assert_eq!(bcast.eval_1d(idx), Some(crate::usize_from_u32(k)));
        }
        assert_eq!(bcast.left_inverse(), Err(LayoutAlgebraError::NonInjective));
    }

    #[test]
    fn tv_layout_aosoa_sme2_and_bank_conflicts() {
        // 1. 2D Thread-Value partition of 8x8 tile across 2x4 threads owning 4x2 values each.
        let tv = TvLayout::from_2d_partition(2, 4, 4, 2).expect("tv");
        assert_eq!(tv.num_threads(), 8);
        assert_eq!(tv.vals_per_thread(), 8);
        let mut hit = [false; 64];
        for tid in 0..tv.num_threads() {
            for vid in 0..tv.vals_per_thread() {
                let off = tv.coord_for(tid, vid).expect("coord");
                assert!(!hit[off], "TV collision at ({tid}, {vid}) -> {off}");
                hit[off] = true;
            }
        }
        assert!(hit.iter().all(|&x| x));

        // 2. CPU AoSoA layout: 10 entities, 3 fields, SIMD width 4 -> 3 blocks × 3 fields × 4 lanes.
        let aosoa = CuteLayout::aosoa(10, 3, 4).expect("aosoa");
        assert_eq!(aosoa.active_modes(), &[Mode::new(4, 1), Mode::new(3, 4), Mode::new(3, 12)]);
        assert_eq!(aosoa.size(), 36);
        assert_eq!(aosoa.coalesce().active_modes(), &[Mode::new(36, 1)]);
        // Lanes 0..4 of field 2 in block 1 are strictly contiguous.
        for lane in 0..4u32 {
            assert_eq!(aosoa.eval_nd(&[lane, 2, 1]), Some(12 + 8 + crate::usize_from_u32(lane)));
        }

        // 3. Arm SME2 ZA tile: 32x32 tiled into 2x2 contiguous 16x16 ZA sub-tiles.
        let za = CuteLayout::sme2_za_tile(32, 32, 16, 16).expect("za");
        assert_eq!(za.size(), 1024);
        assert_eq!(za.cosize(), 1024);
        let mut za_hit = [false; 1024];
        for om in 0..2 {
            for on in 0..2 {
                let tile_base = (om * 2 + on) * 256;
                for sm in 0..16 {
                    for sn in 0..16 {
                        let off = za.eval_nd(&[sm, om, sn, on]).expect("za off");
                        assert_eq!(off, crate::usize_from_u32(tile_base + sm * 16 + sn));
                        assert!(!za_hit[off]);
                        za_hit[off] = true;
                    }
                }
            }
        }
        assert!(za_hit.iter().all(|&x| x));
        let za_t = za.transpose_2d().expect("za transpose");
        assert_eq!(za_t.eval_nd(&[3, 1, 7, 0]), za.eval_nd(&[7, 0, 3, 1]));
        assert_eq!(CuteLayout::sme2_za_tile(30, 32, 16, 16), Err(LayoutAlgebraError::IncompatibleTarget));

        // 4. CuteLayout::check_bank_conflicts catches 32-way conflict and proves swizzle conflict-free.
        let naive = CuteLayout::row_major(32, 32);
        assert_eq!(
            naive.check_bank_conflicts(4, BankConfig::NVIDIA_32),
            Err(BankConflict { access_axis: AccessAxis::Col, worst_way: 32, bank: 0 })
        );
        let swizzled = CuteLayout::row_major(32, 32).with_swizzle(Swizzle::xor(5, 0, 5));
        assert!(swizzled.check_bank_conflicts(4, BankConfig::NVIDIA_32).is_ok());
        assert!(naive.check_bank_conflicts(4, TargetModel::CPU_NEON_SME.bank_config()).is_ok());
    }

    #[test]
    fn infer_tile_layouts_three_stage_gpu_and_cpu() {
        // 1. GPU (NVIDIA SM90): Strict swizzled MMA tile -> Common copy -> Common transpose + Free staging.
        let strict_mma = CuteLayout::row_major(32, 32).with_swizzle(Swizzle::xor(5, 0, 5));
        let mut g = LayoutGraph::new();
        let n_strict = g
            .add_node(LayoutNode {
                rows: 32,
                cols: 32,
                elem_bytes: 4,
                space: SpaceKind::Shared,
                constraint: LayoutConstraintKind::Strict(strict_mma),
            })
            .expect("n_strict");
        let n_common = g
            .add_node(LayoutNode {
                rows: 32,
                cols: 32,
                elem_bytes: 4,
                space: SpaceKind::Shared,
                constraint: LayoutConstraintKind::Common,
            })
            .expect("n_common");
        let n_trans = g
            .add_node(LayoutNode {
                rows: 32,
                cols: 32,
                elem_bytes: 4,
                space: SpaceKind::Shared,
                constraint: LayoutConstraintKind::Common,
            })
            .expect("n_trans");
        let n_free = g
            .add_node(LayoutNode {
                rows: 64,
                cols: 64,
                elem_bytes: 2,
                space: SpaceKind::Shared,
                constraint: LayoutConstraintKind::Free,
            })
            .expect("n_free");
        g.add_edge(n_strict, n_common, LayoutEdgeKind::Copy).expect("e0");
        g.add_edge(n_common, n_trans, LayoutEdgeKind::Transpose).expect("e1");
        g.add_edge(n_free, n_strict, LayoutEdgeKind::MatMulA).expect("e2");

        let sol = infer_tile_layouts(&g, &TargetModel::NVIDIA_SM90).expect("SM90 inference succeeds");
        assert_eq!(sol.layout(n_strict), Some(strict_mma));
        assert_eq!(sol.layout(n_common), Some(strict_mma));
        assert_eq!(sol.layout(n_trans), Some(strict_mma.transpose_2d().expect("t")));
        let free_l = sol.layout(n_free).expect("free synthesized");
        assert!(free_l.check_bank_conflicts(2, TargetModel::NVIDIA_SM90.bank_config()).is_ok());
        assert!(!free_l.swizzle.is_none(), "64x64 FP16 shared tile should synthesize an XOR swizzle");

        // 2. Conflicting Strict endpoints connected through a Common node must fail with StrictConflict.
        let other_strict = CuteLayout::col_major(32, 32).with_swizzle(Swizzle::xor(5, 0, 5));
        let mut g_bad = LayoutGraph::new();
        let a0 = g_bad
            .add_node(LayoutNode {
                rows: 32,
                cols: 32,
                elem_bytes: 4,
                space: SpaceKind::Shared,
                constraint: LayoutConstraintKind::Strict(strict_mma),
            })
            .expect("a0");
        let mid = g_bad
            .add_node(LayoutNode {
                rows: 32,
                cols: 32,
                elem_bytes: 4,
                space: SpaceKind::Shared,
                constraint: LayoutConstraintKind::Common,
            })
            .expect("mid");
        let a1 = g_bad
            .add_node(LayoutNode {
                rows: 32,
                cols: 32,
                elem_bytes: 4,
                space: SpaceKind::Shared,
                constraint: LayoutConstraintKind::Strict(other_strict),
            })
            .expect("a1");
        g_bad.add_edge(a0, mid, LayoutEdgeKind::Copy).expect("e0");
        g_bad.add_edge(mid, a1, LayoutEdgeKind::Elementwise).expect("e1");
        assert_eq!(
            infer_tile_layouts(&g_bad, &TargetModel::NVIDIA_SM90),
            Err(LayoutInferError::StrictConflict { edge: 1, from: mid, to: a1 })
        );

        // 3. Conflicting unswizzled Strict Shared node on GPU fails Stage 1 with BankConflict.
        let mut g_bank = LayoutGraph::new();
        g_bank
            .add_node(LayoutNode {
                rows: 32,
                cols: 32,
                elem_bytes: 4,
                space: SpaceKind::Shared,
                constraint: LayoutConstraintKind::Strict(CuteLayout::row_major(32, 32)),
            })
            .expect("bank_node");
        assert!(matches!(
            infer_tile_layouts(&g_bank, &TargetModel::APPLE_M4),
            Err(LayoutInferError::BankConflict { node: 0, .. })
        ));

        // 4. CPU (NEON + SME): Free Shared node synthesizes cache-line AoSoA; Free TensorMem
        //    synthesizes SME2 ZA tile.
        let mut g_cpu = LayoutGraph::new();
        let cpu_s = g_cpu
            .add_node(LayoutNode {
                rows: 32,
                cols: 4,
                elem_bytes: 4,
                space: SpaceKind::Shared,
                constraint: LayoutConstraintKind::Free,
            })
            .expect("cpu_s");
        let cpu_za = g_cpu
            .add_node(LayoutNode {
                rows: 32,
                cols: 32,
                elem_bytes: 4,
                space: SpaceKind::TensorMem,
                constraint: LayoutConstraintKind::Free,
            })
            .expect("cpu_za");
        let cpu_sol = infer_tile_layouts(&g_cpu, &TargetModel::CPU_NEON_SME).expect("CPU inference succeeds");
        let blocked = cpu_sol.layout(cpu_s).expect("AoSoA tile");
        assert_eq!((blocked.rows(), blocked.cols()), (32, 4));
        assert_eq!(blocked.offset(15, 3), Some(63));
        assert_eq!(blocked.offset(16, 0), Some(64));
        assert_eq!(blocked.offset(31, 3), Some(127));
        assert_eq!(cpu_sol.layout(cpu_za), Some(CuteLayout::sme2_za_tile(32, 32, 16, 16).expect("za")));

        // TensorMem on Apple M4 (`tensor_mem_bytes == 0`) fails with IncompatibleTarget.
        assert_eq!(
            infer_tile_layouts(&g_cpu, &TargetModel::APPLE_M4),
            Err(LayoutInferError::Algebra { node: cpu_za, err: LayoutAlgebraError::IncompatibleTarget })
        );
    }

    #[test]
    fn blaze_sim_cute_algebra_laws() {
        blaze_sim::check(Config::cases(200), |tape| {
            // Draw random 1..=3 mode layout `A`.
            let rank_a = usize::try_from(tape.range(1..4, "rank_a")).expect("bounded draw");
            let mut modes_a = [Mode::UNIT; MAX_MODES];
            for m in &mut modes_a[..rank_a] {
                let s = u32::try_from(tape.range(1..7, "sa")).expect("bounded draw");
                let d = u32::try_from(tape.range(0..9, "da")).expect("bounded draw");
                *m = Mode::new(s, d);
            }
            let a = CuteLayout::new(&modes_a[..rank_a]).expect("valid A");

            // Law 1: `coalesce` preserves `size()` and every `eval_1d(i)` and is idempotent.
            let ac = a.coalesce();
            assert_eq!(ac.size(), a.size());
            assert_eq!(ac.coalesce(), ac);
            for i in 0..a.size() {
                assert_eq!(ac.eval_1d(i), a.eval_1d(i));
            }

            // Law 2: `right_inverse` satisfies `A(A_rinv(k)) == k` for every `k in 0..A_rinv.size()`.
            let rinv = a.right_inverse().expect("right_inverse");
            for k in 0..rinv.size() {
                let idx = u32::try_from(rinv.eval_1d(k).expect("rinv idx")).expect("small layout");
                assert_eq!(a.eval_1d(idx), Some(crate::usize_from_u32(k)));
            }

            // Law 3: `left_inverse`, when `Ok`, satisfies `L(A(i)) == i` for every `i in 0..A.size()`.
            if let Ok(linv) = a.left_inverse() {
                for i in 0..a.size() {
                    let off = u32::try_from(a.eval_1d(i).expect("a off")).expect("small layout");
                    assert_eq!(linv.eval_1d(off), Some(crate::usize_from_u32(i)));
                }
            }

            // Law 4: `compose` satisfies `(A ∘ B)(c) == A(B(c))` whenever `Ok` and `B(c) < A.size()`.
            let rank_b = usize::try_from(tape.range(1..3, "rank_b")).expect("bounded draw");
            let mut modes_b = [Mode::UNIT; MAX_MODES];
            for m in &mut modes_b[..rank_b] {
                let s = u32::try_from(tape.range(1..6, "sb")).expect("bounded draw");
                let d = u32::try_from(tape.range(0..7, "db")).expect("bounded draw");
                *m = Mode::new(s, d);
            }
            let b = CuteLayout::new(&modes_b[..rank_b]).expect("valid B");
            if let Ok(ab) = a.compose(&b) {
                assert_eq!(ab.size(), b.size());
                for c in 0..b.size() {
                    let b_off = u32::try_from(b.eval_1d(c).expect("b_off")).expect("small layout");
                    if b_off < a.size() {
                        assert_eq!(
                            ab.eval_1d(c),
                            a.eval_1d(b_off),
                            "compose law violated for A={a:?}, B={b:?}, AB={ab:?}, c={c}"
                        );
                    }
                }
            }

            // Law 5: `logical_divide` on a bijective permuted 2D/3D layout with a dividing tiler
            // is a strict bijection on `0..A.size()`.
            let s0 = u32::try_from(tape.range(1..5, "d0")).expect("bounded draw");
            let s1 = u32::try_from(tape.range(1..5, "d1")).expect("bounded draw");
            let s2 = u32::try_from(tape.range(1..4, "d2")).expect("bounded draw");
            let perm_choice = tape.range(0..3, "perm");
            let bij = match perm_choice {
                0 => CuteLayout::new(&[
                    Mode::new(s0, 1),
                    Mode::new(s1, s0),
                    Mode::new(s2, s0 * s1),
                ]),
                1 => CuteLayout::new(&[
                    Mode::new(s0, s1 * s2),
                    Mode::new(s1, s2),
                    Mode::new(s2, 1),
                ]),
                _ => CuteLayout::new(&[
                    Mode::new(s0, s2),
                    Mode::new(s1, s0 * s2),
                    Mode::new(s2, 1),
                ]),
            }
            .expect("bijective layout");
            let tiler = CuteLayout::new(&[Mode::new(s0, 1)]).expect("tiler");
            let (tile, rest) = bij.logical_divide(&tiler).expect("logical_divide");
            assert_eq!(tile.size() * rest.size(), bij.size());
            let mut seen = [false; 64];
            for t in 0..tile.size() {
                for r in 0..rest.size() {
                    let off = tile.eval_1d(t).expect("t") + rest.eval_1d(r).expect("r");
                    assert!(!seen[off], "logical_divide collision at {off}");
                    seen[off] = true;
                }
            }
            for &hit in &seen[..crate::usize_from_u32(bij.size())] {
                assert!(hit, "logical_divide missed offset");
            }
        });
    }
}
