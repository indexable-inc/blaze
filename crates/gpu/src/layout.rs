//! CuTe-style 2D tile layouts, address-space markers, XOR shared-memory swizzling, static
//! bank-conflict verification ([`check_bank_conflicts`] → [`ConflictFreeProof`]), typed
//! [`TileView`]s, and linear async DMA tokens ([`AsyncCopyToken`] → `.wait()` → `TileView<Shared>`).
//!
//! Strictly `#![no_std]`, zero heap allocations, and zero `unsafe`.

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
        self.bits == 0 || self.shift == 0
    }

    /// Applies the XOR swizzle to a linear element `offset`.
    #[inline]
    pub const fn apply(self, offset: usize) -> usize {
        if self.bits == 0 || self.shift == 0 {
            return offset;
        }
        let bits = self.bits as u32;
        let base = self.base as u32;
        let shift = self.shift as u32;
        if bits >= usize::BITS || base >= usize::BITS {
            return offset;
        }
        let src_shift = base.saturating_add(shift);
        if src_shift >= usize::BITS {
            return offset;
        }
        let mask = (1usize << bits) - 1;
        let hi = (offset >> src_shift) & mask;
        offset ^ (hi << base)
    }
}

/// CuTe-style 2D strided tile layout with optional XOR shared-memory swizzle.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    pub rows: u32,
    pub cols: u32,
    pub row_stride: u32,
    pub col_stride: u32,
    pub swizzle: Swizzle,
}

impl Layout {
    /// Contiguous row-major `rows × cols` layout (`row_stride = cols`, `col_stride = 1`).
    #[inline]
    pub const fn row_major(rows: u32, cols: u32) -> Self {
        Self { rows, cols, row_stride: cols, col_stride: 1, swizzle: Swizzle::NONE }
    }

    /// Contiguous column-major `rows × cols` layout (`row_stride = 1`, `col_stride = rows`).
    #[inline]
    pub const fn col_major(rows: u32, cols: u32) -> Self {
        Self { rows, cols, row_stride: 1, col_stride: rows, swizzle: Swizzle::NONE }
    }

    /// Returns a copy of this layout with `swizzle` attached.
    #[inline]
    pub const fn with_swizzle(mut self, swizzle: Swizzle) -> Self {
        self.swizzle = swizzle;
        self
    }

    /// Computes the bounds-checked, swizzled linear element offset for coordinate `(r, c)`.
    #[inline]
    pub const fn offset(self, r: u32, c: u32) -> Option<usize> {
        if r >= self.rows || c >= self.cols {
            return None;
        }
        let Some(ro) = (r as usize).checked_mul(self.row_stride as usize) else {
            return None;
        };
        let Some(co) = (c as usize).checked_mul(self.col_stride as usize) else {
            return None;
        };
        let Some(linear) = ro.checked_add(co) else {
            return None;
        };
        Some(self.swizzle.apply(linear))
    }

    /// Minimum backing buffer length (in elements) required to cover every coordinate in this
    /// layout, including swizzled destinations.
    #[inline]
    pub const fn span_elems(self) -> usize {
        if self.rows == 0 || self.cols == 0 {
            return 0;
        }
        let max_r = ((self.rows - 1) as usize).saturating_mul(self.row_stride as usize);
        let max_c = ((self.cols - 1) as usize).saturating_mul(self.col_stride as usize);
        let base_span = max_r.saturating_add(max_c).saturating_add(1);
        if self.swizzle.is_none() {
            return base_span;
        }
        let width = (self.swizzle.base as u32).saturating_add(self.swizzle.bits as u32);
        if width < usize::BITS {
            let block = 1usize << width;
            base_span.div_ceil(block).saturating_mul(block)
        } else {
            base_span
        }
    }

    /// Logical transpose: swaps `(rows, cols)` and `(row_stride, col_stride)`, preserving the
    /// underlying memory addresses (`layout.transpose().offset(c, r) == layout.offset(r, c)`).
    #[inline]
    pub const fn transpose(self) -> Self {
        Self {
            rows: self.cols,
            cols: self.rows,
            row_stride: self.col_stride,
            col_stride: self.row_stride,
            swizzle: self.swizzle,
        }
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
    pub worst_way: u32,
    pub bank: u32,
}

/// Zero-sized unforgeable proof token returned by [`check_bank_conflicts`] certifying that every
/// warp transaction along the checked axis is 1-way bank-conflict-free.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct ConflictFreeProof {
    _private: (),
}

/// Evaluates the worst bank conflict `(worst_way, worst_bank)` for a single warp transaction of
/// `count` lanes starting at `(outer, inner_start)` along `axis`.
const fn check_warp_transaction(
    layout: Layout,
    elem_bytes: usize,
    axis: AccessAxis,
    cfg: BankConfig,
    outer: u32,
    inner_start: u32,
    count: u32,
) -> (u32, u32) {
    let banks = cfg.banks as usize;
    let word_bytes = cfg.word_bytes as usize;

    // Fast O(count) path for standard architectures (<= 64 banks, <= 64 lanes per bank cycle).
    if cfg.banks <= 64 && count <= 64 {
        let mut seen_banks: u64 = 0;
        let mut bank_first_word: [usize; 64] = [0; 64];
        let mut bank_count: [u32; 64] = [0; 64];
        let mut words: [usize; 64] = [0; 64];
        let mut banks_hit: [u32; 64] = [0; 64];
        let mut worst_way: u32 = 1;
        let mut worst_bank: u32 = 0;

        let mut lane: u32 = 0;
        while lane < count {
            let (r, c) = match axis {
                AccessAxis::Row => (outer, inner_start + lane),
                AccessAxis::Col => (inner_start + lane, outer),
            };
            let Some(elem_off) = layout.offset(r, c) else {
                lane += 1;
                continue;
            };
            let word = elem_off.saturating_mul(elem_bytes) / word_bytes;
            let bank = (word % banks) as u32;
            let idx = lane as usize;
            words[idx] = word;
            banks_hit[idx] = bank;

            let bit = 1u64 << bank;
            let b = bank as usize;
            if (seen_banks & bit) == 0 {
                seen_banks |= bit;
                bank_first_word[b] = word;
                bank_count[b] = 1;
            } else if bank_first_word[b] != word {
                // Only count distinct words on the same bank (same-word accesses broadcast free).
                let mut duplicate = false;
                let mut prev: usize = 0;
                while prev < idx {
                    if banks_hit[prev] == bank && words[prev] == word {
                        duplicate = true;
                        break;
                    }
                    prev += 1;
                }
                if !duplicate {
                    bank_count[b] += 1;
                    if bank_count[b] > worst_way {
                        worst_way = bank_count[b];
                        worst_bank = bank;
                    }
                }
            }
            lane += 1;
        }
        return (worst_way, worst_bank);
    }

    // General exact path for arbitrarily large bank/lane counts without stack array bounds.
    let mut worst_way: u32 = 1;
    let mut worst_bank: u32 = 0;
    let mut i: u32 = 0;
    while i < count {
        let (ri, ci) = match axis {
            AccessAxis::Row => (outer, inner_start + i),
            AccessAxis::Col => (inner_start + i, outer),
        };
        let Some(off_i) = layout.offset(ri, ci) else {
            i += 1;
            continue;
        };
        let word_i = off_i.saturating_mul(elem_bytes) / word_bytes;
        let bank_i = (word_i % banks) as u32;

        // Skip if an earlier lane already evaluated `bank_i`.
        let mut seen_earlier = false;
        let mut k: u32 = 0;
        while k < i {
            let (rk, ck) = match axis {
                AccessAxis::Row => (outer, inner_start + k),
                AccessAxis::Col => (inner_start + k, outer),
            };
            if let Some(off_k) = layout.offset(rk, ck) {
                let bank_k = ((off_k.saturating_mul(elem_bytes) / word_bytes) % banks) as u32;
                if bank_k == bank_i {
                    seen_earlier = true;
                    break;
                }
            }
            k += 1;
        }
        if seen_earlier {
            i += 1;
            continue;
        }

        let mut way: u32 = 1;
        let mut j: u32 = i + 1;
        while j < count {
            let (rj, cj) = match axis {
                AccessAxis::Row => (outer, inner_start + j),
                AccessAxis::Col => (inner_start + j, outer),
            };
            if let Some(off_j) = layout.offset(rj, cj) {
                let word_j = off_j.saturating_mul(elem_bytes) / word_bytes;
                let bank_j = (word_j % banks) as u32;
                if bank_j == bank_i {
                    let mut dup = false;
                    let mut m: u32 = i;
                    while m < j {
                        let (rm, cm) = match axis {
                            AccessAxis::Row => (outer, inner_start + m),
                            AccessAxis::Col => (inner_start + m, outer),
                        };
                        if let Some(off_m) = layout.offset(rm, cm) {
                            let word_m = off_m.saturating_mul(elem_bytes) / word_bytes;
                            if word_m == word_j {
                                dup = true;
                                break;
                            }
                        }
                        m += 1;
                    }
                    if !dup {
                        way += 1;
                    }
                }
            }
            j += 1;
        }
        if way > worst_way {
            worst_way = way;
            worst_bank = bank_i;
        }
        i += 1;
    }
    (worst_way, worst_bank)
}

/// Statically verifies that warp/wavefront accesses along `axis` hit distinct shared-memory banks
/// (1-way = conflict-free; same-word broadcasts do not conflict).
///
/// Returns an unforgeable [`ConflictFreeProof`] on success or the worst [`BankConflict`] found.
pub const fn check_bank_conflicts(
    layout: Layout,
    elem_bytes: u32,
    axis: AccessAxis,
    cfg: BankConfig,
) -> Result<ConflictFreeProof, BankConflict> {
    if layout.rows == 0
        || layout.cols == 0
        || elem_bytes == 0
        || cfg.banks <= 1
        || cfg.word_bytes == 0
        || cfg.warp_lanes <= 1
    {
        return Ok(ConflictFreeProof { _private: () });
    }

    let (outer_dim, inner_dim) = match axis {
        AccessAxis::Row => (layout.rows, layout.cols),
        AccessAxis::Col => (layout.cols, layout.rows),
    };

    let mut worst_way: u32 = 1;
    let mut worst_bank: u32 = 0;

    let mut outer: u32 = 0;
    while outer < outer_dim {
        let mut inner_start: u32 = 0;
        while inner_start < inner_dim {
            let remaining = inner_dim - inner_start;
            let count = if remaining < cfg.warp_lanes { remaining } else { cfg.warp_lanes };
            let (way, bank) =
                check_warp_transaction(layout, elem_bytes as usize, axis, cfg, outer, inner_start, count);
            if way > worst_way {
                worst_way = way;
                worst_bank = bank;
            }
            inner_start = inner_start.saturating_add(cfg.warp_lanes);
        }
        outer += 1;
    }

    if worst_way > 1 {
        Err(BankConflict { access_axis: axis, worst_way, bank: worst_bank })
    } else {
        Ok(ConflictFreeProof { _private: () })
    }
}

/// Read-only 2D tile view backed by a slice, tagged with its [`MemorySpace`] and [`Layout`].
#[derive(Debug, PartialEq, Eq)]
pub struct TileView<'a, T, S: MemorySpace> {
    data: &'a [T],
    layout: Layout,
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
    pub const fn new(data: &'a [T], layout: Layout) -> Option<Self> {
        if data.len() < layout.span_elems() {
            return None;
        }
        Some(Self { data, layout, _space: PhantomData })
    }

    /// Returns the tile's [`Layout`].
    #[inline]
    pub const fn layout(&self) -> Layout {
        self.layout
    }

    /// Logical row count.
    #[inline]
    pub const fn rows(&self) -> u32 {
        self.layout.rows
    }

    /// Logical column count.
    #[inline]
    pub const fn cols(&self) -> u32 {
        self.layout.cols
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

    /// Returns a transposed view over the same backing memory.
    #[inline]
    pub const fn transpose(self) -> Self {
        Self { data: self.data, layout: self.layout.transpose(), _space: PhantomData }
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
    layout: Layout,
    stage: u8,
}

impl<'a, T> AsyncCopyToken<'a, T> {
    /// Pipeline stage index associated with this async copy.
    #[inline]
    pub const fn stage(&self) -> u8 {
        self.stage
    }

    /// Destination shared-memory layout.
    #[inline]
    pub const fn layout(&self) -> Layout {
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
/// [`TileView::get`] reads back exact logical `(r, c)` elements after [`AsyncCopyToken::wait`]).
/// Returns `None` if `src` or `dst` is smaller than `layout.span_elems()`.
pub fn start_async_copy<'a, T: Copy>(
    src: &[T],
    dst: &'a mut [T],
    layout: Layout,
    stage: u8,
) -> Option<AsyncCopyToken<'a, T>> {
    let span = layout.span_elems();
    if src.len() < span || dst.len() < span {
        return None;
    }
    if layout.swizzle.is_none() {
        dst[..span].copy_from_slice(&src[..span]);
    } else {
        for r in 0..layout.rows {
            for c in 0..layout.cols {
                let src_idx = (r as usize)
                    .checked_mul(layout.row_stride as usize)?
                    .checked_add((c as usize).checked_mul(layout.col_stride as usize)?)?;
                let dst_idx = layout.offset(r, c)?;
                dst[dst_idx] = *src.get(src_idx)?;
            }
        }
    }
    Some(AsyncCopyToken { dst: &dst[..span], layout, stage })
}
