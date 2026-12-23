//! Safe compute primitives: disjoint per-thread output views ([`Out`], [`Chunks`], [`Tiles`]),
//! dispatch geometry & verification ([`Grid`], [`LaunchProof`], [`check_launch`],
//! [`check_launch_covered`]), and phased
//! workgroup shared memory ([`SharedMem`], [`SharedWrite`] → `.barrier()` → [`SharedRead`]) whose
//! typestate prevents read-before-barrier and write-after-barrier at compile time.

use crate::{u64_from_u32, u64_from_usize};
use crate::entry::{EntryDesc, MAX_THREADS, Pod, RawOut, Stage, Thread};
use crate::vec::{UVec2, UVec3, uvec2, uvec3};
use core::cell::Cell;
use core::marker::PhantomData;
use core::ops::Range;

/// A 3D compute dispatch grid: `groups` workgroups, each of `threads` threads.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Grid {
    pub groups: UVec3,
    pub threads: UVec3,
}

impl Grid {
    /// Creates a grid of `groups` workgroups, each of size `threads`.
    #[inline]
    pub const fn new(groups: UVec3, threads: UVec3) -> Self {
        Self { groups, threads }
    }

    /// Creates a 1D grid covering at least `n` invocations using `threads` threads per workgroup.
    /// A zero workgroup axis is retained for launch validation to reject.
    #[inline]
    pub const fn cover(n: u32, threads: u32) -> Self {
        let groups_x = if threads == 0 { 0 } else { crate::ceil_div(n, threads) };
        Self {
            groups: uvec3(groups_x, 1, 1),
            threads: uvec3(threads, 1, 1),
        }
    }

    /// Creates a 2D grid covering at least `w × h` invocations using `threads` per workgroup.
    /// A zero workgroup axis is retained for launch validation to reject.
    #[inline]
    pub const fn cover_2d(w: u32, h: u32, threads: UVec2) -> Self {
        let gx = if threads.x == 0 { 0 } else { crate::ceil_div(w, threads.x) };
        let gy = if threads.y == 0 { 0 } else { crate::ceil_div(h, threads.y) };
        Self {
            groups: uvec3(gx, gy, 1),
            threads: uvec3(threads.x, threads.y, 1),
        }
    }

    /// Total threads along each axis, or None if a coordinate would wrap.
    #[inline]
    pub const fn total_threads(self) -> Option<UVec3> {
        let Some(x) = self.groups.x.checked_mul(self.threads.x) else { return None };
        let Some(y) = self.groups.y.checked_mul(self.threads.y) else { return None };
        let Some(z) = self.groups.z.checked_mul(self.threads.z) else { return None };
        Some(uvec3(x, y, z))
    }

    /// Workgroup volume, saturated for diagnostics of oversized groups.
    #[inline]
    pub const fn workgroup_size(self) -> u64 {
        (u64_from_u32(self.threads.x) * u64_from_u32(self.threads.y)).saturating_mul(u64_from_u32(self.threads.z))
    }

    /// Number of invocations, saturated at `u64::MAX`. Launch validation
    /// separately rejects overflowing coordinates and volumes.
    #[inline]
    pub const fn thread_count(self) -> u64 {
        let groups = (u64_from_u32(self.groups.x) * u64_from_u32(self.groups.y)).saturating_mul(u64_from_u32(self.groups.z));
        groups.saturating_mul(self.workgroup_size())
    }

    #[inline]
    const fn checked_thread_count(self) -> Option<u64> {
        let Some(tot) = self.total_threads() else { return None };
        (u64_from_u32(tot.x) * u64_from_u32(tot.y)).checked_mul(u64_from_u32(tot.z))
    }
}

/// Disjoint 1D chunk partition: thread `i = t.global().x` exclusively owns `[i * N .. (i + 1) * N]`.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Chunks<const N: usize>;

impl<const N: usize> Chunks<N> {
    #[inline]
    pub const fn new() -> Self {
        Self
    }

    /// The disjoint range owned by a first-row thread, if representable and nonempty.
    #[inline]
    pub const fn range_for(&self, t: &Thread) -> Option<Range<usize>> {
        let g = t.global();
        if N == 0 || g.y != 0 || g.z != 0 { return None; }
        let Some(start) = crate::usize_from_u32(g.x).checked_mul(N) else { return None };
        let Some(end) = start.checked_add(N) else { return None };
        Some(start..end)
    }

    /// Minimum output buffer length required so every thread in `grid` stays in bounds.
    #[inline]
    pub const fn required_len(&self, grid: Grid) -> Option<usize> {
        if N == 0 { return None; }
        let Some(total) = grid.total_threads() else { return None };
        crate::usize_from_u32(total.x).checked_mul(N)
    }
}

/// Disjoint 2D tile partition: thread `(gx, gy)` exclusively owns the `W × H` tile starting at
/// `(gx * W, gy * H)`.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct Tiles<const W: u32, const H: u32>;

impl<const W: u32, const H: u32> Tiles<W, H> {
    #[inline]
    pub const fn new() -> Self {
        Self
    }

    /// Top-left pixel origin of the tile owned by `t`.
    #[inline]
    pub const fn origin_for(&self, t: &Thread) -> Option<UVec2> {
        let g = t.global();
        if W == 0 || H == 0 || g.z != 0 { return None; }
        let Some(x) = g.x.checked_mul(W) else { return None };
        let Some(y) = g.y.checked_mul(H) else { return None };
        Some(uvec2(x, y))
    }

    /// Row-major buffer index for local tile offset `(lx, ly)` in an image of `width × height`.
    /// Returns `None` if `(lx, ly)` is outside `[0..W) × [0..H)` or the pixel lies outside the image.
    #[inline]
    pub const fn index_for(&self, t: &Thread, lx: u32, ly: u32, width: u32, height: u32) -> Option<usize> {
        if lx >= W || ly >= H {
            return None;
        }
        let Some(origin) = self.origin_for(t) else { return None };
        let px = u64_from_u32(origin.x) + u64_from_u32(lx);
        let py = u64_from_u32(origin.y) + u64_from_u32(ly);
        pixel_index(px, py, width, height)
    }

    /// Minimum output buffer length required for a `width × height` image.
    #[inline]
    pub const fn required_len(&self, width: u32, height: u32) -> Option<usize> {
        if W == 0 || H == 0 { return None; }
        host_index(u64_from_u32(width) * u64_from_u32(height))
    }
}

#[inline]
const fn pixel_index(x: u64, y: u64, width: u32, height: u32) -> Option<usize> {
    if x >= u64_from_u32(width) || y >= u64_from_u32(height) {
        return None;
    }
    host_index(y * u64_from_u32(width) + x)
}

// TryFrom is not const. Guard the narrowing conversion on every host.
#[inline]
const fn host_index(index: u64) -> Option<usize> {
    #[cfg(target_pointer_width = "64")]
    {
        Some(usize::from_le_bytes(index.to_le_bytes()))
    }
    #[cfg(target_pointer_width = "32")]
    {
        let [a, b, c, d, 0, 0, 0, 0] = index.to_le_bytes() else { return None };
        Some(usize::from_le_bytes([a, b, c, d]))
    }
}

/// Reasons a compute launch failed pre-dispatch verification.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum LaunchError {
    NotComputeStage,
    ZeroWorkgroupAxis,
    GridOverflow,
    TooManyThreadsPerGroup { got: u64, max: u32 },
    WorkgroupMismatch { expected: [u32; 3], got: [u32; 3] },
    GridTooSmall { required: usize, actual: u64 },
    /// `required` saturates at `usize::MAX` when the full grid exceeds host addressability.
    OutputTooSmall { required: usize, actual: usize },
}

/// Unforgeable proof token produced by [`check_launch`], [`check_launch_grid`],
/// [`check_launch_covered`], or [`check_launch_entry_covered`] certifying that the dispatch grid
/// and output buffer satisfy all stage and bounds invariants.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct LaunchProof {
    item_count: usize,
    output_len: usize,
    grid: Grid,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<LaunchProof>() == 40);

impl LaunchProof {
    #[inline]
    pub const fn grid(&self) -> Grid {
        self.grid
    }

    /// Logical number of active items proven to be covered by both `grid` and the output buffer.
    ///
    /// For full-grid launches ([`check_launch`] / [`check_launch_grid`]), this equals
    /// `grid.thread_count()`. For tail-guarded launches ([`check_launch_covered`]), threads with
    /// linear index `>= item_count()` are inactive tail threads and must guard writes (e.g. via
    /// [`Out::try_write`] or [`Out::try_write_proven`]).
    #[inline]
    pub const fn item_count(&self) -> usize {
        self.item_count
    }

    #[inline]
    pub const fn output_len(&self) -> usize {
        self.output_len
    }

    /// Returns `true` when `grid.thread_count()` exceeds `item_count()` (i.e. tail threads exist).
    #[inline]
    pub const fn is_tail_guarded(&self) -> bool {
        u64_from_usize(self.item_count) < self.grid.thread_count()
    }

    // Construction checked the full volume in u64. Narrow only active indices,
    // since even a 32-bit host can guard a tail beyond usize::MAX.
    #[inline]
    fn active_index(&self, t: &Thread) -> Option<usize> {
        let tot = self.grid.total_threads()?;
        let g = t.global();
        if g.x >= tot.x || g.y >= tot.y || g.z >= tot.z {
            return None;
        }
        let row = u64::from(g.z) * u64::from(tot.y) + u64::from(g.y);
        let idx = host_index(row * u64::from(tot.x) + u64::from(g.x))?;
        (idx < self.item_count).then_some(idx)
    }
}

const fn check_entry_workgroup(entry: &EntryDesc, grid: Grid) -> Result<(), LaunchError> {
    let Stage::Compute { x, y, z } = entry.stage else {
        return Err(LaunchError::NotComputeStage);
    };
    let got = [grid.threads.x, grid.threads.y, grid.threads.z];
    let expected = [x, y, z];
    if grid.threads.x != x || grid.threads.y != y || grid.threads.z != z {
        return Err(LaunchError::WorkgroupMismatch { expected, got });
    }
    Ok(())
}

pub(crate) const fn check_grid_shape(grid: Grid) -> Result<u64, LaunchError> {
    if grid.threads.x == 0 || grid.threads.y == 0 || grid.threads.z == 0 {
        return Err(LaunchError::ZeroWorkgroupAxis);
    }
    // Even an invalid workgroup with a volume above u64::MAX must be rejected.
    let wg = grid.workgroup_size();
    if wg > u64_from_u32(MAX_THREADS) {
        return Err(LaunchError::TooManyThreadsPerGroup { got: wg, max: MAX_THREADS });
    }
    match grid.checked_thread_count() {
        Some(count) => Ok(count),
        None => Err(LaunchError::GridOverflow),
    }
}

/// Verifies that `grid` matches `entry`'s compute workgroup size, respects [`MAX_THREADS`], and
/// that an output buffer of `output_len` elements covers every invocation in `grid`.
pub const fn check_launch(entry: &EntryDesc, grid: Grid, output_len: usize) -> Result<LaunchProof, LaunchError> {
    if let Err(e) = check_entry_workgroup(entry, grid) {
        return Err(e);
    }
    check_launch_grid(grid, output_len)
}

/// Verifies grid validity (`threads` non-zero, `<= MAX_THREADS`) and that `output_len` is at
/// least `grid.thread_count()`.
pub const fn check_launch_grid(grid: Grid, output_len: usize) -> Result<LaunchProof, LaunchError> {
    let required = match check_grid_shape(grid) {
        Ok(count) => count,
        Err(e) => return Err(e),
    };
    let Some(item_count) = host_index(required) else {
        return Err(LaunchError::OutputTooSmall { required: usize::MAX, actual: output_len });
    };
    if output_len < item_count {
        return Err(LaunchError::OutputTooSmall { required: item_count, actual: output_len });
    }
    Ok(LaunchProof { grid, item_count, output_len })
}

/// Verifies a tail-guarded covered launch: `grid` is valid (`threads` non-zero, `<= MAX_THREADS`),
/// `grid.thread_count() >= item_count`, and `output_len >= item_count`.
///
/// Designed for kernels launched with [`Grid::cover`] and guarded writes ([`Out::try_write`] or
/// [`Out::try_write_proven`]) on non-workgroup-multiple lengths without caller padding.
pub const fn check_launch_covered(
    grid: Grid,
    item_count: usize,
    output_len: usize,
) -> Result<LaunchProof, LaunchError> {
    let threads = match check_grid_shape(grid) {
        Ok(count) => count,
        Err(e) => return Err(e),
    };
    if threads < u64_from_usize(item_count) {
        return Err(LaunchError::GridTooSmall { required: item_count, actual: threads });
    }
    if output_len < item_count {
        return Err(LaunchError::OutputTooSmall { required: item_count, actual: output_len });
    }
    Ok(LaunchProof { grid, item_count, output_len })
}

/// Verifies that `grid` matches `entry`'s compute workgroup size and satisfies
/// [`check_launch_covered`] for `item_count` and `output_len`.
pub const fn check_launch_entry_covered(
    entry: &EntryDesc,
    grid: Grid,
    item_count: usize,
    output_len: usize,
) -> Result<LaunchProof, LaunchError> {
    if let Err(e) = check_entry_workgroup(entry, grid) {
        return Err(e);
    }
    check_launch_covered(grid, item_count, output_len)
}

/// Safe disjoint per-thread output view backed by a [`RawOut<T>`].
///
/// Host views are single-threaded because [`RawOut`] contains cells. Device kernels
/// must use one consistent partition (including dimensions) per output per launch.
/// 1D operations admit only the first row and 2D operations only the first plane.
pub struct Out<'a, T: Pod> {
    raw: &'a RawOut<T>,
}

impl<'a, T: Pod> Out<'a, T> {
    /// Wraps a [`RawOut<T>`] as a safe disjoint per-thread output view.
    #[inline]
    pub const fn new(raw: &'a RawOut<T>) -> Self {
        Self { raw }
    }

    /// Creates a safe disjoint output view directly from a host mutable slice.
    #[inline]
    pub fn from_slice(slice: &'a mut [T]) -> Self {
        Self { raw: RawOut::from_slice(slice) }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.raw.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.raw.is_empty()
    }

    /// Writes at the thread's 1D index, returning false outside the first row or output.
    #[inline]
    pub fn write(&self, t: &Thread, value: T) -> bool {
        self.try_write(t, value)
    }

    /// Writes `value` at this thread's 1D index `t.global().x` if in bounds, returning whether the
    /// write occurred (convenient for tail-padded grids from [`Grid::cover`]).
    #[inline]
    pub fn try_write(&self, t: &Thread, value: T) -> bool {
        let g = t.global();
        let Some(i) = host_index(u64::from(g.x)) else { return false };
        if g.y != 0 || g.z != 0 || i >= self.raw.len() {
            return false;
        }
        // SAFETY: Only (i, 0, 0) accesses this in-bounds slot in the 1D partition.
        unsafe { self.raw.write(i, value) };
        true
    }

    /// Reads the thread's own 1D element when inside the first row and output.
    #[inline]
    pub fn read(&self, t: &Thread) -> Option<T> {
        let g = t.global();
        let i = host_index(u64::from(g.x))?;
        if g.y != 0 || g.z != 0 || i >= self.raw.len() {
            return None;
        }
        // SAFETY: Only (i, 0, 0) writes this in-bounds slot in the 1D partition.
        Some(unsafe { self.raw.read(i) })
    }

    /// Writes `value` at this thread's 2D index `(t.global().x, t.global().y)` in an image of
    /// `width × height`, returning `false` if outside bounds.
    #[inline]
    pub fn write_2d(&self, t: &Thread, width: u32, height: u32, value: T) -> bool {
        let g = t.global();
        if g.z != 0 {
            return false;
        }
        let Some(idx) = pixel_index(u64::from(g.x), u64::from(g.y), width, height) else {
            return false;
        };
        if idx >= self.raw.len() {
            return false;
        }
        // SAFETY: z is zero and x < width, so y * width + x is injective at this width.
        unsafe { self.raw.write(idx, value) };
        true
    }

    /// Writes `value` at `offset` within this thread's exclusive [`Chunks<N>`] slice.
    #[inline]
    pub fn write_chunk<const N: usize>(&self, t: &Thread, chunks: Chunks<N>, offset: usize, value: T) -> bool {
        if offset >= N {
            return false;
        }
        let Some(range) = chunks.range_for(t) else { return false };
        let idx = range.start + offset;
        if idx >= self.raw.len() {
            return false;
        }
        // SAFETY: The offset lies within a checked, disjoint first-row chunk.
        unsafe { self.raw.write(idx, value) };
        true
    }

    /// Writes `value` at local offset `(lx, ly)` within this thread's exclusive [`Tiles<W, H>`]
    /// tile in an image of `width × height`.
    #[inline]
    pub fn write_tile<const W: u32, const H: u32>(
        &self,
        t: &Thread,
        tiles: Tiles<W, H>,
        lx: u32,
        ly: u32,
        width: u32,
        height: u32,
        value: T,
    ) -> bool {
        let Some(idx) = tiles.index_for(t, lx, ly, width, height) else {
            return false;
        };
        if idx >= self.raw.len() {
            return false;
        }
        // SAFETY: z is zero. With fixed tile dimensions and row width, index_for
        // accepts only pixels within this lane's disjoint tile and the image.
        unsafe { self.raw.write(idx, value) };
        true
    }

    /// Writes `value` at the linear index guaranteed by a [`LaunchProof`].
    #[inline]
    pub fn write_proven(&self, t: &Thread, proof: &LaunchProof, value: T) -> bool {
        self.try_write_proven(t, proof, value)
    }

    /// Writes `value` at the linear index guaranteed by a [`LaunchProof`] when the thread is an
    /// active item (`idx < proof.item_count()`), returning `false` for tail threads from
    /// [`check_launch_covered`] / [`Grid::cover`].
    #[inline]
    pub fn try_write_proven(&self, t: &Thread, proof: &LaunchProof, value: T) -> bool {
        let Some(idx) = proof.active_index(t) else {
            return false;
        };
        if idx >= proof.output_len || idx >= self.raw.len() {
            return false;
        }
        // SAFETY: Every thread's 3D global coordinate maps injectively to `idx`, and
        // `idx < proof.item_count <= proof.output_len` is checked above.
        unsafe { self.raw.write(idx, value) };
        true
    }
}

#[test]
fn lower_dimensional_partitions_exclude_other_planes() {
    let pos = uvec3(0, 0, 1);
    let t = Thread::new_for_tests(pos, uvec3(0, 0, 0), pos);
    assert_eq!(Chunks::<1>.range_for(&t), None);
    assert_eq!(Tiles::<1, 1>.origin_for(&t), None);
    assert_eq!(Tiles::<1, 1>.index_for(&t, 0, 0, 1, 1), None);
}

#[test]
fn overflowing_chunk_end_cannot_alias_an_earlier_chunk() {
    let pos = uvec3(1, 0, 0);
    let t = Thread::new_for_tests(pos, pos, uvec3(0, 0, 0));
    assert_eq!(Chunks::<{ usize::MAX }>::new().range_for(&t), None);
}

#[test]
fn overflowing_tile_coordinates_stay_outside_the_image() {
    let pos = uvec3(1 << 31, 0, 0);
    let t = Thread::new_for_tests(pos, uvec3(0, 0, 0), pos);
    assert_eq!(Tiles::<2, 1>::new().index_for(&t, 0, 0, 1, 1), None);
    let pos = uvec3(u32::MAX / 3, 0, 0);
    let t = Thread::new_for_tests(pos, uvec3(0, 0, 0), pos);
    assert_eq!(Tiles::<3, 1>::new().index_for(&t, 1, 0, 1, 1), None);
}

#[test]
fn large_image_row_cannot_alias_pixel_zero() {
    let pos = uvec3(0, 65536, 0);
    let t = Thread::new_for_tests(pos, uvec3(0, 0, 0), pos);
    let mut output = [7u32];
    assert!(!Out::from_slice(&mut output).write_2d(&t, 65536, 65537, 42));
    assert_eq!(output, [7]);
}

#[test]
#[cfg(target_pointer_width = "32")]
fn full_grid_larger_than_usize_cannot_report_zero_required() {
    let grid = Grid::new(uvec3(65536, 65536, 1), uvec3(1, 1, 1));
    assert_eq!(
        check_launch_grid(grid, 0),
        Err(LaunchError::OutputTooSmall { required: usize::MAX, actual: 0 })
    );
}

#[test]
fn proven_tail_beyond_u32_cannot_overwrite_the_first_item() -> Result<(), LaunchError> {
    let grid = Grid::new(uvec3(65536, 65536, 2), uvec3(1, 1, 1));
    let proof = check_launch_covered(grid, 1, 1)?;
    let pos = uvec3(0, 0, 1);
    let t = Thread::new_for_tests(pos, uvec3(0, 0, 0), pos);
    let mut output = [7u32];
    assert!(!Out::from_slice(&mut output).try_write_proven(&t, &proof, 42));
    assert_eq!(output, [7]);
    Ok(())
}

#[test]
fn oversized_workgroup_cannot_wrap_to_zero() {
    let grid = Grid::new(uvec3(1, 1, 1), uvec3(1 << 24, 1 << 24, 1 << 16));
    assert_eq!(
        check_launch_grid(grid, 0),
        Err(LaunchError::TooManyThreadsPerGroup { got: u64::MAX, max: MAX_THREADS })
    );
}

#[test]
fn wrapped_axis_cannot_prove_an_empty_grid() {
    let grid = Grid::new(uvec3(1 << 31, 1, 1), uvec3(2, 1, 1));
    assert_eq!(grid.thread_count(), 1u64 << 32);
    assert_eq!(check_launch_grid(grid, 0), Err(LaunchError::GridOverflow));
}

#[test]
fn wrapped_volume_cannot_prove_an_empty_grid() {
    let grid = Grid::new(uvec3(1 << 24, 1 << 24, 1 << 16), uvec3(1, 1, 1));
    assert_eq!(grid.thread_count(), u64::MAX);
    assert_eq!(check_launch_grid(grid, 0), Err(LaunchError::GridOverflow));
}

/// Workgroup-shared memory array of `N` elements of `T`. Each handle permits only its
/// current phase's operations. The CPU dispatcher orders the phases across all lanes.
pub struct SharedMem<T, const N: usize> {
    slots: [Cell<T>; N],
    init: T,
}

impl<T: Copy, const N: usize> SharedMem<T, N> {
    /// Allocates stack/workgroup shared memory initialized to `init` (zero heap allocations).
    #[inline]
    pub fn new(init: T) -> Self {
        Self { slots: core::array::from_fn(|_| Cell::new(init)), init }
    }

    /// The CPU dispatcher reuses storage, but each workgroup starts with fresh slots.
    pub(crate) fn begin_workgroup(&self) -> SharedWrite<'_, T, N> {
        for slot in &self.slots {
            slot.set(self.init);
        }
        self.begin_write()
    }

    /// Opens a write handle without resetting slots. Callers managing phases manually
    /// must finish using earlier handles before starting a new phase.
    #[inline]
    pub fn begin_write(&self) -> SharedWrite<'_, T, N> {
        SharedWrite { mem: self }
    }

    /// Number of elements in shared memory.
    #[inline]
    pub const fn len(&self) -> usize {
        N
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        N == 0
    }
}

/// Write-only phase of workgroup shared memory: each thread may only write its own slot via
/// [`Self::write_own`], and cannot read any slot until [`Self::barrier`] transitions to
/// [`SharedRead`].
pub struct SharedWrite<'a, T, const N: usize> {
    mem: &'a SharedMem<T, N>,
}

impl<'a, T: Copy, const N: usize> SharedWrite<'a, T, N> {
    /// Writes `val` to this thread's own 1D local slot `t.local().x`.
    #[inline]
    pub fn write_own(&self, t: &Thread, val: T) -> bool {
        let local = t.local();
        if local.y != 0 || local.z != 0 {
            return false;
        }
        let Ok(index) = usize::try_from(local.x) else { return false };
        let Some(slot) = self.mem.slots.get(index) else { return false };
        slot.set(val);
        true
    }

    /// Writes `val` to this thread's own multi-dimensional local slot within `threads`.
    #[inline]
    pub fn write_own_nd(&self, t: &Thread, threads: UVec3, val: T) -> bool {
        let Some(i) = t.local_index(threads) else { return false };
        let Some(slot) = self.mem.slots.get(i) else { return false };
        slot.set(val);
        true
    }

    /// Workgroup barrier: consumes write access and transitions to [`SharedRead`].
    #[inline]
    pub fn barrier(self) -> SharedRead<'a, T, N> {
        workgroup_barrier();
        SharedRead { mem: self.mem }
    }
}

/// Read-only phase of workgroup shared memory: every thread may safely read any slot `0..N`, and
/// cannot write until [`Self::barrier`] transitions back to [`SharedWrite`].
pub struct SharedRead<'a, T, const N: usize> {
    mem: &'a SharedMem<T, N>,
}

impl<'a, T: Copy, const N: usize> SharedRead<'a, T, N> {
    /// Reads slot `idx` written before the preceding barrier.
    #[inline]
    pub fn read(&self, idx: usize) -> Option<T> {
        self.mem.slots.get(idx).map(Cell::get)
    }

    /// Bounds-checked read returning `None` if `idx >= N`.
    #[inline]
    pub fn try_read(&self, idx: usize) -> Option<T> {
        self.read(idx)
    }

    #[inline]
    pub const fn len(&self) -> usize {
        N
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        N == 0
    }

    /// Workgroup barrier: consumes read access and transitions back to [`SharedWrite`] for
    /// multi-pass algorithms (e.g. parallel reductions / scans).
    #[inline]
    pub fn barrier(self) -> SharedWrite<'a, T, N> {
        workgroup_barrier();
        SharedWrite { mem: self.mem }
    }
}

/// Device workgroup memory/execution barrier marker (no-op on single-threaded deterministic CPU
/// phase runner; lowered to `threadgroup_barrier` / `workgroupBarrier` on device).
#[inline(never)]
pub fn workgroup_barrier() {
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Declares a fixed-size workgroup-shared on-chip SRAM array inside a `#[gpu::kernel(..., ir)]`.
///
/// Use either type-annotated or turbofish form:
/// ```ignore
/// let mut s_re: [f32; 128] = workgroup_shared();
/// let mut tile = workgroup_shared::<Vec4, 64>();
/// ```
///
/// - On **Metal (MSL)**, lowers directly to `threadgroup <T> <name>[N];` inside the kernel.
/// - On **WGSL**, hoists to module-scope `var<workgroup> <name>: array<T, N>;`.
/// - On **CPU**, returns a zero-initialized `[T; N]` array so the exact same pure-Rust kernel
///   compiles and type-checks with zero `unsafe`.
#[inline]
pub fn workgroup_shared<T: Copy + Default, const N: usize>() -> [T; N] {
    [T::default(); N]
}

// ===========================================================================
// Dex-Style Typed Index Sets (`IndexSet`, `RangeIx`, `ProdIx`, `TiledIx`, `IxSlice`)
// & Write-Once Destination-Passing Style (`DpsOut`)
// ===========================================================================

/// Dex-style finite typed index set with a bijective ordinal mapping `0..Self::LEN`.
///
/// Indexing into [`IxSlice`] or [`DpsOut`] with a typed index `I: IndexSet` checks buffer length
/// at construction and validates each ordinal from custom implementations.
pub trait IndexSet: Copy + Eq + core::fmt::Debug {
    /// Cardinality, saturated if a product exceeds the host address space.
    const LEN: usize;

    /// Exact cardinality required to construct a slice, including zero-sized elements.
    const CHECKED_LEN: Option<usize> = Some(Self::LEN);

    /// Maps this typed index injectively into `0..Self::LEN`.
    fn to_ordinal(self) -> usize;

    /// Inverts [`Self::to_ordinal`], returning `Some(ix)` iff `ord < Self::LEN`.
    fn from_ordinal(ord: usize) -> Option<Self>;
}

/// Finite 1D index set `Fin<N> = {0, 1, ..., N - 1}`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RangeIx<const N: usize>(usize);

impl<const N: usize> RangeIx<N> {
    /// Constructs a validated index in `0..N`, returning `None` if `i >= N`.
    #[inline]
    pub const fn new(i: usize) -> Option<Self> {
        if i < N {
            Some(Self(i))
        } else {
            None
        }
    }

    /// Underlying ordinal value in `0..N`.
    #[inline]
    pub const fn get(self) -> usize {
        self.0
    }
}

impl<const N: usize> IndexSet for RangeIx<N> {
    const LEN: usize = N;

    #[inline]
    fn to_ordinal(self) -> usize {
        self.0
    }

    #[inline]
    fn from_ordinal(ord: usize) -> Option<Self> {
        Self::new(ord)
    }
}

/// Cartesian product index set `A × B` ordered row-major (`a * B::LEN + b`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct ProdIx<A: IndexSet, B: IndexSet>(pub A, pub B);

impl<A: IndexSet, B: IndexSet> ProdIx<A, B> {
    /// Pairs an `A` coordinate and a `B` coordinate.
    #[inline]
    pub const fn new(a: A, b: B) -> Self {
        Self(a, b)
    }

    /// First (`A`) coordinate.
    #[inline]
    pub const fn first(self) -> A {
        self.0
    }

    /// Second (`B`) coordinate.
    #[inline]
    pub const fn second(self) -> B {
        self.1
    }
}

impl<A: IndexSet, B: IndexSet> IndexSet for ProdIx<A, B> {
    const LEN: usize = A::LEN.saturating_mul(B::LEN);
    const CHECKED_LEN: Option<usize> = match (A::CHECKED_LEN, B::CHECKED_LEN) {
        (Some(a), Some(b)) => a.checked_mul(b),
        (None, Some(_)) | (None, None) | (Some(_), None) => None,
    };

    #[inline]
    fn to_ordinal(self) -> usize {
        // usize::MAX is outside every slice and every representable index set.
        let a = self.0.to_ordinal();
        let b = self.1.to_ordinal();
        if Self::CHECKED_LEN.is_none() || a >= A::LEN || b >= B::LEN {
            return usize::MAX;
        }
        a.saturating_mul(B::LEN).saturating_add(b)
    }

    #[inline]
    fn from_ordinal(ord: usize) -> Option<Self> {
        if B::LEN == 0 || ord >= Self::CHECKED_LEN? {
            return None;
        }
        let a = A::from_ordinal(ord / B::LEN)?;
        let b = B::from_ordinal(ord % B::LEN)?;
        Some(Self(a, b))
    }
}

/// Hierarchical tiled index set `(Outer, Inner)` representing an outer tile coordinate and an
/// intra-tile coordinate (`outer * Inner::LEN + inner`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct TiledIx<Outer: IndexSet, Inner: IndexSet> {
    pub outer: Outer,
    pub inner: Inner,
}

impl<Outer: IndexSet, Inner: IndexSet> TiledIx<Outer, Inner> {
    /// Constructs a tiled index from its `outer` and `inner` coordinates.
    #[inline]
    pub const fn new(outer: Outer, inner: Inner) -> Self {
        Self { outer, inner }
    }

    /// Flat linear ordinal across the tiled space (`outer * Inner::LEN + inner`).
    #[inline]
    pub fn flat_ordinal(self) -> usize {
        self.to_ordinal()
    }
}

impl<Outer: IndexSet, Inner: IndexSet> IndexSet for TiledIx<Outer, Inner> {
    const LEN: usize = ProdIx::<Outer, Inner>::LEN;
    const CHECKED_LEN: Option<usize> = ProdIx::<Outer, Inner>::CHECKED_LEN;

    #[inline]
    fn to_ordinal(self) -> usize {
        ProdIx(self.outer, self.inner).to_ordinal()
    }

    #[inline]
    fn from_ordinal(ord: usize) -> Option<Self> {
        let ProdIx(outer, inner) = ProdIx::<Outer, Inner>::from_ordinal(ord)?;
        Some(Self { outer, inner })
    }
}

/// Read-only slice indexed by a Dex-style [`IndexSet`] `I`.
///
/// Bounds are checked even for custom index sets with invalid ordinals.
#[derive(Debug, PartialEq, Eq)]
pub struct IxSlice<'a, I: IndexSet, T> {
    data: &'a [T],
    _ix: PhantomData<I>,
}

impl<I: IndexSet, T> Copy for IxSlice<'_, I, T> {}

impl<I: IndexSet, T> Clone for IxSlice<'_, I, T> {
    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

impl<'a, I: IndexSet, T> IxSlice<'a, I, T> {
    /// Wraps `data[..I::LEN]` if `data.len() >= I::LEN`.
    #[inline]
    pub fn new(data: &'a [T]) -> Option<Self> {
        if I::CHECKED_LEN? != I::LEN { return None; }
        let prefix = data.get(..I::LEN)?;
        Some(Self { data: prefix, _ix: PhantomData })
    }

    /// Number of elements covered by index set `I`.
    #[inline]
    pub const fn len(&self) -> usize {
        I::LEN
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        I::LEN == 0
    }

    /// Underlying prefix slice of exact length `I::LEN`.
    #[inline]
    pub const fn as_slice(&self) -> &'a [T] {
        self.data
    }

    /// Reads a typed index if its ordinal belongs to this slice.
    #[inline]
    pub fn get(&self, ix: I) -> Option<&'a T> {
        self.data.get(ix.to_ordinal())
    }

    /// Copies a typed index if its ordinal belongs to this slice.
    #[inline]
    pub fn get_copy(&self, ix: I) -> Option<T>
    where
        T: Copy,
    {
        self.get(ix).copied()
    }
}

/// Write-once Destination-Passing Style (DPS) output view indexed by a Dex-style [`IndexSet`] `I`.
///
/// Buffer length `>= I::LEN` is verified once at construction. Marked `#[cfg_attr(blaze, blaze::linear)]`
/// and `#[must_use]` so every producer consumes and seals the destination via [`Self::fill_with`],
/// [`Self::finish`], or [`Self::finish_ix`] with zero heap allocations and zero `unsafe`.
#[must_use = "DPS destination buffer must be finalized with .fill_with(...), .finish(), or .finish_ix()"]
#[cfg_attr(blaze, blaze::linear)]
#[derive(Debug)]
pub struct DpsOut<'a, I: IndexSet, T> {
    buf: &'a mut [T],
    written: usize,
    _ix: PhantomData<I>,
}

impl<'a, I: IndexSet, T> DpsOut<'a, I, T> {
    /// Creates a checked DPS destination covering `buf[..I::LEN]`, returning `None` if
    /// `buf.len() < I::LEN`.
    #[inline]
    pub fn new(buf: &'a mut [T]) -> Option<Self> {
        if I::CHECKED_LEN? != I::LEN { return None; }
        let prefix = buf.get_mut(..I::LEN)?;
        Some(Self { buf: prefix, written: 0, _ix: PhantomData })
    }

    /// Number of elements in the destination index set `I`.
    #[inline]
    pub const fn len(&self) -> usize {
        I::LEN
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        I::LEN == 0
    }

    /// Number of [`Self::write_at`] writes performed so far.
    #[inline]
    pub const fn writes_recorded(&self) -> usize {
        self.written
    }

    /// Writes `val` at typed coordinate `ix`.
    #[inline]
    pub fn write_at(&mut self, ix: I, val: T) -> bool {
        let Some(dst) = self.buf.get_mut(ix.to_ordinal()) else { return false };
        *dst = val;
        self.written = self.written.saturating_add(1);
        true
    }

    /// Deterministically fills every coordinate `ix` in `I` (in ordinal order `0..I::LEN`) using
    /// `f(ix)` and seals the destination into a read-only slice.
    #[inline]
    pub fn fill_with(self, mut f: impl FnMut(I) -> T) -> &'a [T] {
        for (ord, dst) in self.buf.iter_mut().enumerate() {
            if let Some(ix) = I::from_ordinal(ord) {
                *dst = f(ix);
            }
        }
        &*self.buf
    }

    /// Seals this DPS destination into a read-only slice of exact length `I::LEN`.
    #[inline]
    pub fn finish(self) -> &'a [T] {
        &*self.buf
    }

    /// Seals this DPS destination into a typed read-only [`IxSlice<'a, I, T>`] for zero-copy
    /// downstream consumption.
    #[inline]
    pub fn finish_ix(self) -> IxSlice<'a, I, T> {
        IxSlice { data: &*self.buf, _ix: PhantomData }
    }
}
