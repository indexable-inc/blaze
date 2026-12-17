//! Deterministic `#![no_std]` CPU host GPU simulator:
//! - [`dispatch_compute`] runs any `#[gpu::kernel]` function across a [`Grid`] on CPU.
//! - [`dispatch_workgroup_2phase`] simulates phased [`SharedWrite`] → `.barrier()` → [`SharedRead`]
//!   workgroup execution deterministically across all threads in each workgroup.
//! - [`eval_quad_2x2`] and [`rasterize_triangles`] evaluate 2×2 fragment quads with real
//!   `dpdx`, `dpdy`, `fwidth`, perspective-correct interpolation, depth testing, and `discard`
//!   into caller-owned slices with zero heap allocations and zero global mutable state.

#![forbid(unsafe_code)]

use crate::compute::{DpsOut, Grid, IndexSet, IxSlice, LaunchError, SharedMem, SharedRead, SharedWrite, check_grid_shape};
use crate::entry::{InstanceIndex, Position, Thread, VertexIndex};
use crate::math::{abs, ceil, floor};
use crate::schedule::{BoundKernel, FlattenVersion, ScheduleError};
use crate::vec::{Vec2, Vec3, Vec4, uvec3, vec3, vec4};
use crate::worklist::{Monoid, reduce_seq, reduce_tree};

/// Executes `kernel` deterministically for every thread in `grid`, in workgroup order
/// (`z`, `y`, `x`) and local thread order (`z`, `y`, `x`).
///
/// Any `#[gpu::kernel]` function can be called directly inside the closure:
/// ```ignore
/// gpu::cpu::dispatch_compute(grid, |t| my_kernel(t, &uniforms, out))?;
/// ```
pub fn dispatch_compute(grid: Grid, mut kernel: impl FnMut(Thread)) -> Result<(), LaunchError> {
    // A checked volume also proves every group * size + local coordinate fits.
    if check_grid_shape(grid)? == 0 {
        return Ok(());
    }
    for gz in 0..grid.groups.z {
        for gy in 0..grid.groups.y {
            for gx in 0..grid.groups.x {
                let group = uvec3(gx, gy, gz);
                for lz in 0..grid.threads.z {
                    for ly in 0..grid.threads.y {
                        for lx in 0..grid.threads.x {
                            let local = uvec3(lx, ly, lz);
                            let global = uvec3(
                                gx * grid.threads.x + lx,
                                gy * grid.threads.y + ly,
                                gz * grid.threads.z + lz,
                            );
                            kernel(Thread::new(global, local, group, grid.threads));
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// Executes a two-phase workgroup compute kernel with phased shared memory:
/// for each workgroup in `grid`, runs `write_phase` for every thread in the workgroup,
/// synchronizes with `.barrier()`, and then runs `read_phase` for every thread in the workgroup.
pub fn dispatch_workgroup_2phase<T: Copy, const N: usize>(
    grid: Grid,
    shared: &SharedMem<T, N>,
    mut write_phase: impl FnMut(&Thread, &SharedWrite<'_, T, N>),
    mut read_phase: impl FnMut(&Thread, &SharedRead<'_, T, N>),
) -> Result<(), LaunchError> {
    // A checked volume also proves every group * size + local coordinate fits.
    if check_grid_shape(grid)? == 0 {
        return Ok(());
    }
    for gz in 0..grid.groups.z {
        for gy in 0..grid.groups.y {
            for gx in 0..grid.groups.x {
                let group = uvec3(gx, gy, gz);
                let writer = shared.begin_workgroup();
                for lz in 0..grid.threads.z {
                    for ly in 0..grid.threads.y {
                        for lx in 0..grid.threads.x {
                            let local = uvec3(lx, ly, lz);
                            let global = uvec3(
                                gx * grid.threads.x + lx,
                                gy * grid.threads.y + ly,
                                gz * grid.threads.z + lz,
                            );
                            let t = Thread::new(global, local, group, grid.threads);
                            write_phase(&t, &writer);
                        }
                    }
                }
                let reader = writer.barrier();
                for lz in 0..grid.threads.z {
                    for ly in 0..grid.threads.y {
                        for lx in 0..grid.threads.x {
                            let local = uvec3(lx, ly, lz);
                            let global = uvec3(
                                gx * grid.threads.x + lx,
                                gy * grid.threads.y + ly,
                                gz * grid.threads.z + lz,
                            );
                            let t = Thread::new(global, local, group, grid.threads);
                            read_phase(&t, &reader);
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

#[test]
fn dispatch_rejects_wrapped_coordinates_before_running_kernel() {
    let grid = Grid::new(uvec3(1 << 31, 1, 1), uvec3(2, 1, 1));
    assert_eq!(dispatch_compute(grid, |_| panic!("kernel ran")), Err(LaunchError::GridOverflow));
}

#[test]
fn phased_dispatch_rejects_wrapped_local_indices_before_writes() {
    let grid = Grid::new(uvec3(1, 1, 1), uvec3(65536, 65536, 1));
    let result = dispatch_workgroup_2phase(grid, &SharedMem::<u32, 1>::new(0), |_, _| panic!("writer ran"), |_, _| {});
    assert!(matches!(result, Err(LaunchError::TooManyThreadsPerGroup { .. })));
}

#[test]
fn subgroup_ids_span_rows_and_planes_and_restart_per_group() {
    let grid = Grid::new(uvec3(2, 1, 1), uvec3(8, 8, 2));
    let mut lane = 0u32;
    dispatch_compute(grid, |t| {
        assert_eq!(t.subgroup_id_uniform().into_inner(), (lane % 128) / 32);
        lane += 1;
    }).expect("valid grid");
    assert_eq!(lane, 256);
}

#[test]
fn partial_writes_do_not_leak_across_workgroups() {
    let shared = SharedMem::<u32, 2>::new(17);
    let grid = Grid::new(uvec3(2, 1, 1), uvec3(2, 1, 1));
    dispatch_workgroup_2phase(
        grid,
        &shared,
        |t, w| {
            if t.group().x == t.local().x {
                w.write_own(t, t.global().x);
            }
        },
        |t, r| {
            let expected = if t.group().x == 0 { [0, 17] } else { [17, 3] };
            assert_eq!([r.read(0), r.read(1)], expected.map(Some));
        },
    ).expect("valid phased grid");
}

/// Types that support screen-space finite-difference derivatives (`dpdx`, `dpdy`, `fwidth`) across
/// a 2×2 fragment quad.
pub trait QuadDeriv: Copy {
    fn sub_deriv(self, other: Self) -> Self;
    fn abs_deriv(self) -> Self;
    fn add_deriv(self, other: Self) -> Self;
}

impl QuadDeriv for f32 {
    #[inline]
    fn sub_deriv(self, other: Self) -> Self {
        self - other
    }
    #[inline]
    fn abs_deriv(self) -> Self {
        abs(self)
    }
    #[inline]
    fn add_deriv(self, other: Self) -> Self {
        self + other
    }
}

impl QuadDeriv for Vec2 {
    #[inline]
    fn sub_deriv(self, other: Self) -> Self {
        self - other
    }
    #[inline]
    fn abs_deriv(self) -> Self {
        self.abs()
    }
    #[inline]
    fn add_deriv(self, other: Self) -> Self {
        self + other
    }
}

impl QuadDeriv for Vec3 {
    #[inline]
    fn sub_deriv(self, other: Self) -> Self {
        self - other
    }
    #[inline]
    fn abs_deriv(self) -> Self {
        self.abs()
    }
    #[inline]
    fn add_deriv(self, other: Self) -> Self {
        self + other
    }
}

impl QuadDeriv for Vec4 {
    #[inline]
    fn sub_deriv(self, other: Self) -> Self {
        self - other
    }
    #[inline]
    fn abs_deriv(self) -> Self {
        self.abs()
    }
    #[inline]
    fn add_deriv(self, other: Self) -> Self {
        self + other
    }
}

/// Values across the 4 lanes of a 2×2 fragment quad: `[TL (0,0), TR (1,0), BL (0,1), BR (1,1)]`.
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct Quad<T>(pub [T; 4]);

impl<T: QuadDeriv> Quad<T> {
    /// Fine horizontal derivative (`TR - TL` on top row, `BR - BL` on bottom row).
    #[inline]
    pub fn dpdx(self) -> Self {
        let dx_top = self.0[1].sub_deriv(self.0[0]);
        let dx_bot = self.0[3].sub_deriv(self.0[2]);
        Self([dx_top, dx_top, dx_bot, dx_bot])
    }

    /// Fine vertical derivative (`BL - TL` on left column, `BR - TR` on right column).
    #[inline]
    pub fn dpdy(self) -> Self {
        let dy_left = self.0[2].sub_deriv(self.0[0]);
        let dy_right = self.0[3].sub_deriv(self.0[1]);
        Self([dy_left, dy_right, dy_left, dy_right])
    }

    /// Screen-space filter width: `abs(dpdx) + abs(dpdy)`.
    #[inline]
    pub fn fwidth(self) -> Self {
        let dx = self.dpdx();
        let dy = self.dpdy();
        Self([
            dx.0[0].abs_deriv().add_deriv(dy.0[0].abs_deriv()),
            dx.0[1].abs_deriv().add_deriv(dy.0[1].abs_deriv()),
            dx.0[2].abs_deriv().add_deriv(dy.0[2].abs_deriv()),
            dx.0[3].abs_deriv().add_deriv(dy.0[3].abs_deriv()),
        ])
    }
}

/// Result of shading one fragment lane on CPU.
#[derive(Copy, Clone, Debug, PartialEq)]
pub enum FragOutcome {
    Keep(Vec4),
    Discard,
}

/// Per-lane context passed into CPU fragment evaluation, providing `dpdx`, `dpdy`, and `fwidth`
/// across the 2×2 quad without any global mutable state.
pub struct QuadCtx<'a, V> {
    lanes: &'a [V; 4],
    lane: usize,
}

impl<'a, V> QuadCtx<'a, V> {
    /// Index of this lane in `[0..4]` (`0: TL, 1: TR, 2: BL, 3: BR`).
    #[inline]
    pub const fn lane(&self) -> usize {
        self.lane
    }

    /// This lane's interpolated varying payload.
    #[inline]
    pub fn value(&self) -> &'a V {
        &self.lanes[self.lane]
    }

    /// Fine horizontal derivative (`ddx`) of an expression evaluated over the quad's lanes.
    #[inline]
    pub fn dpdx<T: QuadDeriv>(&self, f: impl Fn(&V) -> T) -> T {
        let left = self.lane & !1;
        let right = self.lane | 1;
        f(&self.lanes[right]).sub_deriv(f(&self.lanes[left]))
    }

    /// Fine vertical derivative (`ddy`) of an expression evaluated over the quad's lanes.
    #[inline]
    pub fn dpdy<T: QuadDeriv>(&self, f: impl Fn(&V) -> T) -> T {
        let top = self.lane & !2;
        let bot = self.lane | 2;
        f(&self.lanes[bot]).sub_deriv(f(&self.lanes[top]))
    }

    /// `abs(dpdx(f)) + abs(dpdy(f))` across the 2×2 quad.
    #[inline]
    pub fn fwidth<T: QuadDeriv>(&self, f: impl Fn(&V) -> T) -> T {
        let dx = self.dpdx(&f).abs_deriv();
        let dy = self.dpdy(&f).abs_deriv();
        dx.add_deriv(dy)
    }
}

/// Evaluates a fragment shader across all 4 lanes of a 2×2 quad, returning `None` for any lane
/// that returned [`FragOutcome::Discard`].
pub fn eval_quad_2x2<V>(
    lanes: &[V; 4],
    mut fs: impl FnMut(&QuadCtx<'_, V>) -> FragOutcome,
) -> [Option<Vec4>; 4] {
    let mut out = [None; 4];
    for (lane, dst) in out.iter_mut().enumerate() {
        let ctx = QuadCtx { lanes, lane };
        *dst = match fs(&ctx) {
            FragOutcome::Keep(c) => Some(c),
            FragOutcome::Discard => None,
        };
    }
    out
}

#[test]
fn infinite_clip_w_cannot_collapse_to_a_visible_vertex() {
    let mut color = [Vec4::default(); 16];
    rasterize_triangles(
        4, 4, 1, 1, &mut color, None,
        |i, _| {
            let p = match i.0 {
                0 => vec4(0.0, 0.0, 0.0, f32::INFINITY),
                1 => vec4(1.0, 1.0, 0.5, 1.0),
                _ => vec4(1.0, -1.0, 0.5, 1.0),
            };
            (Position(p), ())
        },
        |_, _, _, _| (),
        |_, _| panic!("invalid triangle reached fragment shader"),
    );
}

/// Software triangle rasterizer targeting caller-owned `color` (and optional `depth`) buffers
/// with zero heap allocations. Invalid draws (undersized attachments or
/// unrepresentable vertex indices) are rejected before invoking any shader.
///
/// - Draws `triangle_count` triangles (`vertex_index` `0..3 * triangle_count`) for each of
///   `instance_count` instances.
/// - Clips out triangles with non-finite positions, non-positive `w` or degenerate screen area.
/// - Evaluates fragments in aligned 2×2 pixel quads with perspective-correct barycentric
///   interpolation (so helper lanes provide accurate `dpdx`, `dpdy`, `fwidth` at triangle edges!).
/// - Applies `[0.0, 1.0]` depth range and `<` depth test when `depth` is `Some`.
pub fn rasterize_triangles<V: Copy>(
    width: u32,
    height: u32,
    triangle_count: u32,
    instance_count: u32,
    color: &mut [Vec4],
    mut depth: Option<&mut [f32]>,
    vs: impl Fn(VertexIndex, InstanceIndex) -> (Position, V),
    interp: impl Fn(&V, &V, &V, Vec3) -> V,
    mut fs: impl FnMut(Vec4, &QuadCtx<'_, V>) -> FragOutcome,
) {
    if width == 0 || height == 0 || instance_count == 0 || triangle_count > u32::MAX / 3 {
        return;
    }
    let Some(pixel_count) = (width as usize).checked_mul(height as usize) else { return };
    if color.len() < pixel_count || depth.as_ref().is_some_and(|d| d.len() < pixel_count) {
        return;
    }

    let fw = width as f32;
    let fh = height as f32;

    for inst in 0..instance_count {
        let iid = InstanceIndex(inst);
        for tri in 0..triangle_count {
            let base = tri * 3;
            let (p0, v0) = vs(VertexIndex(base), iid);
            let (p1, v1) = vs(VertexIndex(base + 1), iid);
            let (p2, v2) = vs(VertexIndex(base + 2), iid);

            if [p0.0.w, p1.0.w, p2.0.w].iter().any(|&w| !w.is_finite() || w <= 0.0) {
                continue;
            }
            let inv_w0 = 1.0 / p0.0.w;
            let inv_w1 = 1.0 / p1.0.w;
            let inv_w2 = 1.0 / p2.0.w;

            let s0 = vec3((p0.0.x * inv_w0 * 0.5 + 0.5) * fw, (0.5 - p0.0.y * inv_w0 * 0.5) * fh, p0.0.z * inv_w0);
            let s1 = vec3((p1.0.x * inv_w1 * 0.5 + 0.5) * fw, (0.5 - p1.0.y * inv_w1 * 0.5) * fh, p1.0.z * inv_w1);
            let s2 = vec3((p2.0.x * inv_w2 * 0.5 + 0.5) * fw, (0.5 - p2.0.y * inv_w2 * 0.5) * fh, p2.0.z * inv_w2);

            let area = edge_fn(s0.x, s0.y, s1.x, s1.y, s2.x, s2.y);
            if !area.is_finite() || abs(area) < 1e-8
                || !s0.z.is_finite() || !s1.z.is_finite() || !s2.z.is_finite()
            {
                continue;
            }
            let inv_area = 1.0 / area;

            // The final two-pixel step can pass the edge by one on odd framebuffers.
            let min_x = (floor(s0.x.min(s1.x).min(s2.x)) as i64).clamp(0, i64::from(width) - 1) & !1;
            let max_x = (ceil(s0.x.max(s1.x).max(s2.x)) as i64).clamp(0, i64::from(width));
            let min_y = (floor(s0.y.min(s1.y).min(s2.y)) as i64).clamp(0, i64::from(height) - 1) & !1;
            let max_y = (ceil(s0.y.max(s1.y).max(s2.y)) as i64).clamp(0, i64::from(height));

            let mut qy = min_y;
            while qy < max_y {
                let mut qx = min_x;
                while qx < max_x {
                    let coords = [
                        (qx, qy),
                        (qx + 1, qy),
                        (qx, qy + 1),
                        (qx + 1, qy + 1),
                    ];
                    let mut covered = [false; 4];
                    let mut frag_pos = [Vec4::default(); 4];
                    let mut bary_persp = [vec3(1.0, 0.0, 0.0); 4];
                    let mut any_covered = false;

                    for lane in 0..4 {
                        let (px, py) = coords[lane];
                        let fx = px as f32 + 0.5;
                        let fy = py as f32 + 0.5;
                        let l0 = edge_fn(s1.x, s1.y, s2.x, s2.y, fx, fy) * inv_area;
                        let l1 = edge_fn(s2.x, s2.y, s0.x, s0.y, fx, fy) * inv_area;
                        let l2 = edge_fn(s0.x, s0.y, s1.x, s1.y, fx, fy) * inv_area;

                        let inside = l0 >= 0.0 && l1 >= 0.0 && l2 >= 0.0;
                        let in_vp = px < i64::from(width) && py < i64::from(height);
                        let z = l0 * s0.z + l1 * s1.z + l2 * s2.z;
                        let inv_w = l0 * inv_w0 + l1 * inv_w1 + l2 * inv_w2;
                        let p_bary = if inv_w.is_finite() && inv_w != 0.0 {
                            vec3((l0 * inv_w0) / inv_w, (l1 * inv_w1) / inv_w, (l2 * inv_w2) / inv_w)
                        } else {
                            vec3(l0, l1, l2)
                        };

                        frag_pos[lane] = vec4(fx, fy, z, inv_w);
                        bary_persp[lane] = p_bary;
                        if inside && in_vp && inv_w.is_finite() && inv_w > 0.0 && (0.0..=1.0).contains(&z) {
                            covered[lane] = true;
                            any_covered = true;
                        }
                    }

                    if any_covered {
                        let lane_vals = [
                            interp(&v0, &v1, &v2, bary_persp[0]),
                            interp(&v0, &v1, &v2, bary_persp[1]),
                            interp(&v0, &v1, &v2, bary_persp[2]),
                            interp(&v0, &v1, &v2, bary_persp[3]),
                        ];
                        for lane in 0..4 {
                            if !covered[lane] {
                                continue;
                            }
                            let ctx = QuadCtx { lanes: &lane_vals, lane };
                            if let FragOutcome::Keep(c) = fs(frag_pos[lane], &ctx) {
                                let (px, py) = coords[lane];
                                // Covered pixels are inside the checked width × height product.
                                let idx = (py as usize) * (width as usize) + (px as usize);
                                let Some(pixel) = color.get_mut(idx) else { return };
                                let z = frag_pos[lane].z;
                                let pass = match depth.as_deref_mut() {
                                    Some(db) => {
                                        let Some(old_z) = db.get_mut(idx) else { return };
                                        if z < *old_z {
                                            *old_z = z;
                                            true
                                        } else {
                                            false
                                        }
                                    }
                                    None => true,
                                };
                                if pass {
                                    *pixel = c;
                                }
                            }
                        }
                    }
                    qx += 2;
                }
                qy += 2;
            }
        }
    }
}

#[inline]
fn edge_fn(ax: f32, ay: f32, bx: f32, by: f32, px: f32, py: f32) -> f32 {
    (px - ax) * (by - ay) - (py - ay) * (bx - ax)
}

// ===========================================================================
// Deterministic Bit-Exact CPU Oracle Executors (Dex DPS, Helion GEMM, Futhark Flattening)
// ===========================================================================

/// Deterministically evaluates `f(ix)` across every coordinate in Dex-style [`IndexSet`] `I`
/// into write-once destination [`DpsOut<'a, I, T>`], returning the sealed read-only slice.
#[inline]
pub fn dispatch_indexed<'a, I: IndexSet, T>(
    out: DpsOut<'a, I, T>,
    f: impl FnMut(I) -> T,
) -> &'a [T] {
    out.fill_with(f)
}

/// Deterministically evaluates `f(ix)` across every coordinate in Dex-style [`IndexSet`] `I`,
/// sealing the destination directly into a typed [`IxSlice<'a, I, T>`].
#[inline]
pub fn dispatch_indexed_ix<'a, I: IndexSet, T>(
    mut out: DpsOut<'a, I, T>,
    mut f: impl FnMut(I) -> T,
) -> IxSlice<'a, I, T> {
    for ord in 0..I::LEN {
        if let Some(ix) = I::from_ordinal(ord) {
            out.write_at(ix, f(ix));
        }
    }
    out.finish_ix()
}

/// Deterministic `#![no_std]` CPU oracle for a Helion-bound tiled GEMM `C[m, n] = A[m, k] * B[k, n]`.
///
/// Walks the exact `(tile_m, tile_n, tile_k)` blocking from `kernel.config()` in ascending `k`
/// order so IEEE-754 accumulation matches the canonical `(i, j, k)` reference GEMM bit-for-bit
/// with zero heap allocations and zero `unsafe`.
pub fn execute_scheduled_gemm(
    kernel: &BoundKernel,
    a: &[f32],
    b: &[f32],
    c_out: &mut [f32],
    m: usize,
    n: usize,
    k: usize,
) -> Result<(), ScheduleError> {
    let cfg = kernel.config();
    let tm = cfg.tile_m as usize;
    let tn = cfg.tile_n as usize;
    let tk = cfg.tile_k as usize;
    if tm == 0 || tn == 0 || tk == 0 {
        return Err(ScheduleError::ZeroTileDim);
    }

    let checked_len = |rows: usize, cols: usize, actual: usize| {
        rows.checked_mul(cols).ok_or(ScheduleError::BufferTooSmall { required: usize::MAX, actual })
    };
    let a_req = checked_len(m, k, a.len())?;
    let b_req = checked_len(k, n, b.len())?;
    let c_req = checked_len(m, n, c_out.len())?;
    let a = a.get(..a_req).ok_or(ScheduleError::BufferTooSmall { required: a_req, actual: a.len() })?;
    let b = b.get(..b_req).ok_or(ScheduleError::BufferTooSmall { required: b_req, actual: b.len() })?;
    let actual = c_out.len();
    let c_out = c_out.get_mut(..c_req).ok_or(ScheduleError::BufferTooSmall { required: c_req, actual })?;
    if m == 0 || n == 0 {
        return Ok(());
    }
    c_out.fill(0.0);
    if k == 0 {
        return Ok(());
    }

    let mut bm = 0usize;
    while bm < m {
        let bm_end = bm.saturating_add(tm).min(m);
        let mut bn = 0usize;
        while bn < n {
            let bn_end = bn.saturating_add(tn).min(n);
            let mut bk = 0usize;
            while bk < k {
                let bk_end = bk.saturating_add(tk).min(k);
                let rows = a.chunks_exact(k).zip(c_out.chunks_exact_mut(n));
                for (a_row, c_row) in rows.skip(bm).take(bm_end - bm) {
                    for (j, dst) in c_row.iter_mut().enumerate().take(bn_end).skip(bn) {
                        let mut acc = *dst;
                        for (&lhs, b_row) in a_row.iter().zip(b.chunks_exact(n)).take(bk_end).skip(bk) {
                            let rhs = b_row.get(j).ok_or(ScheduleError::BufferTooSmall {
                                required: n,
                                actual: b_row.len(),
                            })?;
                            acc += lhs * *rhs;
                        }
                        *dst = acc;
                    }
                }
                bk = bk_end;
            }
            bn = bn_end;
        }
        bm = bm_end;
    }
    Ok(())
}

/// Deterministic `#![no_std]` CPU oracle executing any Futhark [`FlattenVersion`] reduction over an
/// `outer × inner` row-major array of [`Monoid`] elements into `out[..outer]`.
pub fn execute_flattened_reduce<M: Monoid + Copy>(
    version: FlattenVersion,
    outer: usize,
    inner: usize,
    input: &[M],
    out: &mut [M],
) -> Result<(), ScheduleError> {
    // A zero-sized monoid can have a slice of length usize::MAX, so saturation
    // alone would let an overflowing row range through the length check.
    let in_req = outer.checked_mul(inner).ok_or(ScheduleError::BufferTooSmall {
        required: usize::MAX,
        actual: input.len(),
    })?;
    let input = input.get(..in_req).ok_or(ScheduleError::BufferTooSmall {
        required: in_req,
        actual: input.len(),
    })?;
    let actual = out.len();
    let out = out.get_mut(..outer).ok_or(ScheduleError::BufferTooSmall { required: outer, actual })?;
    if inner == 0 {
        out.fill(M::identity());
        return Ok(());
    }
    for (row, dst) in input.chunks_exact(inner).zip(out) {
        *dst = match version {
            FlattenVersion::IntraGroupShared => reduce_tree(row),
            FlattenVersion::SequentialInner => reduce_seq(row),
            FlattenVersion::FlatSegmented => {
                let Some((&first, rest)) = row.split_first() else { return Err(ScheduleError::ZeroTileDim) };
                rest.iter().copied().fold(first, M::combine)
            }
        };
    }
    Ok(())
}
