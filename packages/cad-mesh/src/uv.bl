//! Deterministic chart UV unwrapping and MikkTSpace-compatible tangent generation.
//!
//! [`unwrap_uvs`] partitions a mesh into heightfield charts by deterministic BFS flood-fill (never
//! crossing marked creases, material-role boundaries, part boundaries, or angles past
//! [`UvOpts::max_chart_angle`]), projects each chart at physical scale onto its deterministic
//! orthonormal tangent plane, packs all charts into `[0, 1]²` with a uniform `texels_per_metre`
//! scale and full `gutter_px` inter-chart margin via deterministic shelf packing, splits only
//! chart-seam vertices while remapping creases and preserving all vertex/triangle attributes, and
//! generates MikkTSpace-compatible orthonormal vertex tangents via [`compute_tangents`].
//!
//! Every operation is deterministic (IEEE basic operations, `sqrt`, `ceil`, and `blaze_math`'s
//! exact turn trigonometry, with total sort orders broken by ids) and iterative (every loop
//! bounded by the input or a fixed step count; no recursion, no `unsafe`, no `Global` allocator).

#![blaze::sans_io]

use blaze_math::{TurnUnit, sin_cos_turns};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, AllocFailure, DropWith, cap::Vec};
use blaze_units::Angle;

use crate::{MeshLimits, item, slot};
use crate::geom::{D3, add, cross, dot, length, narrow, narrow_f32, plus_zero, scale, sqrt, sub, tri_normal, unit, wide};
use crate::ids::{TriId, VertexId, VertexPair};
use crate::mesh::{Mesh, MeshVecs, MeshView, ShapeError, built};
use crate::plant::UvPlant;
use crate::vecs::{V, at, counting, edge_runs, filled, halves, len32, push, rows3, spots};

const NONE: u32 = u32::MAX;

/// Minimum dot product between a triangle normal and its chart's projection axis so no triangle in
/// a chart can fold backward in UV space (~75.5°).
const MIN_CHART_DOT: f64 = 0.25;

/// Binary search steps for maximizing uniform `texels_per_metre` in shelf packing (`2^-24`
/// relative precision, strictly bounded per rule 18).
const PACK_SEARCH_STEPS: u32 = 24;

/// Options for [`unwrap_uvs`].
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct UvOpts<'a, 's> {
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
    pub max_chart_angle: Angle = Angle::microarcsec(45 * 3_600_000_000),
    pub gutter_px: u32 = 4,
    pub atlas_size: u32 = 1024,
    pub limits: MeshLimits = MeshLimits::SHIPPED,
}

/// Errors returned by [`unwrap_uvs`] and [`compute_tangents`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UvError {
    EmptyMesh,
    MissingUvs,
    NoNormal { vertex: VertexId },
    ZeroArea { tri: TriId },
    TooManyVertices { count: usize, most: u32 },
    TooManyTriangles { count: usize, most: u32 },
    BadAtlasSize { size: u32 },
    AtlasOverflow { charts: u32, triangles: u32, size: u32, gutter_px: u32 },
    Shape(ShapeError),
    Alloc(AllocFailure),
}

/// A UV-unwrapped mesh with its uniform atlas density, chart count, and atlas utilization.
#[derive(Debug)]
pub struct UvMapped<'m> {
    pub mesh: Mesh<'m>,
    pub texels_per_metre: f64,
    pub chart_count: u32,
    pub atlas_utilization: f64,
}

#[derive(Clone, Copy, Debug)]
struct Chart {
    id: u32,
    u_axis: D3,
    v_axis: D3,
    min_u: f64,
    min_v: f64,
    w: f64,
    h: f64,
}

/// Deterministic unit vector perpendicular to unit normal `n`, choosing the canonical coordinate
/// axis with the smallest absolute component so the tangent basis never flips.
#[inline]
fn canonical_tangent(n: D3) -> D3 {
    let [ax, ay, az] = n.map(f64::abs);
    let ref_axis = if ax <= ay && ax <= az {
        [1.0, 0.0, 0.0]
    } else if ay <= az {
        [0.0, 1.0, 0.0]
    } else {
        [0.0, 0.0, 1.0]
    };
    // The smallest squared component of a unit normal is at most 1/3,
    // so the other two contribute at least 2/3 to the squared length.
    let tangent = cross(ref_axis, n);
    scale(tangent, 1.0 / length(tangent))
}

/// Insert `nbr` into a triangle's up-to-3 neighbor list without duplicates.
#[inline]
fn add_nbr(row: &mut [u32; 3], len: &mut u8, nbr: u32) {
    let count = usize::from(*len);
    for &existing in row.iter().take(count) {
        if existing == nbr {
            return;
        }
    }
    if let Some(slot) = row.get_mut(count) {
        *slot = nbr;
        *len += 1;
    }
}

/// Deterministic shelf packing of `charts` in `order` at uniform `scale` (`texels_per_metre`)
/// into `[0, atlas]²`, padding each chart by `gutter` texels (`gutter / 2` on all 4 sides).
fn pack_shelves(
    charts: &[Chart],
    order: &[u32],
    scale: f64,
    atlas: f64,
    gutter: f64,
    mut out_pos: Option<&mut [(f64, f64)]>,
) -> bool {
    let mut cur_x = 0.0f64;
    let mut cur_y = 0.0f64;
    let mut shelf_h = 0.0f64;
    for &idx in order {
        let Some(c) = charts.get(at(idx)) else { return false };
        let box_w = blaze_math::ceil(c.w * scale).max(1.0) + gutter;
        let box_h = blaze_math::ceil(c.h * scale).max(1.0) + gutter;
        if !box_w.is_finite() || !box_h.is_finite() || box_w > atlas || box_h > atlas {
            return false;
        }
        if cur_x > 0.0 && cur_x + box_w > atlas {
            cur_x = 0.0;
            cur_y += shelf_h;
            shelf_h = 0.0;
        }
        if cur_y + box_h > atlas {
            return false;
        }
        if let Some(pos) = out_pos.as_deref_mut() {
            let Some(slot) = pos.get_mut(at(idx)) else { return false };
            *slot = (cur_x, cur_y);
        }
        cur_x += box_w;
        if box_h > shelf_h {
            shelf_h = box_h;
        }
    }
    true
}

/// Unwrap `view` into non-overlapping charts in `[0, 1]²` and compute MikkTSpace-compatible vertex
/// tangents.
pub fn unwrap_uvs<'a>(view: &MeshView<'_>, opts: UvOpts<'a, '_>) -> Result<UvMapped<'a>, UvError> {
    unwrap_uvs_planted(view, opts, NoPlant)
}

/// [`unwrap_uvs`] with a planted bug seam, for the test controls.
pub fn unwrap_uvs_planted<'a>(
    view: &MeshView<'_>,
    opts: UvOpts<'a, '_>,
    plant: impl Planted<UvPlant>,
) -> Result<UvMapped<'a>, UvError> {
    let tris = view.triangles();
    let positions = view.positions();
    if positions.is_empty() || tris.is_empty() {
        return Err(UvError::EmptyMesh);
    }
    if positions.len() > at(opts.limits.most_vertices) {
        return Err(UvError::TooManyVertices { count: positions.len(), most: opts.limits.most_vertices });
    }
    if tris.len() > at(opts.limits.most_triangles) {
        return Err(UvError::TooManyTriangles { count: tris.len(), most: opts.limits.most_triangles });
    }
    if opts.atlas_size < 2 || opts.gutter_px >= opts.atlas_size {
        return Err(UvError::BadAtlasSize { size: opts.atlas_size });
    }

    let s = opts.scratch;
    let tri_count = view.triangle_count();
    let per_turn = Angle::<blaze_units::Plain>::PER_TURN;
    let raw_cos = match TurnUnit::new(per_turn) {
        Ok(unit) => sin_cos_turns(opts.max_chart_angle.as_microarcsec().clamp(0, per_turn / 2), unit).1,
        // A future non-quarterable angle unit still has a metric conversion.
        Err(_) => blaze_math::cos(opts.max_chart_angle.as_radians().clamp(0.0, core::f64::consts::PI)),
    };
    let cos_max = raw_cos.max(MIN_CHART_DOT);

    // 1. Per-triangle geometric unit normals, areas, and deterministic edge->triangle adjacency.
    let mut tri_unit_n: V<'_, D3> = V::try_with_capacity_in(tris.len(), s)?;
    let mut tri_area: V<'_, f64> = V::try_with_capacity_in(tris.len(), s)?;
    for (t, [a, b, c]) in (0..tri_count).zip(view.iter_corners()) {
        let n_raw = tri_normal(wide(a), wide(b), wide(c));
        let len = length(n_raw);
        if len > 0.0 && len.is_finite() {
            push(&mut tri_unit_n, scale(n_raw, 1.0 / len))?;
            push(&mut tri_area, 0.5 * len)?;
        } else {
            return Err(UvError::ZeroArea { tri: TriId(t) });
        }
    }

    // Match adjacency by geometric vertex spot (not raw VertexId) so vertices previously split by
    // `shade()` along creases do not shatter smooth UV charts into disconnected islands.
    let vspots = crate::vecs::guard(spots(positions, s)?, s);
    let spot = &vspots.of_vertex;
    let mut marked_creases: V<'_, (u32, u32)> = V::try_with_capacity_in(view.creases().len(), s)?;
    for edge in view.creases() {
        let (a, b) = (item(spot, edge.lo().index())?, item(spot, edge.hi().index())?);
        push(&mut marked_creases, if a <= b { (a, b) } else { (b, a) })?;
    }
    marked_creases.as_mut_slice().sort_unstable();
    let half_edges = halves(tris, spot, s)?;

    let mut nbrs = filled(tris.len(), [NONE; 3], s)?;
    let mut nbr_len = filled(tris.len(), 0u8, s)?;
    let roles = view.roles();
    let parts = view.parts();
    for (start, end) in edge_runs(half_edges.as_slice()) {
        if end - start != 2 {
            continue;
        }
        let (h1, h2) = (item(half_edges.as_slice(), start)?, item(half_edges.as_slice(), start + 1)?);
        let (t1, t2) = (h1.tri, h2.tri);
        if t1 != t2
            && item(roles, at(t1))? == item(roles, at(t2))?
            && item(parts, at(t1))? == item(parts, at(t2))?
            && marked_creases.as_slice().binary_search(&(h1.lo, h1.hi)).is_err()
        {
            add_nbr(slot(nbrs.as_mut_slice(), at(t1))?, slot(nbr_len.as_mut_slice(), at(t1))?, t2);
            add_nbr(slot(nbrs.as_mut_slice(), at(t2))?, slot(nbr_len.as_mut_slice(), at(t2))?, t1);
        }
    }
    for row in nbrs.as_mut_slice().iter_mut() {
        // NONE sorts after every triangle identifier.
        row.sort_unstable();
    }

    // 2. Chart segmentation by deterministic largest-area-first BFS flood-fill, plus Step 3 planar
    // projection per chart. Seeding large faces first prevents small bevel/corner slivers from
    // fragmenting smooth curved shells into thousands of tiny charts.
    let mut seed_order = counting(tri_count, s)?;
    seed_order.as_mut_slice().sort_unstable_by(|&a, &b| {
        let area = |id| tri_area.as_slice().get(at(id)).copied().unwrap_or(0.0);
        area(b).total_cmp(&area(a)).then_with(|| a.cmp(&b))
    });

    let mut chart_of = filled(tris.len(), NONE, s)?;
    let mut queue: V<'_, u32> = V::try_with_capacity_in(tris.len(), s)?;
    let mut raw_proj_n: V<'_, D3> = V::new_in(s);
    let mut raw_ranges: V<'_, (usize, usize)> = V::new_in(s);
    let mut raw_size: V<'_, u32> = V::new_in(s);

    for &seed in seed_order.as_slice().iter() {
        if item(chart_of.as_slice(), at(seed))? != NONE {
            continue;
        }
        let chart_id = len32(raw_proj_n.len());
        let tri_start = queue.len();
        *slot(chart_of.as_mut_slice(), at(seed))? = chart_id;
        push(&mut queue, seed)?;

        let seed_n = item(tri_unit_n.as_slice(), at(seed))?;
        let mut chart_n_sum = scale(seed_n, item(tri_area.as_slice(), at(seed))?.max(1e-18));
        let mut chart_n_unit = seed_n;

        // Each triangle is marked before enqueueing, so it can enter the queue only once.
        for head in tri_start..tris.len() {
            if head == queue.len() {
                break;
            }
            let t1 = item(queue.as_slice(), head)?;
            let n1 = item(tri_unit_n.as_slice(), at(t1))?;
            let count = usize::from(item(nbr_len.as_slice(), at(t1))?);
            for t2 in item(nbrs.as_slice(), at(t1))?.into_iter().take(count) {
                if item(chart_of.as_slice(), at(t2))? != NONE {
                    continue;
                }
                let n2 = item(tri_unit_n.as_slice(), at(t2))?;
                if dot(n2, seed_n) >= cos_max && dot(n2, n1) >= cos_max && dot(n2, chart_n_unit) > MIN_CHART_DOT {
                    let next_sum = add(chart_n_sum, scale(n2, item(tri_area.as_slice(), at(t2))?));
                    if let Some(next_unit) = unit(next_sum) {
                        if dot(seed_n, next_unit) > MIN_CHART_DOT && dot(n2, next_unit) > MIN_CHART_DOT {
                            *slot(chart_of.as_mut_slice(), at(t2))? = chart_id;
                            chart_n_sum = next_sum;
                            chart_n_unit = next_unit;
                            push(&mut queue, t2)?;
                        }
                    }
                }
            }
        }

        // Verify the final average normal faces the same hemisphere as every triangle in the chart;
        // otherwise project along `seed_n` (which every chart triangle already satisfies `>= cos_max`).
        let tri_end = queue.len();
        let mut proj_n = chart_n_unit;
        for &t in queue.as_slice().iter().skip(tri_start) {
            if dot(item(tri_unit_n.as_slice(), at(t))?, proj_n) <= MIN_CHART_DOT {
                proj_n = seed_n;
                break;
            }
        }
        push(&mut raw_proj_n, proj_n)?;
        push(&mut raw_ranges, (tri_start, tri_end))?;
        push(&mut raw_size, len32(tri_end - tri_start))?;
    }

    // 2b. Deterministic small-island absorption (2 bounded passes): merge tiny 1..=4 triangle
    // residual slivers into their largest front-facing adjacent chart (never crossing creases,
    // role/part boundaries, or >63 deg projection angles) to prevent gutter fragmentation.
    const MAX_ABSORB_TRIS: u32 = 4;
    const ABSORB_PROJ_DOT: f64 = 0.45;
    const ABSORB_EDGE_DOT: f64 = 0.35;
    let raw_count = raw_proj_n.len();
    let mut chart_parent = counting(len32(raw_count), s)?;
    for _pass in 0..2 {
        let mut merged_any = false;
        for cid in 0..raw_count {
            if item(chart_parent.as_slice(), cid)? != len32(cid) {
                continue;
            }
            let sz = item(raw_size.as_slice(), cid)?;
            if sz == 0 || sz > MAX_ABSORB_TRIS {
                continue;
            }
            let (s_idx, e_idx) = item(raw_ranges.as_slice(), cid)?;
            // A destination's original range excludes its absorbed triangles. Keep
            // that projection fixed so every member retains its facing guarantee.
            // Thus a destination can never be absorbed and parents are always roots.
            if at(sz) != e_idx - s_idx {
                continue;
            }
            let mut best_dst = NONE;
            let mut best_sz = sz;
            let mut best_dot = -2.0f64;
            let members = queue.as_slice().get(s_idx..e_idx).ok_or(UvError::Shape(ShapeError::Length {
                column: crate::Column::Triangles, len: queue.len(), want: e_idx,
            }))?;
            for &t in members {
                let nt = item(tri_unit_n.as_slice(), at(t))?;
                let cnt = usize::from(item(nbr_len.as_slice(), at(t))?);
                for t2 in item(nbrs.as_slice(), at(t))?.into_iter().take(cnt) {
                    let raw_dst = item(chart_of.as_slice(), at(t2))?;
                    if raw_dst == NONE {
                        continue;
                    }
                    let dst = item(chart_parent.as_slice(), at(raw_dst))?;
                    if at(dst) == cid || item(raw_size.as_slice(), at(dst))? <= sz {
                        continue;
                    }
                    if dot(nt, item(tri_unit_n.as_slice(), at(t2))?) < ABSORB_EDGE_DOT.max(cos_max) {
                        continue;
                    }
                    let dst_n = item(raw_proj_n.as_slice(), at(dst))?;
                    let mut min_d = 1.0f64;
                    let mut ok = true;
                    for &tk in members {
                        let d = dot(item(tri_unit_n.as_slice(), at(tk))?, dst_n);
                        if d < ABSORB_PROJ_DOT.max(cos_max) {
                            ok = false;
                            break;
                        }
                        if d < min_d {
                            min_d = d;
                        }
                    }
                    if !ok {
                        continue;
                    }
                    let dsz = item(raw_size.as_slice(), at(dst))?;
                    if best_dst == NONE
                        || dsz > best_sz
                        || (dsz == best_sz && (min_d > best_dot || (min_d == best_dot && dst < best_dst)))
                    {
                        best_dst = dst;
                        best_sz = dsz;
                        best_dot = min_d;
                    }
                }
            }
            if best_dst != NONE {
                *slot(chart_parent.as_mut_slice(), cid)? = best_dst;
                *slot(raw_size.as_mut_slice(), at(best_dst))? += sz;
                *slot(raw_size.as_mut_slice(), cid)? = 0;
                merged_any = true;
            }
        }
        if !merged_any {
            break;
        }
    }

    // 3. Compact surviving charts and project each onto its deterministic orthonormal tangent plane.
    let mut remap = filled(raw_count, NONE, s)?;
    let mut charts: V<'_, Chart> = V::new_in(s);
    for cid in 0..raw_count {
        if item(raw_size.as_slice(), cid)? == 0 {
            continue;
        }
        let new_id = len32(charts.len());
        *slot(remap.as_mut_slice(), cid)? = new_id;
        let proj_n = item(raw_proj_n.as_slice(), cid)?;
        let u_axis = canonical_tangent(proj_n);
        let raw_v = cross(proj_n, u_axis);
        // The projection normal and canonical tangent are perpendicular
        // unit vectors, so their cross product has length one up to rounding.
        let v_axis = scale(raw_v, 1.0 / length(raw_v));
        push(
            &mut charts,
            Chart {
                id: new_id,
                u_axis,
                v_axis,
                min_u: f64::INFINITY,
                min_v: f64::INFINITY,
                w: f64::NEG_INFINITY,
                h: f64::NEG_INFINITY,
            },
        )?;
    }
    for (chart, tri) in chart_of.as_mut_slice().iter_mut().zip(tris) {
        let root_cid = item(chart_parent.as_slice(), at(*chart))?;
        let cid = item(remap.as_slice(), at(root_cid))?;
        *chart = cid;
        let c = slot(charts.as_mut_slice(), at(cid))?;
        for &v in tri {
            let p = wide(item(positions, at(v))?);
            let u = dot(p, c.u_axis);
            let vc = dot(p, c.v_axis);
            if u < c.min_u {
                c.min_u = u;
            }
            if u > c.w {
                c.w = u;
            }
            if vc < c.min_v {
                c.min_v = vc;
            }
            if vc > c.h {
                c.h = vc;
            }
        }
    }
    for c in charts.as_mut_slice().iter_mut() {
        // Each surviving chart contains its seed and MeshView bounds positions to finite f32.
        c.w -= c.min_u;
        c.h -= c.min_v;
    }

    // 4. Deterministic shelf atlas packing.
    let chart_count = len32(charts.len());
    let mut order = counting(chart_count, s)?;
    order.as_mut_slice().sort_unstable_by(|&ia, &ib| {
        let (Some(a), Some(b)) = (charts.as_slice().get(at(ia)), charts.as_slice().get(at(ib))) else {
            return charts.as_slice().get(at(ia)).is_none().cmp(&charts.as_slice().get(at(ib)).is_none()).then(ia.cmp(&ib));
        };
        b.h.total_cmp(&a.h).then_with(|| b.w.total_cmp(&a.w)).then_with(|| a.id.cmp(&b.id))
    });

    let atlas = f64::from(opts.atlas_size);
    let gutter = f64::from(opts.gutter_px);
    let margin = gutter * 0.5;

    let mut total_area = 0.0f64;
    let mut max_dim = 0.0f64;
    for c in charts.as_slice().iter() {
        total_area += c.w * c.h;
        max_dim = max_dim.max(c.w).max(c.h);
    }

    if !pack_shelves(charts.as_slice(), order.as_slice(), 0.0, atlas, gutter, None) {
        return Err(UvError::AtlasOverflow {
            charts: chart_count,
            triangles: tri_count,
            size: opts.atlas_size,
            gutter_px: opts.gutter_px,
        });
    }

    let best_scale = if max_dim > 0.0 && max_dim.is_finite() {
        let s_dim = (atlas - gutter) / max_dim;
        let s_hi = if total_area > 0.0 && total_area.is_finite() {
            s_dim.min(sqrt((atlas * atlas) / total_area))
        } else {
            s_dim
        };
        if pack_shelves(charts.as_slice(), order.as_slice(), s_hi, atlas, gutter, None) {
            s_hi
        } else {
            // Half a texel on the longest axis has the same packing as scale zero.
            // Start there so even a huge atlas cannot exhaust the search at zero.
            let mut lo = 0.5 / max_dim;
            let mut hi = s_hi;
            for _ in 0..PACK_SEARCH_STEPS {
                let mid = 0.5 * (lo + hi);
                if pack_shelves(charts.as_slice(), order.as_slice(), mid, atlas, gutter, None) {
                    lo = mid;
                } else {
                    hi = mid;
                }
            }
            lo
        }
    } else {
        1.0
    };

    let mut pack_pos = filled(charts.len(), (0.0f64, 0.0f64), s)?;
    if !pack_shelves(charts.as_slice(), order.as_slice(), best_scale, atlas, gutter, Some(pack_pos.as_mut_slice())) {
        return Err(UvError::AtlasOverflow {
            charts: chart_count,
            triangles: tri_count,
            size: opts.atlas_size,
            gutter_px: opts.gutter_px,
        });
    }

    // 5. Seam vertex splitting & crease remapping.
    let corners = tris.len() * 3;
    let mut keys: V<'_, (u32, u32, u32)> = V::try_with_capacity_in(corners, s)?;
    for (t, (tri, &cid)) in tris.iter().zip(chart_of.as_slice().iter()).enumerate() {
        for (k, &v) in tri.iter().enumerate() {
            push(&mut keys, (v, cid, len32(t * 3 + k)))?;
        }
    }
    keys.as_mut_slice().sort_unstable();

    let mut new_index = filled(corners, 0u32, s)?;
    let mut out: MeshVecs<'a> = MeshVecs::new(opts.alloc);
    let mut last: Option<(u32, u32)> = None;
    let overlap_plant = plant.has(UvPlant::OverlapCharts);
    for &(orig_v, cid, corner) in keys.as_slice().iter() {
        if last != Some((orig_v, cid)) {
            last = Some((orig_v, cid));
            if out.data.positions.len() >= at(opts.limits.most_vertices) {
                return Err(UvError::TooManyVertices {
                    count: out.data.positions.len() + 1,
                    most: opts.limits.most_vertices,
                });
            }
            let p_raw = item(positions, at(orig_v))?;
            let p = wide(p_raw);
            let c = item(charts.as_slice(), at(cid))?;
            let lu = (dot(p, c.u_axis) - c.min_u).max(0.0);
            let lv = (dot(p, c.v_axis) - c.min_v).max(0.0);
            let (px, py) = if overlap_plant { (0.0, 0.0) } else { item(pack_pos.as_slice(), at(cid))? };
            let u_f32 = narrow_f32(((px + margin + lu * best_scale) / atlas).clamp(0.0, 1.0));
            let v_f32 = narrow_f32(((py + margin + lv * best_scale) / atlas).clamp(0.0, 1.0));
            crate::vecs::append(out.alloc, &mut out.data.positions, p_raw)?;
            crate::vecs::append(out.alloc, &mut out.data.normals, item(view.normals(), at(orig_v))?)?;
            crate::vecs::append(out.alloc, &mut out.data.uvs, [plus_zero(u_f32), plus_zero(v_f32)])?;
            if let Some(colours) = view.colours() {
                crate::vecs::append(out.alloc, &mut out.data.colours, item(colours, at(orig_v))?)?;
            }
        }
        *slot(new_index.as_mut_slice(), at(corner))? = len32(out.data.positions.len()) - 1;
    }

    remap_uv_faces(view, new_index.as_slice(), &mut out)?;

    let mut uv_area = 0.0f64;
    for &tri in out.data.triangles.iter() {
        let [[u0, v0], [u1, v1], [u2, v2]] = rows3(&out.data.uvs, tri)?.map(|uv| uv.map(f64::from));
        let (du1, dv1) = (u1 - u0, v1 - v0);
        let (du2, dv2) = (u2 - u0, v2 - v0);
        uv_area += 0.5 * (du1 * dv2 - du2 * dv1).abs();
    }

    // 6. Compute MikkTSpace-compatible vertex tangents on the UV-mapped mesh.
    let mesh_no_tan = built(out).map_err(UvError::Shape)?;
    let tangents = compute_tangents_planted(&mesh_no_tan.view(), opts.alloc, s, plant)?;
    let mut vecs = mesh_no_tan.into_vecs();
    blaze_own::replace_linear(&mut vecs.data.tangents, tangents).drop_with(opts.alloc);
    let mesh = built(vecs).map_err(UvError::Shape)?;

    Ok(UvMapped {
        mesh,
        texels_per_metre: best_scale,
        chart_count,
        atlas_utilization: uv_area,
    })
}

/// Rebuild the projected faces in input order and mark each split copy of a crease.
pub(crate) fn remap_uv_faces(
    view: &MeshView<'_>,
    indices: &[u32],
    out: &mut MeshVecs<'_>,
) -> Result<(), AllocFailure> {
    let creases = view.creases();
    for (t, &[a, b, c]) in view.triangles().iter().enumerate() {
        // MeshView limits triangle counts to u32::MAX / 3.
        let base = t * 3;
        let x = item(indices, base)?;
        let y = item(indices, base + 1)?;
        let z = item(indices, base + 2)?;
        crate::vecs::append(out.alloc, &mut out.data.triangles, [x, y, z])?;
        if !creases.is_empty() {
            for (i, j, u, v) in [(a, b, x, y), (b, c, y, z), (c, a, z, x)] {
                if i != j && u != v && creases.binary_search(&VertexPair::new(VertexId(i), VertexId(j))).is_ok() {
                    crate::vecs::append(out.alloc, &mut out.data.creases, VertexPair::new(VertexId(u), VertexId(v)))?;
                }
            }
        }
    }
    out.data.creases.sort_unstable();
    out.data.creases.dedup();
    with alloc = out.alloc { out.data.parts.try_extend_from_slice(view.parts()) }?;
    with alloc = out.alloc { out.data.roles.try_extend_from_slice(view.roles()) }
}

/// Compute MikkTSpace-compatible orthonormal vertex tangents `[Tx, Ty, Tz, w]` for `view`,
/// accumulating area-weighted tangent/bitangent frames per vertex and Gram-Schmidt
/// orthogonalizing each against its vertex normal. Singular UV derivatives carry no
/// direction, so vertices without a usable derivative use a canonical tangent.
pub fn compute_tangents<'a>(
    view: &MeshView<'_>,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> Result<Vec<[f32; 4]>, UvError> {
    compute_tangents_planted(view, alloc, scratch, NoPlant)
}

/// [`compute_tangents`] with a planted bug seam, for the test controls.
pub fn compute_tangents_planted<'a>(
    view: &MeshView<'_>,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
    plant: impl Planted<UvPlant>,
) -> Result<Vec<[f32; 4]>, UvError> {
    let positions = view.positions();
    let tris = view.triangles();
    if positions.is_empty() || tris.is_empty() {
        return Err(UvError::EmptyMesh);
    }

    let uvs = view.uvs().ok_or(UvError::MissingUvs)?;
    let n_verts = positions.len();
    let mut tan1: V<'_, D3> = filled(n_verts, [0.0f64; 3], scratch)?;
    let mut tan2: V<'_, D3> = filled(n_verts, [0.0f64; 3], scratch)?;

    for (t, tri) in tris.iter().enumerate() {
        let [p0, p1, p2] = rows3(positions, *tri)?.map(wide);
        let dp1 = sub(p1, p0);
        let dp2 = sub(p2, p0);
        let area = 0.5 * length(cross(dp1, dp2));
        if area == 0.0 {
            return Err(UvError::ZeroArea { tri: TriId(len32(t)) });
        }
        let [[u0, v0], [u1, v1], [u2, v2]] = rows3(uvs, *tri)?.map(|uv| uv.map(f64::from));
        let (du1, dv1) = (u1 - u0, v1 - v0);
        let (du2, dv2) = (u2 - u0, v2 - v0);
        let det = du1 * dv2 - du2 * dv1;
        // Finite f32 differences are multiples of 2^-149, hence every nonzero
        // determinant is at least 2^-298 in magnitude. Its reciprocal, the
        // weighted derivatives and their u32-bounded sums all fit in f64.
        if det != 0.0 {
            let inv_det = 1.0 / det;
            let t_dir = scale(sub(scale(dp1, dv2), scale(dp2, dv1)), inv_det);
            let b_dir = scale(sub(scale(dp2, du1), scale(dp1, du2)), inv_det);
            let wt = scale(t_dir, area);
            let wb = scale(b_dir, area);
            for i in tri.map(at) {
                let a = slot(tan1.as_mut_slice(), i)?;
                let b = slot(tan2.as_mut_slice(), i)?;
                *a = add(*a, wt);
                *b = add(*b, wb);
            }
        }
    }

    let skip_ortho = plant.has(UvPlant::SkipTangentOrtho);
    let normals = view.normals();
    let mut out = V::try_with_capacity_in(n_verts, alloc)?;
    for (v, ((&normal, &t1), &t2)) in normals.iter().zip(tan1.as_slice().iter()).zip(tan2.as_slice().iter()).enumerate() {
        let n = unit(wide(normal)).ok_or(UvError::NoNormal { vertex: VertexId(len32(v)) })?;
        if skip_ortho {
            // Planted bug: skip Gram-Schmidt orthogonalization/normalization and invert handedness.
            let raw = if length(t1) > 0.0 { t1 } else { canonical_tangent(n) };
            let w = if dot(cross(n, raw), t2) < 0.0 { 1.0f32 } else { -1.0f32 };
            let [x, y, z] = narrow(raw);
            push(&mut out, [plus_zero(x), plus_zero(y), plus_zero(z), w])?;
            continue;
        }
        // Normalize before projection. Area-weighted derivatives can be finite
        // even when their squared lengths overflow f64.
        let [ax, ay, az] = t1.map(f64::abs);
        let largest = ax.max(ay).max(az);
        let t = if largest > 0.0 { t1.map(|d| d / largest) } else { t1 };
        let ortho = cross(cross(n, t), n);
        let t_unit = unit(ortho).unwrap_or_else(|| canonical_tangent(n));
        let w = if dot(cross(n, t_unit), t2) < 0.0 { -1.0f32 } else { 1.0f32 };
        let [x, y, z] = narrow(t_unit);
        push(&mut out, [plus_zero(x), plus_zero(y), plus_zero(z), w])?;
    }

    Ok(out.into_vec())
}
