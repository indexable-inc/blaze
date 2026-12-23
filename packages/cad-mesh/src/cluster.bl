//! Clusters (meshlets) for mesh shaders and cluster culling.
//!
//! GREEDY GROWTH WITH A LOCALITY SCORE (the approach of meshoptimizer's `buildMeshlets`, A.
//! Kapoulkine, written here from its description): the seed of a cluster is the lowest-numbered
//! triangle not yet placed; then, while one fits the caps, the cluster takes the unplaced
//! triangle sharing a vertex with it that adds the FEWEST NEW VERTICES, then is NEAREST the
//! cluster's centroid (squared distance in `f64` between the triangle's centroid and the mean of
//! the cluster's triangles' centroids), then has the lowest id. At a high-degree vertex only the
//! first 64 live incidences in its packed row compete. A cluster closes when no candidate fits.
//! Swapping dead entries with the row's tail charges each removal once over the whole mesh.
//!
//! BOUNDS. Each cluster's sphere is Ritter's (J. Ritter, "An efficient bounding sphere",
//! Graphics Gems, 1990: the two far points, then grown for each point outside), with its centre
//! rounded to `f32` and its radius then recomputed as the largest distance from that centre and
//! rounded UP to `f32`, so it holds every vertex exactly. The normal cone's axis is the
//! normalised sum of the triangles' unit normals and `cone_cos` the least cosine between the
//! axis and a triangle's normal, rounded DOWN to `f32` (`-1.0` when the normals span more than a
//! half-space: no culling). Every triangle of the cluster faces away from a camera looking along
//! the unit direction `d` (camera to cluster, orthographic) when
//! `dot(d, axis) ≥ sqrt(1 − cone_cos²)` and `cone_cos > 0`.
//!
//! Deterministic for a fixed input order; not order-free (start from [`crate::canon`]'s form).

#![blaze::sans_io]

use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec};

use crate::{item, slot};
use crate::geom::{D3, P3, add, distance, dot, narrow, scale, sub, tri_normal, unit, up_f32, wide};
use crate::ids::TriId;
use crate::mesh::MeshView;
use crate::plant::ClusterPlant;
use crate::vecs::{V, adjacency, at, filled, len32, push};

/// The caps of one cluster.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ClusterCaps {
    /// At most 255 (a local index is a byte); 64 is the usual mesh-shader size.
    pub most_vertices: u32,
    /// At most 512; 124 is the usual (it fills 128 bytes of local indices with room to spare).
    pub most_triangles: u32,
}

impl ClusterCaps {
    pub const SHIPPED: ClusterCaps = ClusterCaps { most_vertices: 64, most_triangles: 124 };
}

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ClusterOpts<'a, 's> {
    pub caps: ClusterCaps,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// One cluster: its ranges in [`Clusters`]' columns and its bounds.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Cluster {
    pub vertex_offset: u32,
    pub vertex_count: u32,
    pub triangle_offset: u32,
    pub triangle_count: u32,
    pub centre: P3,
    pub radius: f32,
    pub cone_axis: P3,
    pub cone_cos: f32,
}

/// Every cluster, and the columns their ranges index.
#[derive(Debug)]
#[blaze::linear]
pub struct Clusters {
    pub clusters: Vec<Cluster>,
    /// The mesh's vertex of each local vertex, cluster after cluster.
    pub vertices: Vec<u32>,
    /// Each local triangle as three local vertex indices, in the input triangle's corner order.
    pub triangles: Vec<[u8; 3]>,
    /// The input triangle of each local triangle.
    pub sources: Vec<TriId>,
}

impl DropWith<Alloc<'_>> for Clusters {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.clusters.drop_with(alloc);
        self.vertices.drop_with(alloc);
        self.triangles.drop_with(alloc);
        self.sources.drop_with(alloc);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClusterError {
    /// Caps outside `1..=255` vertices (and at least 3) or `1..=512` triangles.
    BadCaps { caps: ClusterCaps },
    RadiusOverflow { triangle_offset: u32 },
    Alloc(AllocFailure),
}

const NONE: u32 = u32::MAX;

fn tail<T>(column: &[T], start: usize) -> Result<&[T], AllocFailure> {
    column.get(start..).ok_or_else(|| crate::column_overflow(column.len(), start.saturating_sub(1)))
}

pub fn clusters<'a>(view: &MeshView<'_>, opts: ClusterOpts<'a, '_>) -> Result<Clusters, ClusterError> {
    clusters_planted(view, opts, NoPlant)
}

/// [`clusters`] with a planted bug, for the tests' controls.
pub fn clusters_planted<'a>(
    view: &MeshView<'_>,
    opts: ClusterOpts<'a, '_>,
    plant: impl Planted<ClusterPlant>,
) -> Result<Clusters, ClusterError> {
    let caps = opts.caps;
    if !(3..=255).contains(&caps.most_vertices) || !(1..=512).contains(&caps.most_triangles) {
        return Err(ClusterError::BadCaps { caps });
    }
    let most_vertices = if plant.has(ClusterPlant::OverCap) { caps.most_vertices + 1 } else { caps.most_vertices };
    let s = opts.scratch;
    let tris = view.triangles();
    let n = view.vertex_count();
    let mut adj = adjacency(tris, n, s)?;
    let mut ends = crate::vecs::scratch_copy(tail(adj.start.as_slice(), 1)?, s)?;
    let mut centroid: V<'_, D3> = V::try_with_capacity_in(tris.len(), s)?;
    for [a, b, c] in view.iter_corners() {
        push(&mut centroid, scale(add(add(wide(a), wide(b)), wide(c)), 1.0 / 3.0))?;
    }
    let mut placed = filled(tris.len(), false, s)?;
    // `local[v]` is `v`'s local index in the open cluster, or NONE.
    let mut local = filled(at(n), NONE, s)?;
    let mut out = crate::vecs::guard(Clusters {
        clusters: Vec::new(),
        vertices: Vec::new(),
        triangles: Vec::new(),
        sources: Vec::new(),
    }, opts.alloc);
    for cursor in 0..tris.len() {
        if item(placed.as_slice(), cursor)? {
            continue;
        }
        let vertex_offset = len32(out.vertices.len());
        let triangle_offset = len32(out.triangles.len());
        let mut sum = [0.0f64; 3];
        let mut next = Some(len32(cursor));
        while let Some(t) = next {
            *slot(placed.as_mut_slice(), at(t))? = true;
            let mut l = [0u8; 3];
            for (corner, v) in l.iter_mut().zip(item(tris, at(t))?) {
                let index = slot(local.as_mut_slice(), at(v))?;
                if *index == NONE {
                    *index = len32(out.vertices.len()) - vertex_offset;
                    crate::vecs::append(opts.alloc, &mut out.vertices, v)?;
                }
                // At most 255 vertices a cluster (the caps), so a local index fits a byte; the
                // planted cap is at most 256, whose last index is 255.
                let Ok(local_index) = u8::try_from(*index) else {
                    return Err(ClusterError::BadCaps { caps });
                };
                *corner = local_index;
            }
            crate::vecs::append(opts.alloc, &mut out.triangles, l)?;
            crate::vecs::append(opts.alloc, &mut out.sources, TriId(t))?;
            sum = add(sum, item(centroid.as_slice(), at(t))?);
            let count = len32(out.triangles.len()) - triangle_offset;
            let used = len32(out.vertices.len()) - vertex_offset;
            if count >= caps.most_triangles {
                break;
            }
            let mean = scale(sum, 1.0 / f64::from(count));
            let mut best: Option<(u32, f64, u32)> = None;
            for &v in tail(&out.vertices, at(vertex_offset))? {
                let start = item(adj.start.as_slice(), at(v))?;
                let mut i = start;
                let end = slot(ends.as_mut_slice(), at(v))?;
                while i < *end && i - start < 64 {
                    let cand = item(adj.tris.as_slice(), at(i))?;
                    if item(placed.as_slice(), at(cand))? {
                        *end -= 1;
                        let last = item(adj.tris.as_slice(), at(*end))?;
                        *slot(adj.tris.as_mut_slice(), at(i))? = last;
                        continue;
                    }
                    i += 1;
                    let corners = item(tris, at(cand))?;
                    let mut new = 0u32;
                    for (k, &w) in corners.iter().enumerate() {
                        if item(local.as_slice(), at(w))? == NONE && !corners.iter().take(k).any(|&prior| prior == w) {
                            new += 1;
                        }
                    }
                    if used + new > most_vertices {
                        continue;
                    }
                    let d = sub(item(centroid.as_slice(), at(cand))?, mean);
                    let near = dot(d, d);
                    let better = match best {
                        None => true,
                        Some((b_new, b_near, b_cand)) => {
                            new.cmp(&b_new).then(near.total_cmp(&b_near)).then(cand.cmp(&b_cand)).is_lt()
                        }
                    };
                    if better {
                        best = Some((new, near, cand));
                    }
                }
            }
            next = best.map(|b| b.2);
        }
        let vertices = tail(&out.vertices, at(vertex_offset))?;
        for &v in vertices {
            *slot(local.as_mut_slice(), at(v))? = NONE;
        }
        let (centre, radius) = sphere(view, vertices)?;
        if !radius.is_finite() {
            return Err(ClusterError::RadiusOverflow { triangle_offset });
        }
        let (cone_axis, cone_cos) = cone(view, tail(&out.sources, at(triangle_offset))?);
        let cluster = Cluster {
            vertex_offset,
            vertex_count: len32(vertices.len()),
            triangle_offset,
            triangle_count: len32(out.triangles.len()) - triangle_offset,
            centre,
            radius,
            cone_axis,
            cone_cos,
        };
        crate::vecs::append(opts.alloc, &mut out.clusters, cluster)?;
    }
    Ok(LinearGuard::dismiss(out))
}

/// Ritter's sphere, its centre rounded to `f32` and its radius made exact (module documentation).
fn sphere(view: &MeshView<'_>, vertices: &[u32]) -> Result<(P3, f32), AllocFailure> {
    let p = |v: u32| item(view.positions(), at(v)).map(wide);
    let first = p(item(vertices, 0)?)?;
    let far = |from: D3| -> Result<D3, AllocFailure> {
        let mut best = from;
        let mut best_d = -1.0;
        for &v in vertices {
            let point = p(v)?;
            let d = distance(point, from);
            if d > best_d {
                best_d = d;
                best = point;
            }
        }
        Ok(best)
    };
    let a = far(first)?;
    let b = far(a)?;
    let mut c = scale(add(a, b), 0.5);
    let mut r = distance(a, b) * 0.5;
    for &v in vertices {
        let point = p(v)?;
        let d = distance(point, c);
        if d > r {
            let grown = (r + d) * 0.5;
            c = add(c, scale(sub(point, c), (grown - r) / d));
            r = grown;
        }
    }
    let centre = narrow(c);
    let mut exact = 0.0f64;
    for &v in vertices {
        exact = exact.max(distance(p(v)?, wide(centre)));
    }
    Ok((centre, up_f32(exact)))
}

/// The normal cone (module documentation).
fn cone(view: &MeshView<'_>, sources: &[TriId]) -> (P3, f32) {
    let normal = |t: TriId| {
        let [a, b, c] = view.get_corners(t)?;
        unit(tri_normal(wide(a), wide(b), wide(c)))
    };
    let mut sum = [0.0f64; 3];
    for &t in sources {
        if let Some(n) = normal(t) {
            sum = add(sum, n);
        }
    }
    let Some(axis) = unit(sum) else {
        return ([0.0; 3], -1.0);
    };
    // Rounding the axis outward can make a grazing face appear back-facing. Keep its length
    // at most one, so both the stored dot product and the culling test are conservative.
    let axis32 = narrow(scale(axis, 1.0 - 2.0 * f64::from(f32::EPSILON)));
    let mut least = 1.0f64;
    for &t in sources {
        match normal(t) {
            Some(n) => least = least.min(dot(wide(axis32), n)),
            None => return (axis32, -1.0),
        }
    }
    if least <= 0.0 {
        return (axis32, -1.0);
    }
    // Rounded down: the stored cone is never narrower than the true one.
    (axis32, -up_f32(-least))
}
