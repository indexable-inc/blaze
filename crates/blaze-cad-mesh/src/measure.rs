//! Measures of a mesh: its box, area, connected components, and the mass properties of the solid
//! a verified mesh bounds.
//!
//! Mass properties are the exact polyhedral integrals by the canonical-tetrahedron covariance
//! method (J. Blow and A. Binstock, "How to find the inertia tensor (or other mass properties)
//! of a 3D solid body represented by a triangle mesh", 2004; the same integrals as F. Tonon,
//! "Explicit exact formulas for the 3-D tetrahedron inertia tensor in terms of its vertex
//! coordinates", J. Math. Stat. 1(1), 2004): the solid is the signed sum of the tetrahedra from a
//! reference point `o` to each triangle `(a, b, c)`; tetrahedron `t` has volume `det/6` and
//! second moment `C_t = det/120 · (a aᵀ + b bᵀ + c cᵀ + s sᵀ)` with `det = a · (b × c)` and
//! `s = a + b + c` (positions relative to `o`). Summed: `V`, the first moment and
//! `C = ∫ x xᵀ dV`; moved to the centroid `c`, `C_c = C − V c cᵀ`; the inertia tensor for unit
//! density is `I = tr(C_c) 1 − C_c`. Exact up to rounding: everything is `f64`, summed in
//! triangle order, `o` the middle of the box so fewer digits cancel.

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, DropWith, cap::Vec};
use blaze_units::{Area, Length, Volume};

use crate::check::Verified;
use crate::geom::{Aabb, D3, M3, add, cross, distance, dot, length, length_up, scale, sub, tri_normal, unit, wide};
use crate::ids::VertexId;
use crate::mesh::MeshView;
use crate::{item, slot};
use crate::vecs::{Dsu, Half, V, at, edge_runs, filled, halves, len32, rows3, spots};
use crate::weld::least_first;

/// The box of every vertex (used or not).
pub fn bounds(view: &MeshView<'_>) -> Aabb {
    let mut b = Aabb::EMPTY;
    for &p in view.positions() {
        b.include(p);
    }
    b
}

/// The box of the triangles alone. A distant unused vertex must not change
/// a solid's dimensions or the numerical origin of its mass integrals.
pub fn surface_bounds(view: &MeshView<'_>) -> Aabb {
    let mut b = Aabb::EMPTY;
    for &v in view.triangles().iter().flatten() {
        b.include(view.position(VertexId(v)));
    }
    b
}

/// The surface's area, summed in triangle order.
pub fn area(view: &MeshView<'_>) -> f64 {
    let mut total = 0.0;
    for [a, b, c] in view.iter_corners() {
        total += length(tri_normal(wide(a), wide(b), wide(c))) * 0.5;
    }
    total
}

/// Each triangle's connected component, the components numbered in the order of their first
/// triangle. Two triangles are connected when they share an edge (a pair of positions).
#[derive(Debug)]
#[blaze::linear]
pub struct Components {
    pub of_triangle: Vec<u32>,
    pub count: u32,
}

impl DropWith<Alloc<'_>> for Components {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.of_triangle.drop_with(alloc);
    }
}

/// `view`'s components, in `alloc` (which also holds the scratch, freed before return).
pub fn components<'a>(view: &MeshView<'_>, alloc: Alloc<'a>) -> Result<Components, AllocFailure> {
    let spots = spots(view.positions(), alloc)?;
    let halves = halves(view.triangles(), &spots.of_vertex, alloc);
    spots.drop_with(alloc);
    components_from(halves?.as_slice(), view.triangle_count(), alloc)
}

pub(crate) fn components_from<'a>(halves: &[Half], triangles: u32, alloc: Alloc<'a>) -> Result<Components, AllocFailure> {
    let mut dsu = Dsu::new(triangles, alloc)?;
    for (start, end) in edge_runs(halves) {
        let run = halves.get(start..end).ok_or_else(|| crate::column_overflow(halves.len(), end))?;
        if let Some((first, rest)) = run.split_first() {
            for h in rest {
                dsu.union(first.tri, h.tri);
            }
        }
    }
    let mut number: V<'_, u32> = filled(at(triangles), u32::MAX, alloc)?;
    let mut of_triangle = filled(at(triangles), 0u32, alloc)?;
    let mut count = 0u32;
    for (t, component) in of_triangle.as_mut_slice().iter_mut().enumerate() {
        let root = dsu.find(len32(t));
        let id = slot(number.as_mut_slice(), at(root))?;
        if *id == u32::MAX {
            *id = count;
            count += 1;
        }
        *component = *id;
    }
    Ok(Components { of_triangle: of_triangle.into_vec(), count })
}

/// The mass properties of the solid a verified mesh bounds (positions in metres), for unit
/// density. Volume and area are blaze-units' typed answers; a material's mass is
/// `Density * volume`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct MassProps {
    pub volume: Volume,
    pub area: Area,
    /// Metres.
    pub centroid: D3,
    /// The inertia tensor about the centroid, axes those of the mesh, for unit density (scale by
    /// the density for a material's).
    pub inertia: M3,
}

/// See the module's documentation for the method.
pub fn mass_properties(mesh: &Verified<'_>) -> MassProps {
    let view = mesh.view();
    let o = surface_bounds(&view).centre();
    let mut volume = 0.0f64;
    let mut first = [0.0f64; 3];
    let mut c = [[0.0f64; 3]; 3];
    for p in view.iter_corners() {
        let [a, b, cc] = p.map(|point| sub(wide(point), o));
        let det = dot(a, cross(b, cc));
        let s = add(add(a, b), cc);
        volume += det / 6.0;
        first = add(first, scale(s, det / 24.0));
        let [ax, ay, az] = a;
        let [bx, by, bz] = b;
        let [cx, cy, cz] = cc;
        let [sx, sy, sz] = s;
        let axes = [(ax, bx, cx, sx), (ay, by, cy, sy), (az, bz, cz, sz)];
        for (row, (ai, bi, ci, si)) in c.iter_mut().zip(axes) {
            for (entry, (aj, bj, cj, sj)) in row.iter_mut().zip(axes) {
                *entry += det / 120.0 * (ai * aj + bi * bj + ci * cj + si * sj);
            }
        }
    }
    let centre = scale(first, 1.0 / volume);
    for (row, ci) in c.iter_mut().zip(centre) {
        for (entry, cj) in row.iter_mut().zip(centre) {
            *entry -= volume * ci * cj;
        }
    }
    let [[xx, xy, xz], [yx, yy, yz], [zx, zy, zz]] = c;
    let trace = xx + yy + zz;
    let inertia = [[trace - xx, -xy, -xz], [-yx, trace - yy, -yz], [-zx, -zy, trace - zz]];
    // A verified mesh is finite and closed with positive volume, so both are finite.
    MassProps { volume: Volume::m3(volume), area: Area::m2(area(&view)), centroid: add(o, centre), inertia }
}

/// The signed volume of a closed triangle set about `o`, summed in order: for hulls and pieces.
pub(crate) fn signed_volume(points: &[[f32; 3]], triangles: &[[u32; 3]], o: D3) -> f64 {
    let mut volume = 0.0;
    for tri in triangles {
        // A missing vertex invalidates the integral rather than dropping a face.
        let Ok(corners) = rows3(points, *tri) else { return f64::NAN };
        let [a, b, c] = corners.map(|p| sub(wide(p), o));
        volume += dot(a, cross(b, c)) / 6.0;
    }
    volume
}

/// Topological invariants of a mesh on welded unique positions (`spots`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Topology {
    /// Distinct vertex positions (ignoring normal/UV split duplicates).
    pub vertices: u32,
    /// Distinct undirected position edges.
    pub edges: u32,
    /// Triangles in the mesh.
    pub triangles: u32,
    /// Edge-connected shell components.
    pub components: u32,
    /// Boundary edges with exactly one incident triangle (0 for a watertight mesh).
    pub open_edges: u32,
    /// Edges with more than two incident triangles (0 for a manifold mesh).
    pub non_manifold_edges: u32,
    /// Euler characteristic `V - E + F`.
    pub euler: i64,
    /// Exact total topological genus (number of through-holes / handles) when the mesh is closed
    /// and edge-manifold (`C - (V - E + F) / 2`); `None` when open or non-manifold.
    pub genus: Option<u32>,
}

/// Compute exact topological invariants (`V`, `E`, `F`, connected components, Euler characteristic,
/// and through-hole genus) of `view` on welded unique positions.
pub fn topology(view: &MeshView<'_>, scratch: Alloc<'_>) -> Result<Topology, AllocFailure> {
    let triangles = view.triangle_count();
    if triangles == 0 {
        return Ok(Topology {
            vertices: 0,
            edges: 0,
            triangles: 0,
            components: 0,
            open_edges: 0,
            non_manifold_edges: 0,
            euler: 0,
            genus: Some(0),
        });
    }
    let sp = crate::vecs::guard(spots(view.positions(), scratch)?, scratch);
    let hs = halves(view.triangles(), &sp.of_vertex, scratch)?;
    // Count only unique position spots actually referenced by triangles (isolated vertices do not
    // contribute to the surface's Euler characteristic).
    let mut used = filled(at(sp.count()), false, scratch)?;
    for tri in view.triangles() {
        for &v in tri {
            *slot(used.as_mut_slice(), at(item(&sp.of_vertex, at(v))?))? = true;
        }
    }
    let vertices = len32(used.as_slice().iter().filter(|&&u| u).count());
    let mut edges = 0u32;
    let mut open_edges = 0u32;
    let mut non_manifold_edges = 0u32;
    for (start, end) in edge_runs(hs.as_slice()) {
        edges += 1;
        let deg = end - start;
        if deg == 1 {
            open_edges += 1;
        } else if deg > 2 {
            non_manifold_edges += 1;
        }
    }
    let comps = components_from(hs.as_slice(), triangles, scratch)?;
    let components = comps.count;
    comps.drop_with(scratch);
    let euler = i64::from(vertices) - i64::from(edges) + i64::from(triangles);
    let genus = if open_edges == 0 && non_manifold_edges == 0 {
        let two_g = 2 * i64::from(components) - euler;
        if two_g >= 0 && two_g % 2 == 0 {
            // E <= 3F, C <= F, so g <= 2F and MeshView bounds F by u32::MAX / 3.
            let Ok(genus) = u32::try_from(two_g / 2) else {
                return Err(AllocFailure::CapacityOverflow {
                    what: "mesh genus", len: at(triangles), additional: at(triangles),
                });
            };
            Some(genus)
        } else {
            None
        }
    } else {
        None
    };
    Ok(Topology {
        vertices,
        edges,
        triangles,
        components,
        open_edges,
        non_manifold_edges,
        euler,
        genus,
    })
}

/// Options for [`crease_profile`]: dihedral cosine thresholds separating smooth, bevel/chamfer,
/// and sharp crease edges.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct CreaseProfileOpts<'s> {
    /// Cosine of the minimum dihedral angle treated as a bevel/transition edge
    /// (default: `cos(15°) ≈ 0.9659258`).
    pub cos_bevel: f32 = 0.965_925_8,
    /// Cosine of the minimum dihedral angle treated as a sharp crease
    /// (default: `cos(60°) = 0.5`).
    pub cos_sharp: f32 = 0.5,
    pub scratch: Alloc<'s>,
}

/// Dihedral edge classification of a mesh: separates smooth surfaces, bevel/chamfer transitions
/// (`[15°, 60°)` by default), and sharp architectural creases (`>= 60°`).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct CreaseProfile {
    pub smooth_edges: u32,
    pub bevel_edges: u32,
    pub sharp_edges: u32,
    /// Total length of all bevel-angle edges (`cos_sharp < dot(n0, n1) <= cos_bevel`).
    pub bevel_edge_length: Length,
    /// Total length of all sharp crease edges (`dot(n0, n1) <= cos_sharp`).
    pub sharp_edge_length: Length,
    /// Total area of triangles incident to at least one bevel-angle edge.
    pub bevel_band_area: Area,
}

/// Classify every manifold edge of `view` by its geometric dihedral angle, deterministically and
/// independently of input vertex/triangle numbering.
pub fn crease_profile(view: &MeshView<'_>, o: CreaseProfileOpts<'_>) -> Result<CreaseProfile, AllocFailure> {
    let tris = view.triangle_count();
    if tris == 0 {
        return Ok(CreaseProfile {
            smooth_edges: 0,
            bevel_edges: 0,
            sharp_edges: 0,
            bevel_edge_length: Length::ZERO,
            sharp_edge_length: Length::ZERO,
            bevel_band_area: Area::m2(0.0),
        });
    }
    let s = o.scratch;
    let sp = crate::vecs::guard(spots(view.positions(), s)?, s);
    let hs = halves(view.triangles(), &sp.of_vertex, s)?;
    let mut normals: V<'_, Option<D3>> = filled(at(tris), None, s)?;
    let mut areas: V<'_, f64> = filled(at(tris), 0.0, s)?;
    let position = |i| -> Result<D3, AllocFailure> {
        Ok(wide(item(view.positions(), at(item(&sp.first, at(i))?))?))
    };
    for ((&raw, area), normal) in view.triangles().iter().zip(areas.as_mut_slice().iter_mut()).zip(normals.as_mut_slice().iter_mut()) {
        let [a, b, c] = least_first(rows3(&sp.of_vertex, raw)?);
        let n = tri_normal(position(a)?, position(b)?, position(c)?);
        *area = length(n) * 0.5;
        *normal = unit(n);
    }

    let cos_bevel = f64::from(o.cos_bevel);
    let cos_sharp = f64::from(o.cos_sharp);
    let mut smooth_edges = 0u32;
    let mut bevel_edges = 0u32;
    let mut sharp_edges = 0u32;
    let mut bevel_len = 0.0f64;
    let mut sharp_len = 0.0f64;
    let mut on_bevel = filled(at(tris), false, s)?;

    for (start, end) in edge_runs(hs.as_slice()) {
        if end - start != 2 {
            continue;
        }
        let h0 = item(hs.as_slice(), start)?;
        let h1 = item(hs.as_slice(), start + 1)?;
        let Some(n0) = item(normals.as_slice(), at(h0.tri))? else { continue };
        let Some(n1) = item(normals.as_slice(), at(h1.tri))? else { continue };
        let c = dot(n0, n1);
        let elen = distance(position(h0.lo)?, position(h0.hi)?);
        if c <= cos_sharp {
            sharp_edges += 1;
            sharp_len += elen;
        } else if c <= cos_bevel {
            bevel_edges += 1;
            bevel_len += elen;
            *slot(on_bevel.as_mut_slice(), at(h0.tri))? = true;
            *slot(on_bevel.as_mut_slice(), at(h1.tri))? = true;
        } else {
            smooth_edges += 1;
        }
    }

    let mut band_area = 0.0f64;
    for (&bevel, &area) in on_bevel.as_slice().iter().zip(areas.as_slice().iter()) {
        if bevel {
            band_area += area;
        }
    }
    Ok(CreaseProfile {
        smooth_edges,
        bevel_edges,
        sharp_edges,
        bevel_edge_length: length_up(bevel_len),
        sharp_edge_length: length_up(sharp_len),
        bevel_band_area: Area::m2(band_area),
    })
}
