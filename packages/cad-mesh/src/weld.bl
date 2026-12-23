//! Welding: a triangle soup (three positions a triangle, as a mesher or a file gives them) to an
//! indexed mesh, by EXACT positions: two corners are one vertex when their coordinates are equal
//! as numbers (negative zero equal to zero), found by sorting, never by hashing to a tolerance
//! (a tolerance merges what is near and splits what straddles a cell; the kernel's mesher puts
//! shared corners at bit-equal positions, so exact is the right weld for it).
//!
//! Then, in order: a triangle with two corners at one vertex is dropped (counted as degenerate);
//! each triangle is turned to start at its least vertex, keeping its orientation; of triangles
//! equal after that, one is kept (counted as duplicates); with [`Twins::Remove`], each pair of
//! triangles on the same three vertices in opposite orientations is dropped (counted as twins):
//! the faces two solids glued together share, which are inside the union.
//!
//! ORDER-FREE: the output is a function of the soup as a multiset of triangles (up to the corner
//! each starts at): vertices are numbered in position order, triangles sorted by
//! `(vertices, part, role)`. Normals are the smooth area-weighted ones of
//! [`crate::vertex_normals`]; split them with [`crate::shade()`].

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, DropWith};

use crate::{MeshLimits, slot};
use crate::geom::{P3, plus_zeros, point_order};
use crate::ids::{MaterialRole, PartId, TriId};
use crate::mesh::{Column, Mesh, MeshVecs, ShapeError, built};
use crate::shade::{ShadeError, vertex_normals};
use crate::vecs::{V, at, counting, filled, len32, push, rows3};

/// What to do with pairs of opposite triangles on the same three vertices.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Twins {
    Keep,
    Remove,
}

/// A triangle soup: corners counter-clockwise from outside, with each triangle's part and role.
#[derive(Clone, Copy, Debug)]
pub struct Soup<'s> {
    pub corners: &'s [[P3; 3]],
    pub parts: &'s [PartId],
    pub roles: &'s [MaterialRole],
}

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct WeldOpts<'a, 's> {
    pub twins: Twins,
    pub limits: MeshLimits,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// The welded mesh and what was dropped.
#[derive(Debug)]
pub struct Welded<'a> {
    pub mesh: Mesh<'a>,
    pub degenerate: u32,
    pub duplicates: u32,
    /// Pairs dropped (two triangles each).
    pub twins: u32,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum WeldError {
    Length { column: Column, len: usize, want: usize },
    TooManyTriangles { triangles: usize, most: u32 },
    TooManyVertices { vertices: usize, most: u32 },
    NonFinite { tri: TriId, corner: u8, at: P3 },
    Normals(ShadeError),
    Alloc(AllocFailure),
    /// The mesh built here did not fit together: a bug in `weld`.
    Built(ShapeError),
}

pub fn weld<'a>(soup: Soup<'_>, opts: WeldOpts<'a, '_>) -> Result<Welded<'a>, WeldError> {
    let scratch = opts.scratch;
    let t = soup.corners.len();
    // Corner ids, including the exclusive end of the permutation, must fit u32.
    let most = opts.limits.most_triangles.min(u32::MAX / 3);
    let corners = t.checked_mul(3).filter(|_| t <= at(most))
        .ok_or(WeldError::TooManyTriangles { triangles: t, most })?;
    if soup.parts.len() != t {
        return Err(WeldError::Length { column: Column::Parts, len: soup.parts.len(), want: t });
    }
    if soup.roles.len() != t {
        return Err(WeldError::Length { column: Column::Roles, len: soup.roles.len(), want: t });
    }
    for (i, tri) in soup.corners.iter().enumerate() {
        for (k, p) in tri.iter().enumerate() {
            if !p.iter().all(|x| x.is_finite()) {
                let corner = if k == 0 { 0 } else if k == 1 { 1 } else { 2 };
                return Err(WeldError::NonFinite { tri: TriId(len32(i)), corner, at: *p });
            }
        }
    }
    // The permutation only contains corner ids below 3 * t.
    let corner_at = |c: u32| -> P3 {
        let point = soup.corners.get(at(c / 3)).and_then(|tri| tri.get(at(c % 3)));
        plus_zeros(point.copied().unwrap_or_default())
    };
    let mut order = counting(len32(corners), scratch)?;
    order.as_mut_slice().sort_unstable_by(|&a, &b| point_order(corner_at(a), corner_at(b)).then(a.cmp(&b)));
    let mut vertex_of = filled(corners, 0u32, scratch)?;
    let mut positions: V<'_, P3> = V::new_in(scratch);
    for &c in order.as_slice().iter() {
        let p = corner_at(c);
        if positions.as_slice().last().map_or(true, |&q| point_order(p, q).is_ne()) {
            push(&mut positions, p)?;
        }
        *slot(vertex_of.as_mut_slice(), at(c))? = len32(positions.len()).saturating_sub(1);
    }
    let mut degenerate = 0u32;
    let mut keyed: V<'_, ([u32; 3], PartId, MaterialRole)> = V::try_with_capacity_in(t, scratch)?;
    for ((vertices, &part), &role) in vertex_of.as_slice().chunks_exact(3).zip(soup.parts).zip(soup.roles) {
        let &[a, b, c] = vertices else {
            return Err(WeldError::Length { column: Column::Triangles, len: vertices.len(), want: 3 });
        };
        if a == b || b == c || a == c {
            degenerate += 1;
            continue;
        }
        push(&mut keyed, (least_first([a, b, c]), part, role))?;
    }
    keyed.as_mut_slice().sort_unstable();
    let before = keyed.len();
    keyed.dedup_by_key(|x| x.0);
    let duplicates = len32(before - keyed.len());
    let mut keep = filled(keyed.len(), true, scratch)?;
    let mut twins = 0u32;
    if opts.twins == Twins::Remove {
        let mut sets: V<'_, ([u32; 3], u32)> = V::try_with_capacity_in(keyed.len(), scratch)?;
        for (i, k) in keyed.as_slice().iter().enumerate() {
            let mut s = k.0;
            s.sort_unstable();
            push(&mut sets, (s, len32(i)))?;
        }
        sets.as_mut_slice().sort_unstable();
        // Duplicates are gone, so a set holds at most its two orientations.
        for pair in sets.as_slice().windows(2) {
            if let [left, right] = pair {
                if left.0 == right.0 {
                    *slot(keep.as_mut_slice(), at(left.1))? = false;
                    *slot(keep.as_mut_slice(), at(right.1))? = false;
                    twins += 1;
                }
            }
        }
    }
    let mut used = filled(positions.len(), u32::MAX, scratch)?;
    for (k, &retain) in keyed.as_slice().iter().zip(keep.as_slice().iter()) {
        if retain {
            for &v in &k.0 {
                *slot(used.as_mut_slice(), at(v))? = 0;
            }
        }
    }
    let mut out: MeshVecs<'a> = MeshVecs::new(opts.alloc);
    for (&position, slot) in positions.as_slice().iter().zip(used.as_mut_slice().iter_mut()) {
        if *slot == 0 {
            if out.data.positions.len() >= at(opts.limits.most_vertices) {
                return Err(WeldError::TooManyVertices {
                    vertices: out.data.positions.len() + 1,
                    most: opts.limits.most_vertices,
                });
            }
            *slot = len32(out.data.positions.len());
            crate::vecs::append(out.alloc, &mut out.data.positions, position)?;
            crate::vecs::append(out.alloc, &mut out.data.normals, [0.0; 3])?;
        }
    }
    for (k, &retain) in keyed.as_slice().iter().zip(keep.as_slice().iter()) {
        if retain {
            crate::vecs::append(out.alloc, &mut out.data.triangles, rows3(used.as_slice(), k.0)?)?;
            crate::vecs::append(out.alloc, &mut out.data.parts, k.1)?;
            crate::vecs::append(out.alloc, &mut out.data.roles, k.2)?;
        }
    }
    let mesh = built(out).map_err(WeldError::Built)?;
    let normals = vertex_normals(&mesh.view(), opts.alloc).map_err(WeldError::Normals)?;
    let mut vecs = mesh.into_vecs();
    blaze_own::replace_linear(&mut vecs.data.normals, normals).drop_with(opts.alloc);
    Ok(Welded { mesh: built(vecs).map_err(WeldError::Built)?, degenerate, duplicates, twins })
}

/// The triangle turned to start at its least vertex, keeping its orientation.
#[inline]
pub(crate) fn least_first<T: Ord + Copy>(v: [T; 3]) -> [T; 3] {
    let [a, b, c] = v;
    v.min([b, c, a]).min([c, a, b])
}
