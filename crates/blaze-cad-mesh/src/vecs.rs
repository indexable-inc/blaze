//! The scratch structures several algorithms share: vectors grown with typed refusals, the
//! position classes ("spots") topology is read on, half-edges sorted into edges, a union-find,
//! and vertex-to-triangle adjacency. Every one is a plain vector in a handed allocator, built in
//! an order fixed by its input, with no hashing.

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, Vec};

use crate::{item, slot};
use crate::geom::{P3, plus_zeros, point_order};

pub(crate) type V<'a, T> = Vec<T, Alloc<'a>>;

/// `x` pushed, or the refusal.
#[inline(always)]
pub(crate) fn push<T>(v: &mut V<'_, T>, x: T) -> Result<(), AllocFailure> {
    v.try_push(x).map_err(|refused| refused.why)
}

/// `len` copies of `value`.
pub(crate) fn filled<T: Copy>(len: usize, value: T, alloc: Alloc<'_>) -> Result<V<'_, T>, AllocFailure> {
    // Scratch columns are indexed by 32-bit mesh ids, plus at most one end marker.
    if len > at(u32::MAX).saturating_add(1) {
        return Err(AllocFailure::CapacityOverflow { what: "mesh scratch column", len, additional: 0 });
    }
    let mut v = Vec::try_with_capacity_in(len, alloc)?;
    v.resize(len, value);
    Ok(v)
}

/// A copy of `src`.
pub(crate) fn copied<'a, T: Copy>(src: &[T], alloc: Alloc<'a>) -> Result<V<'a, T>, AllocFailure> {
    let mut v = Vec::try_with_capacity_in(src.len(), alloc)?;
    v.try_extend_from_slice(src)?;
    Ok(v)
}

/// `src` appended.
#[inline]
pub(crate) fn extend<T: Copy>(v: &mut V<'_, T>, src: &[T]) -> Result<(), AllocFailure> {
    v.try_extend_from_slice(src)
}

/// `0, 1, .., len - 1`.
pub(crate) fn counting(len: u32, alloc: Alloc<'_>) -> Result<V<'_, u32>, AllocFailure> {
    let mut v = Vec::try_with_capacity_in(blaze_int::idx(len), alloc)?;
    for i in 0..len {
        push(&mut v, i)?;
    }
    Ok(v)
}

/// A count of a slice the caller has already bounded by `u32` (every mesh view is).
#[inline]
pub(crate) fn len32(len: usize) -> u32 {
    // A `MeshView` refuses any column longer than `u32::MAX`, and every slice counted here is
    // one of a view's or no longer than one.
    u32::try_from(len).unwrap_or(u32::MAX)
}

#[inline]
pub(crate) fn at(i: u32) -> usize {
    blaze_int::idx(i)
}

/// Gather three entries from a column in triangle order.
#[inline]
pub(crate) fn rows3<T: Copy>(column: &[T], [a, b, c]: [u32; 3]) -> Result<[T; 3], AllocFailure> {
    Ok([item(column, at(a))?, item(column, at(b))?, item(column, at(c))?])
}

/// The vertices grouped by position: `of_vertex[v]` is `v`'s spot, the spots numbered in the
/// order of their positions (`geom::point_order`, negative zero as positive), so the numbering is
/// a function of the positions alone. `first[s]` is the least vertex at spot `s`.
pub struct Spots<'s> {
    pub of_vertex: Vec<u32, Alloc<'s>>,
    pub first: Vec<u32, Alloc<'s>>,
}

impl Spots<'_> {
    #[inline]
    pub(crate) fn count(&self) -> u32 {
        len32(self.first.len())
    }
}

pub(crate) fn spots<'s>(positions: &[P3], scratch: Alloc<'s>) -> Result<Spots<'s>, AllocFailure> {
    let n = u32::try_from(positions.len()).map_err(|_| AllocFailure::CapacityOverflow {
        what: "mesh spot indices", len: positions.len(), additional: 0,
    })?;
    let mut order = counting(n, scratch)?;
    order.sort_unstable_by(|&a, &b| {
        let point = |i| plus_zeros(positions.get(at(i)).copied().unwrap_or_default());
        point_order(point(a), point(b)).then(a.cmp(&b))
    });
    let mut of_vertex = filled(at(n), 0u32, scratch)?;
    let mut first: V<'s, u32> = Vec::new_in(scratch);
    let mut last: Option<P3> = None;
    for &v in order.iter() {
        let p = plus_zeros(item(positions, at(v))?);
        let same = match last {
            Some(q) => point_order(p, q).is_eq(),
            None => false,
        };
        if !same {
            push(&mut first, v)?;
            last = Some(p);
        }
        *slot(&mut of_vertex, at(v))? = len32(first.len()).saturating_sub(1);
    }
    Ok(Spots { of_vertex, first })
}

/// One side of an edge: triangle `tri`'s edge from its corner `slot` to corner `slot + 1`, between
/// spots `lo < hi`; `forward` when it runs from `lo` to `hi`. Sorted, the halves of one edge are
/// neighbours.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) struct Half {
    pub(crate) lo: u32,
    pub(crate) hi: u32,
    pub(crate) tri: u32,
    pub(crate) slot: u8,
    pub(crate) forward: bool,
}

/// Every half-edge of `triangles` over `spot`, sorted by edge then triangle; a triangle side whose
/// two ends are one spot is left out (the verifier names such a triangle before it asks).
pub(crate) fn halves<'s>(triangles: &[[u32; 3]], spot: &[u32], scratch: Alloc<'s>) -> Result<V<'s, Half>, AllocFailure> {
    // Three corners per triangle fit in usize because the slice holds 12 bytes per triangle.
    let mut out: V<'s, Half> = Vec::try_with_capacity_in(triangles.len() * 3, scratch)?;
    for (t, tri) in triangles.iter().enumerate() {
        let [x, y, z] = rows3(spot, *tri)?;
        for (slot, a, b) in [(0u8, x, y), (1, y, z), (2, z, x)] {
            if a == b {
                continue;
            }
            let (lo, hi, forward) = if a < b { (a, b, true) } else { (b, a, false) };
            push(&mut out, Half { lo, hi, tri: len32(t), slot, forward })?;
        }
    }
    out.sort_unstable();
    Ok(out)
}

/// The runs of `halves` that are one edge each: `(start, end)` index ranges, in order.
pub(crate) fn edge_runs(halves: &[Half]) -> impl Iterator<Item = (usize, usize)> + '_ {
    let mut start = 0;
    core::iter::from_fn(move || {
        let first = halves.get(start)?;
        let mut end = start + 1;
        while halves.get(end).is_some_and(|h| h.lo == first.lo && h.hi == first.hi) {
            end += 1;
        }
        let run = (start, end);
        start = end;
        Some(run)
    })
}

/// Union-find whose root is always the least member of its class, so classes and their roots
/// are a function of the unions made, in any order.
pub(crate) struct Dsu<'s> {
    parent: V<'s, u32>,
}

impl<'s> Dsu<'s> {
    pub(crate) fn new(n: u32, scratch: Alloc<'s>) -> Result<Dsu<'s>, AllocFailure> {
        Ok(Dsu { parent: counting(n, scratch)? })
    }

    /// `x`'s root, halving the path on the way (iterative: no recursion).
    pub(crate) fn find(&mut self, mut x: u32) -> u32 {
        // Every non-root parent is strictly smaller, so even without halving at most x hops remain.
        for _ in 0..x {
            let Some(&parent) = self.parent.get(at(x)) else { break };
            if parent == x {
                break;
            }
            let Some(&up) = self.parent.get(at(parent)) else { break };
            let Some(entry) = self.parent.get_mut(at(x)) else { break };
            *entry = up;
            x = up;
        }
        x
    }

    pub(crate) fn union(&mut self, a: u32, b: u32) {
        let (ra, rb) = (self.find(a), self.find(b));
        if let Some(entry) = self.parent.get_mut(at(ra.max(rb))) {
            *entry = ra.min(rb);
        }
    }
}

/// Vertex-to-triangle adjacency in compressed rows: the triangles at vertex `v` are
/// `tris[start[v]..start[v + 1]]`, in increasing order.
pub(crate) struct Adjacency<'s> {
    pub(crate) start: V<'s, u32>,
    pub(crate) tris: V<'s, u32>,
}

impl Adjacency<'_> {
    #[inline]
    pub(crate) fn of(&self, v: u32) -> &[u32] {
        let Some([lo, hi, ..]) = self.start.get(at(v)..) else { return &[] };
        self.tris.get(at(*lo)..at(*hi)).unwrap_or_default()
    }
}

pub(crate) fn adjacency<'s>(triangles: &[[u32; 3]], vertices: u32, scratch: Alloc<'s>) -> Result<Adjacency<'s>, AllocFailure> {
    let rows = at(vertices).checked_add(1).ok_or(AllocFailure::CapacityOverflow {
        what: "mesh adjacency rows", len: at(vertices), additional: 1,
    })?;
    if triangles.len() > at(u32::MAX / 3) {
        return Err(AllocFailure::CapacityOverflow { what: "mesh adjacency corners", len: triangles.len(), additional: 0 });
    }
    let mut start = filled(rows, 0u32, scratch)?;
    for &v in triangles.iter().flatten() {
        *slot(&mut start, at(v).saturating_add(1))? += 1;
    }
    let mut total = 0u32;
    for entry in start.iter_mut() {
        total += *entry;
        *entry = total;
    }
    let mut fill = copied(&start, scratch)?;
    let mut tris = filled(at(total), 0u32, scratch)?;
    for (t, tri) in triangles.iter().enumerate() {
        for &v in tri {
            let next = slot(&mut fill, at(v))?;
            *slot(&mut tris, at(*next))? = len32(t);
            *next += 1;
        }
    }
    Ok(Adjacency { start, tris })
}
