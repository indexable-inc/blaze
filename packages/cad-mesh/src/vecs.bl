//! The scratch structures several algorithms share: vectors grown with typed refusals, the
//! position classes ("spots") topology is read on, half-edges sorted into edges, a union-find,
//! and vertex-to-triangle adjacency. Every one is a plain vector in a handed allocator, built in
//! an order fixed by its input, with no hashing.

#![blaze::sans_io]

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap, replace_linear};

use crate::{item, slot};
use crate::geom::{P3, plus_zeros, point_order};

/// Tie an owned result to the capability that supplied its backing storage.
pub(crate) fn guard<'a, T: DropWith<Alloc<'a>> + 'a>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> LinearGuard<T, impl FnOnce(T) + 'a> {
    LinearGuard::new(value, move |v: T| v.drop_with(alloc))
}

/// Scope guard for scratch storage. Keep the capability paired with its buffer
/// through moves and early returns. Only the slice can be borrowed mutably, so
/// callers cannot swap out the allocation independently of its owner.
#[derive(Debug)]
pub(crate) struct V<'a, T> {
    data: cap::Vec<T>,
    alloc: Alloc<'a>,
}

impl<T> Drop for V<'_, T> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.data, cap::Vec::new()).drop_with(self.alloc);
    }
}

impl<'a, T> V<'a, T> {
    pub(crate) fn len(&self) -> usize {
        self.data.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.data.is_empty()
    }

    pub(crate) fn as_mut_slice(&mut self) -> &mut [T] {
        self.data.as_mut_slice()
    }

    pub(crate) fn into_vec(mut self) -> cap::Vec<T> {
        replace_linear(&mut self.data, cap::Vec::new())
    }

    pub(crate) fn new_in(alloc: Alloc<'a>) -> Self {
        Self { data: cap::Vec::new(), alloc }
    }

    pub(crate) fn try_with_capacity_in(len: usize, alloc: Alloc<'a>) -> Result<Self, AllocFailure> {
        with alloc = alloc {
            Ok(Self { data: cap::Vec::try_with_capacity(len)?, alloc })
        }
    }

    pub(crate) fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> {
        with alloc = self.alloc { self.data.try_reserve(additional) }
    }

    pub(crate) fn as_slice(&self) -> &[T] {
        self.data.as_slice()
    }

    pub(crate) fn clear(&mut self) {
        self.data.clear();
    }

    pub(crate) fn pop(&mut self) -> Option<T> {
        self.data.pop()
    }

    pub(crate) fn truncate(&mut self, len: usize) {
        self.data.truncate(len);
    }
}

impl<T: Copy> V<'_, T> {
    pub(crate) fn dedup(&mut self) where T: PartialEq {
        self.data.dedup();
    }

    pub(crate) fn dedup_by_key<K: PartialEq>(&mut self, key: impl Fn(&T) -> K) {
        let mut last = None;
        self.data.retain_mut(|item| {
            let next = key(item);
            if last.as_ref() == Some(&next) {
                return false;
            }
            last = Some(next);
            true
        });
    }
}

/// A single fallible append to a capability column.
#[inline]
pub(crate) fn append<T>(alloc: Alloc<'_>, v: &mut cap::Vec<T>, x: T) -> Result<(), AllocFailure> {
    with alloc = alloc { v.try_push(x).map_err(|refused| refused.why) }
}

#[inline]
pub(crate) fn push<T>(v: &mut V<'_, T>, x: T) -> Result<(), AllocFailure> {
    append(v.alloc, &mut v.data, x)
}

/// `len` copies of `value`.
pub(crate) fn filled<T: Copy>(len: usize, value: T, alloc: Alloc<'_>) -> Result<V<'_, T>, AllocFailure> {
    // Scratch columns are indexed by 32-bit mesh ids, plus at most one end marker.
    if len > at(u32::MAX).saturating_add(1) {
        return Err(AllocFailure::CapacityOverflow { what: "mesh scratch column", len, additional: 0 });
    }
    with alloc = alloc {
        Ok(V { data: cap::Vec::try_from_elem(value, len)?, alloc })
    }
}

pub(crate) fn scratch_copy<'a, T: Copy>(src: &[T], alloc: Alloc<'a>) -> Result<V<'a, T>, AllocFailure> {
    with alloc = alloc {
        Ok(V { data: cap::Vec::try_from_slice(src)?, alloc })
    }
}

/// `src` appended.
#[inline]
pub(crate) fn extend<T: Copy>(v: &mut V<'_, T>, src: &[T]) -> Result<(), AllocFailure> {
    with alloc = v.alloc { v.data.try_extend_from_slice(src) }
}

/// `0, 1, .., len - 1`.
pub(crate) fn counting(len: u32, alloc: Alloc<'_>) -> Result<V<'_, u32>, AllocFailure> {
    let mut v = V::try_with_capacity_in(blaze_int::idx(len), alloc)?;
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

/// Preorder bounds trees have nonempty leaves. A leaf always skips to the
/// next node, so a branch can use the impossible first ID offset MAX and
/// store its skip target in place of the leaf end. Its ID range is empty.
#[derive(Clone, Copy)]
pub(crate) struct TreeSpan {
    first: u32,
    end_or_after: u32,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<TreeSpan>() == 8);

impl TreeSpan {
    pub(crate) fn leaf(ids: core::ops::Range<u32>) -> Self {
        Self { first: ids.start, end_or_after: ids.end }
    }

    pub(crate) fn branch(after: u32) -> Self {
        Self { first: u32::MAX, end_or_after: after }
    }

    pub(crate) fn ids(self) -> core::ops::Range<u32> {
        self.first..self.end_or_after
    }

    pub(crate) fn after(self, cursor: usize) -> usize {
        if self.first == u32::MAX { at(self.end_or_after) } else { cursor + 1 }
    }
}

/// Gather three entries from a column in triangle order.
#[inline]
pub(crate) fn rows3<T: Copy>(column: &[T], [a, b, c]: [u32; 3]) -> Result<[T; 3], AllocFailure> {
    Ok([item(column, at(a))?, item(column, at(b))?, item(column, at(c))?])
}

/// The vertices grouped by position: `of_vertex[v]` is `v`'s spot, the spots numbered in the
/// order of their positions (`geom::point_order`, negative zero as positive), so the numbering is
/// a function of the positions alone. `first[s]` is the least vertex at spot `s`.
#[blaze::linear]
pub struct Spots {
    pub of_vertex: cap::Vec<u32>,
    pub first: cap::Vec<u32>,
}

impl DropWith<Alloc<'_>> for Spots {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.of_vertex.drop_with(alloc);
        self.first.drop_with(alloc);
    }
}

impl Spots {
    #[inline]
    pub(crate) fn count(&self) -> u32 {
        len32(self.first.len())
    }
}

pub(crate) fn spots<'s>(positions: &[P3], scratch: Alloc<'s>) -> Result<Spots, AllocFailure> {
    let Ok(n) = u32::try_from(positions.len()) else {
        return Err(AllocFailure::CapacityOverflow {
            what: "mesh spot indices", len: positions.len(), additional: 0,
        });
    };
    let mut order = counting(n, scratch)?;
    order.as_mut_slice().sort_unstable_by(|&a, &b| {
        let point = |i| plus_zeros(positions.get(at(i)).copied().unwrap_or_default());
        point_order(point(a), point(b)).then(a.cmp(&b))
    });
    let mut of_vertex = filled(at(n), 0u32, scratch)?;
    let mut first = V::new_in(scratch);
    let mut last: Option<P3> = None;
    for &v in order.as_slice().iter() {
        let p = plus_zeros(item(positions, at(v))?);
        let same = match last {
            Some(q) => point_order(p, q).is_eq(),
            None => false,
        };
        if !same {
            push(&mut first, v)?;
            last = Some(p);
        }
        *slot(of_vertex.as_mut_slice(), at(v))? = len32(first.len()).saturating_sub(1);
    }
    Ok(Spots { of_vertex: of_vertex.into_vec(), first: first.into_vec() })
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
    let mut out: V<'s, Half> = V::try_with_capacity_in(triangles.len() * 3, scratch)?;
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
    out.as_mut_slice().sort_unstable();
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
            let Some(&parent) = self.parent.as_slice().get(at(x)) else { break };
            if parent == x {
                break;
            }
            let Some(&up) = self.parent.as_slice().get(at(parent)) else { break };
            let Some(entry) = self.parent.as_mut_slice().get_mut(at(x)) else { break };
            *entry = up;
            x = up;
        }
        x
    }

    pub(crate) fn union(&mut self, a: u32, b: u32) {
        let (ra, rb) = (self.find(a), self.find(b));
        if let Some(entry) = self.parent.as_mut_slice().get_mut(at(ra.max(rb))) {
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
        let Some([lo, hi, ..]) = self.start.as_slice().get(at(v)..) else { return &[] };
        self.tris.as_slice().get(at(*lo)..at(*hi)).unwrap_or_default()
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
        *slot(start.as_mut_slice(), at(v).saturating_add(1))? += 1;
    }
    let mut total = 0u32;
    for entry in start.as_mut_slice().iter_mut() {
        total += *entry;
        *entry = total;
    }
    let mut fill = scratch_copy(start.as_slice(), scratch)?;
    let mut tris = filled(at(total), 0u32, scratch)?;
    for (t, tri) in triangles.iter().enumerate() {
        for &v in tri {
            let next = slot(fill.as_mut_slice(), at(v))?;
            *slot(tris.as_mut_slice(), at(*next))? = len32(t);
            *next += 1;
        }
    }
    Ok(Adjacency { start, tris })
}
