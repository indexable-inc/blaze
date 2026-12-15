//! The first branch is the world's existing (trait, Shape) index. Keep the
//! exact and Param reads separate, in that order, even when one is empty.
//! The second branch splits wide buckets such as impls for Wrap<A>, Wrap<B>.
//! It is owned by the FactCache row whose ordered columns it indexes. It
//! never reads a header, changes a read witness or outlives those columns.

use blaze_hash::HashMap;
use blaze_own::{Alloc, Vec};
use blaze_solve::prefilter::{self, Columns, Fingerprint};

use crate::{ItemKey, Shape, TyView, TypeCtx};

/// The principal trait of a trait object's rows `l` (its first row, if an `ExTrait`).
fn principal(cx: &impl TypeCtx, l: crate::ty::TyList) -> Option<ItemKey> {
    if cx.list_len(l) == 0 {
        return None;
    }
    let TyView::ExTrait(k, _) = cx.view(cx.list_get(l, 0)) else { return None };
    Some(k)
}

/// A concrete self bucket. Callers decide whether a parameter can use blanket impls.
pub(crate) fn shape_of(v: TyView, cx: &impl TypeCtx) -> Option<Shape> {
    Some(match v {
        TyView::Bool => Shape::Bool,
        TyView::Char => Shape::Char,
        TyView::Int(i) => Shape::Int(i),
        TyView::Uint(u) => Shape::Uint(u),
        TyView::Float(f) => Shape::Float(f),
        TyView::Str => Shape::Str,
        TyView::Never => Shape::Never,
        TyView::Tuple(l) => Shape::Tuple(cx.list_len(l)),
        TyView::Record(s, l) => Shape::Record(s.0, cx.list_len(l)),
        TyView::Union(l) => Shape::Union(cx.list_len(l)),
        TyView::Ref(m, _) => Shape::Ref(m),
        TyView::OutRef(_) => Shape::OutRef,
        TyView::Ptr(m, _) => Shape::Ptr(m),
        TyView::Array(..) => Shape::Array,
        TyView::Slice(_) => Shape::Slice,
        TyView::Pat(..) => Shape::Pat,
        TyView::Adt(k, _) => Shape::Adt(k),
        TyView::FnDef(k, _) => Shape::FnDef(k),
        TyView::FnPtr(l, _) => Shape::FnPtr(cx.list_len(l).saturating_sub(1)),
        // Neither futures nor closures can be named in impl headers.
        TyView::Closure(..) | TyView::ClosureOf { .. } | TyView::Future(..) | TyView::CoroutineOf { .. } => Shape::Closure,
        TyView::Opaque(k, _) => Shape::Opaque(k),
        TyView::Foreign(k) => Shape::Foreign(k),
        TyView::Dynamic(l) => Shape::Dynamic(principal(cx, l)),
        TyView::Param(_) | TyView::Alias { .. } | TyView::Infer(_) | TyView::Error => return None,
        TyView::ConstValue { .. } | TyView::ConstParam(_) | TyView::ConstInfer(_) => return None,
        TyView::ExTrait(..) | TyView::ExProj { .. } | TyView::ExAuto(_) => return None,
    })
}

pub(crate) fn impl_buckets(shape: Shape) -> impl Iterator<Item = Shape> {
    core::iter::once(shape).chain((shape != Shape::Param).then_some(Shape::Param))
}

/// Deep Self occupies the last four bytes. The producer writes all four
/// nonzero lanes together, or leaves them all zero. A partial key is
/// conservatively treated as unknown on either side.
fn deep_key(bytes: &[u8], stride: usize) -> u32 {
    let lanes = [bytes[0], bytes[stride], bytes[2 * stride], bytes[3 * stride]];
    if lanes.contains(&0) { 0 } else { u32::from_le_bytes(lanes) }
}

const DEEP: usize = prefilter::WIDTH - 4;

/// A reverse build makes each chain monotonically increasing in original
/// row number. One link per impl, no per-head vector allocations. The end
/// sentinel is the column length (never a valid ordinal).
pub(crate) struct ImplTree<'a> {
    heads: HashMap<u32, u32, Alloc<'a>>,
    next: Vec<u32, Alloc<'a>>,
    wildcard: u32,
    lane: usize,
}

/// Merge disjoint posting lists in original row order.
struct Candidates<'a> {
    links: &'a [u32],
    exact: u32,
    blanket: u32,
}

impl Iterator for Candidates<'_> {
    type Item = u32;

    fn next(&mut self) -> Option<u32> {
        let cursor = if self.exact < self.blanket { &mut self.exact } else { &mut self.blanket };
        let row = *cursor;
        if row == self.links.len() as u32 {
            return None;
        }
        *cursor = self.links[row as usize];
        Some(row)
    }
}

impl<'a> ImplTree<'a> {
    pub(crate) fn compile(cols: Columns<'_>, alloc: Alloc<'a>) -> Self {
        let stride = cols.stride as usize;
        let len = cols.len as usize;
        // Rank lanes by the largest rigid posting list plus its wildcards.
        // Counting distinct bytes alone favors mostly-wildcard columns.
        // Any deep byte bounds the full deep chain, even when its low
        // byte is constant. Prefer the full key on ties.
        let mut lane = DEEP;
        let mut best = cols.len;
        for p in (0..prefilter::WIDTH).rev() {
            let values = &cols.bytes[p * stride..p * stride + len];
            let mut counts = [0u32; 256];
            let mut largest = 0;
            for &v in values {
                let count = &mut counts[usize::from(v)];
                *count += 1;
                if v != 0 {
                    largest = largest.max(*count);
                }
            }
            let worst = largest + counts[0];
            if worst < best {
                lane = p.min(DEEP);
                best = worst;
                // A selective deep key already excludes at least 7/8 of
                // the bucket. Skip scoring all the shallow columns then.
                if best == 1 || (lane == DEEP && best <= cols.len / 8) {
                    break;
                }
            }
        }
        let mut heads = HashMap::new_in(alloc);
        let mut next = Vec::new_in(alloc);
        let mut wildcard = cols.len;
        if best < cols.len {
            next.resize(len, cols.len);
            for i in (0..cols.len).rev() {
                let at = lane * stride + i as usize;
                let key = if lane == DEEP { deep_key(&cols.bytes[at..], stride) } else { u32::from(cols.bytes[at]) };
                next[i as usize] = if key == 0 {
                    core::mem::replace(&mut wildcard, i)
                } else {
                    heads.insert(key, i).unwrap_or(cols.len)
                };
            }
        }
        Self { heads, next, wildcard, lane }
    }

    /// A goal wildcard admits every row.
    fn candidates(&self, goal: &Fingerprint) -> Option<Candidates<'_>> {
        let key = if self.lane == DEEP { deep_key(&goal[DEEP..], 1) } else { u32::from(goal[self.lane]) };
        if key == 0 || self.next.is_empty() {
            return None;
        }
        let exact = self.heads.get(&key).copied().unwrap_or(self.next.len() as u32);
        Some(Candidates { links: &self.next, exact, blanket: self.wildcard })
    }

    pub(crate) fn filter(&self, goal: &Fingerprint, cols: Columns<'_>, out: &mut Vec<u32, Alloc<'_>>) {
        let Some(rows) = self.candidates(goal) else {
            return prefilter::filter(goal, cols, out);
        };
        // Check every remaining lane too. Hash collisions can only add work.
        for row in rows {
            if goal.iter().enumerate().all(|(p, &g)| {
                let b = cols.bytes[p * cols.stride as usize + row as usize];
                g == 0 || b == 0 || b == g
            }) {
                out.push(row);
            }
        }
    }
}

#[cfg(test)]
mod tests;
