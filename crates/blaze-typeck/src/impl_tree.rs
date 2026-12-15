//! The first branch is the world's existing (trait, Shape) index. Keep the
//! exact and Param reads separate, in that order, even when one is empty.
//! The second branch splits wide buckets such as impls for Wrap<A>, Wrap<B>.
//! It is owned by the FactCache row whose ordered columns it indexes. It
//! never reads a header, changes a read witness or outlives those columns.

use crate::error::{CheckError, table_alloc};
use blaze_own::blaze_int::idx;
use blaze_own::cap::CompactVec;
use blaze_own::{Alloc, Vec};
use blaze_solve::prefilter::{self, Columns, Fingerprint};

use crate::{
    BitMatVerdict, ItemKey, List, PNode, PTy, PortableTys, Reads, ResolveError, Shape,
    TraitBitMatrix, TraitBitRow, TyView, TypeCtx, World,
};

/// Select a written impl at ground arguments. The shared proof cache owns
/// replay and publication when present. Otherwise try the first branch
/// before allocating an inference context.
pub fn select_impl<W: World>(
    world: &W,
    trait_: ItemKey,
    args: &[PTy],
    ground: &mut PortableTys<'_>,
    alloc: Alloc<'_>,
) -> Result<Option<(ItemKey, List)>, ResolveError> {
    if let [arg] = args {
        if world.obligation_cache().is_none() {
            let node = ground.view().node(*arg)?;
            // Only a single written winner can short-circuit selection.
            // Leave holes, malformed input and error precedence to the
            // original query. A semantic absence proof cannot select a body.
            if let Ok(Some(row)) = ImplTree::ground_row(world, trait_, node, alloc) {
                match row.verdict(0) {
                    BitMatVerdict::ProvenUnconditional(i) => {
                        if let Some(imp) = row.impl_key(i) {
                            return Ok(Some((imp, List::EMPTY)));
                        }
                    }
                    BitMatVerdict::ProvenUnsat | BitMatVerdict::NeedFullSolver => {}
                }
            }
        }
    }
    crate::instance::select_impl(world, trait_, args, ground, alloc)
}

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
    let mut lanes = [0; 4];
    for (i, lane) in lanes.iter_mut().enumerate() {
        let Some(&byte) = i.checked_mul(stride).and_then(|at| bytes.get(at)) else { return 0 };
        *lane = byte;
    }
    if lanes.contains(&0) { 0 } else { u32::from_le_bytes(lanes) }
}

const DEEP: usize = prefilter::WIDTH - 4;

type Entry = u32;
const POSTING: Entry = 1 << 31;

/// Four flat u32 buffers share one allocator. The tagged entry is either
/// the ordinal itself or the word offset of [count, ordinal, ...].
pub(crate) struct ImplTree<'a> {
    keys: CompactVec<u32>,
    entries: CompactVec<Entry>,
    postings: CompactVec<u32>,
    wildcards: CompactVec<u32>,
    // The second branch has no headers or trait identities. A folded
    // presence bit can exclude an exact run, never prove an impl.
    present_mask: [u64; 2],
    lane: usize,
    alloc: Alloc<'a>,
}

const _: () = assert!(core::mem::size_of::<Entry>() == 4);
const _: () = assert!(
    core::mem::size_of::<ImplTree<'static>>()
        == 4 * core::mem::size_of::<CompactVec<u32>>() + 2 * core::mem::size_of::<usize>() + 16
);
#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<ImplTree<'static>>() == 96);

impl Drop for ImplTree<'_> {
    fn drop(&mut self) {
        with alloc = self.alloc {
            self.keys.clear_and_free();
            self.entries.clear_and_free();
            self.postings.clear_and_free();
            self.wildcards.clear_and_free();
        }
    }
}

/// Merge disjoint posting lists in original row order. An inline hit
/// borrows one word directly from entries.
struct Candidates<'a> {
    exact: &'a [u32],
    blanket: &'a [u32],
}

impl Iterator for Candidates<'_> {
    type Item = u32;

    fn next(&mut self) -> Option<u32> {
        let rows = match (self.exact.first(), self.blanket.first()) {
            (Some(a), Some(b)) if a < b => &mut self.exact,
            (Some(_), None) => &mut self.exact,
            (None | Some(_), Some(_)) => &mut self.blanket,
            (None, None) => return None,
        };
        let (&row, rest) = rows.split_first()?;
        *rows = rest;
        Some(row)
    }
}

impl<'a> ImplTree<'a> {
    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    /// First branch. The returned row borrows the world's exact bucket.
    /// A second-branch fingerprint tree cannot see the other bucket.
    fn ground_row<'w, W: World>(
        world: &'w W, key: ItemKey, node: PNode, alloc: Alloc<'a>,
    ) -> Result<Option<TraitBitRow<'w>>, ResolveError> {
        let Some(shape) = crate::trait_bitmat::head(node) else { return Ok(None) };
        let mut reads = Reads::new_in(world, alloc);
        let exact = reads.impls_of(key, shape)?;
        let blankets = reads.impls_of(key, Shape::Param)?;
        if reads.holed() || !blankets.is_empty() || exact.len() > 1 {
            return Ok(None);
        }
        // Keep the same reads as written selection. Extra questions can
        // enqueue missing records in the world even if we retry the query.
        TraitBitMatrix::single(&mut reads, key, shape, exact)
    }

    fn presence_bit(key: u32) -> (usize, u64) {
        let slot = key.wrapping_mul(0x9e37_79b9) >> 25;
        (idx(slot >> 6), 1u64 << (slot & 63))
    }

    fn from_sorted(rows: &[(u32, u32)], lane: usize, alloc: Alloc<'a>) -> Result<Self, CheckError> {
        let (blankets, rigid) = rows.split_at(rows.partition_point(|row| row.0 == 0));
        // Count first so no allocation grows or retains spare capacity.
        let runs = || {
            let mut rest = rigid;
            core::iter::from_fn(move || {
                let &(key, first) = rest.first()?;
                let len = rest.iter().take_while(|row| row.0 == key).count();
                let (run, tail) = rest.split_at(len);
                rest = tail;
                Some((key, first, run))
            })
        };
        let inline = |run: &[(u32, u32)]| matches!(run, [(_, first)] if *first < POSTING);
        let mut keys = 0;
        let mut words = 0usize;
        for (_, _, run) in runs() {
            keys += 1;
            if !inline(run) {
                words = words.saturating_add(1 + run.len());
            }
        }
        // Install the owner before any reservation can unwind. CompactVec
        // relies on the tree's Drop to free previously allocated buffers.
        let empty = || Self {
            keys: CompactVec::new(),
            entries: CompactVec::new(),
            postings: CompactVec::new(),
            wildcards: CompactVec::new(),
            present_mask: [0; 2],
            lane,
            alloc,
        };
        let mut tree = empty();
        // An empty index delegates to the full scan. Never truncate a tagged offset.
        if words > idx(POSTING) {
            return Ok(tree);
        }
        with alloc = alloc {
            tree.keys.try_reserve_exact(keys).map_err(table_alloc)?;
            tree.entries.try_reserve_exact(keys).map_err(table_alloc)?;
            tree.postings.try_reserve_exact(words).map_err(table_alloc)?;
            tree.wildcards.try_reserve_exact(blankets.len()).map_err(table_alloc)?;
            for &(_, row) in blankets {
                tree.wildcards.try_push(row).map_err(|r| table_alloc(r.why))?;
            }
            for (key, first, run) in runs() {
                let (word, flag) = Self::presence_bit(key);
                let [lo, hi] = &mut tree.present_mask;
                let mask = if word == 0 { lo } else { hi };
                *mask |= flag;
                tree.keys.try_push(key).map_err(|r| table_alloc(r.why))?;
                if inline(run) {
                    tree.entries.try_push(first).map_err(|r| table_alloc(r.why))?;
                } else {
                    let (Ok(at), Ok(count)) = (u32::try_from(tree.postings.len()), u32::try_from(run.len())) else {
                        return Ok(empty());
                    };
                    tree.entries.try_push(POSTING | at).map_err(|r| table_alloc(r.why))?;
                    tree.postings.try_push(count).map_err(|r| table_alloc(r.why))?;
                    for &(_, row) in run {
                        tree.postings.try_push(row).map_err(|r| table_alloc(r.why))?;
                    }
                }
            }
            Ok(tree)
        }
    }

    pub(crate) fn compile(cols: Columns<'_>, alloc: Alloc<'a>) -> Result<Self, CheckError> {
        // The index is optional. Above one million rows use the streaming
        // filter instead of reserving proportional scratch and posting buffers.
        const MAX_INDEX_ROWS: u32 = 1 << 20;
        if !cols.valid_layout() || cols.len > MAX_INDEX_ROWS {
            return Self::from_sorted(&[], DEEP, alloc);
        }
        let stride = idx(cols.stride);
        let len = idx(cols.len);
        // Rank lanes by the largest rigid posting list plus its wildcards.
        // Counting distinct bytes alone favors mostly-wildcard columns.
        // Any deep byte bounds the full deep posting list, even when its low
        // byte is constant. Prefer the full key on ties.
        let mut lane = DEEP;
        let mut best = cols.len;
        for p in (0..prefilter::WIDTH).rev() {
            let start = p * stride;
            let Some(values) = cols.bytes.get(start..start + len) else {
                return Self::from_sorted(&[], DEEP, alloc);
            };
            let mut counts = [0u32; 256];
            let mut largest = 0;
            for &v in values {
                let Some(count) = counts.get_mut(usize::from(v)) else {
                    return Self::from_sorted(&[], DEEP, alloc);
                };
                *count += 1;
                if v != 0 {
                    largest = largest.max(*count);
                }
            }
            let [wildcards, ..] = counts;
            let worst = largest + wildcards;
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
        // No selective lane: keep the vectorized scan, with no index allocation.
        if best == cols.len {
            return Self::from_sorted(&[], lane, alloc);
        }
        let mut rows = crate::scratch_vec(alloc);
        with alloc = alloc { rows.try_reserve_exact(len) }.map_err(table_alloc)?;
        for i in 0..cols.len {
            let at = lane * stride + idx(i);
            let Some(bytes @ [first, ..]) = cols.bytes.get(at..) else {
                return Self::from_sorted(&[], DEEP, alloc);
            };
            let key = if lane == DEEP { deep_key(bytes, stride) } else { u32::from(*first) };
            with alloc = alloc { rows.try_push((key, i)) }.map_err(|r| table_alloc(r.why))?;
        }
        // Ordinal is the tie-breaker, including within the wildcard run.
        rows.sort_unstable();
        Self::from_sorted(&rows, lane, alloc)
    }

    fn exact(&self, key: u32) -> &[u32] {
        let (word, flag) = Self::presence_bit(key);
        let [lo, hi] = self.present_mask;
        let mask = if word == 0 { lo } else { hi };
        if mask & flag == 0 {
            return &[];
        }
        let Ok(index) = self.keys.as_slice().binary_search(&key) else { return &[] };
        let Some(entry) = self.entries.as_slice().get(index) else { return &[] };
        if *entry < POSTING {
            return core::slice::from_ref(entry);
        }
        let at = idx(*entry & !POSTING);
        let Some((count, rows)) = self.postings.as_slice().get(at..).and_then(|words| words.split_first()) else {
            return &[];
        };
        rows.get(..idx(*count)).unwrap_or(&[])
    }

    /// A goal wildcard admits every row. Otherwise merge two disjoint
    /// posting lists, retaining duplicates and ties in original order.
    fn candidates(&self, goal: &Fingerprint) -> Option<Candidates<'_>> {
        let key = if self.lane == DEEP { deep_key(goal.get(DEEP..)?, 1) } else { u32::from(*goal.get(self.lane)?) };
        if key == 0 || self.keys.is_empty() {
            return None;
        }
        Some(Candidates { exact: self.exact(key), blanket: self.wildcards.as_slice() })
    }

    pub(crate) fn filter(&self, goal: &Fingerprint, cols: Columns<'_>, out: &mut Vec<u32, Alloc<'_>>) -> Result<(), CheckError> {
        let Some(rows) = cols.valid_layout().then(|| self.candidates(goal)).flatten() else {
            // The external SIMD filter appends each ordinal at most once.
            out.try_reserve(idx(cols.len)).map_err(table_alloc)?;
            prefilter::filter(goal, cols, out);
            return Ok(());
        };
        // Check every remaining lane too. Hash collisions can only add work.
        for row in rows {
            if row >= cols.len {
                break;
            }
            if goal.iter().enumerate().all(|(p, &g)| {
                let at = p * idx(cols.stride) + idx(row);
                g == 0 || cols.bytes.get(at).map_or(true, |&b| b == 0 || b == g)
            }) {
                out.try_push(row).map_err(|r| table_alloc(r.why))?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod packed_tests {
    use super::{Columns, DEEP, ImplTree, POSTING, Vec, prefilter};
    use blaze_own::testing::heap;

    #[test]
    fn packed_candidates_match_source_order() -> Result<(), crate::CheckError> {
        let alloc = heap().alloc();
        for &heads in &[&[][..], &[0, 0], &[7], &[7, 7], &[0, 7, 9, 0, 7, 2, 0, 7, 0]] {
            let mut fps = Vec::new_in(alloc);
            for &head in heads {
                let mut fp = [0; prefilter::WIDTH];
                fp[DEEP..].fill(head);
                fps.push(fp);
            }
            let mut bytes = Vec::new_in(alloc);
            let stride = prefilter::columns_of(&fps, &mut bytes);
            let cols = Columns { bytes: &bytes, stride, len: crate::table_index(heads.len())? };
            let tree = ImplTree::compile(cols, alloc)?;
            for key in [0, 2, 7, 9, 11] {
                let mut goal = [0; prefilter::WIDTH];
                goal[DEEP..].fill(key);
                let mut actual = Vec::new_in(alloc);
                tree.filter(&goal, cols, &mut actual)?;
                let expected = (0u32..).zip(heads).filter_map(|(i, &h)| {
                    (key == 0 || h == 0 || h == key).then_some(i)
                });
                assert!(actual.iter().copied().eq(expected));
            }
        }
        Ok(())
    }

    #[test]
    fn inline_boundary_and_repeated_keys() -> Result<(), crate::CheckError> {
        let tree = ImplTree::from_sorted(
            &[(0, 1), (2, POSTING - 1), (3, POSTING), (4, 0), (4, u32::MAX)],
            0,
            heap().alloc(),
        )?;
        assert_eq!(tree.keys.as_slice(), &[2, 3, 4]);
        assert_eq!(tree.entries.as_slice(), &[POSTING - 1, POSTING, POSTING | 2]);
        assert_eq!(tree.postings.as_slice(), &[1, POSTING, 2, 0, u32::MAX]);
        assert_eq!(tree.exact(2), &[POSTING - 1]);
        assert_eq!(tree.exact(3), &[POSTING]);
        let mut goal = [0; prefilter::WIDTH];
        goal[0] = 4;
        assert!(tree.candidates(&goal).is_some_and(|rows| rows.eq([0, 1, u32::MAX])));
        Ok(())
    }
}
