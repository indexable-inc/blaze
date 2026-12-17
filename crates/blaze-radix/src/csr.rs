//! Grouping by a dense key: a stable counting sort of `(row, item)` pairs into compressed sparse
//! rows, row `r`'s items being `items[starts[r]..starts[r + 1]]` in the order their pairs came.
//!
//! The pairs are walked twice and never stored: once to count each row (prefix-summed into
//! `starts`), once to place each item at its row's cursor. Nothing is initialised before it is
//! placed, and a rebuild in a [`Csr`] and a cursor buffer that have the room allocates nothing.
//! If the second walk changes the row counts, discard the partial result.
//!
//! Cost: two reads of each pair, one write of each item and two of each row's counter; it is
//! the radix sort's single pass with the digit as wide as the rows.

#![expect(
    unsafe_code,
    reason = "CSR publishes only fully initialized rows and drops only completed prefixes on error"
)]

use core::{alloc::Allocator, fmt};

use super::Count;

#[cfg(test)]
mod tests;

/// Failure while validating or building compressed sparse rows.
#[derive(Debug)]
pub enum CsrError {
    InvalidParts,
    RowCountOverflow,
    InvalidRow { row: u32, rows: usize },
    ItemCountOverflow,
    ChangedRows,
    Reserve(std::collections::TryReserveError),
}

/// Lists of items by row, in compressed sparse row form, both columns in `A` (a query's frame,
/// say). `A` has no default: each use names where the columns live.
pub struct Csr<T, A: Allocator> {
    /// One more than the rows, or empty for no rows: row `r` is `starts[r]..starts[r + 1]`.
    starts: Vec<u32, A>,
    items: Vec<T, A>,
}

/// No rows, in `A`'s default value: for an allocator that is a handle with one value.
impl<T, A: Allocator + Clone + Default> Default for Csr<T, A> {
    fn default() -> Csr<T, A> {
        Csr::new_in(A::default())
    }
}

/// Equal when the rows are, wherever either is allocated.
impl<T: PartialEq, A: Allocator, B: Allocator> PartialEq<Csr<T, B>> for Csr<T, A> {
    fn eq(&self, other: &Csr<T, B>) -> bool {
        // A fresh CSR has no boundaries, while building zero rows emits [0].
        (self.rows() == 0 && other.rows() == 0)
            || (self.starts == other.starts && self.items == other.items)
    }
}

impl<T: Eq, A: Allocator> Eq for Csr<T, A> {}

impl<T: fmt::Debug, A: Allocator> fmt::Debug for Csr<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries((0..self.rows()).map(|row| self.row(row))).finish()
    }
}

impl<T, A: Allocator + Clone> Csr<T, A> {
    /// No rows, its columns to be in `alloc`, allocating nothing yet.
    pub fn new_in(alloc: A) -> Csr<T, A> {
        Csr { starts: Vec::new_in(alloc.clone()), items: Vec::new_in(alloc) }
    }
}

impl<T, A: Allocator + Clone> Csr<T, A> {
    /// The lists of `rows` rows from `(row, item)` pairs, each row's items in the order of their
    /// pairs, both columns in `alloc` and the walk's cursors in `scratch` (a query's frame,
    /// say). Allocates the two columns exactly.
    pub fn build_in<I, S>(rows: usize, pairs: I, alloc: A, scratch: S) -> Result<Self, CsrError>
    where
        I: IntoIterator<Item = (u32, T)>,
        I::IntoIter: Clone,
        S: Allocator,
    {
        let mut csr = Csr::new_in(alloc);
        group_into(rows, pairs, &mut csr.starts, &mut csr.items, &mut Vec::new_in(scratch))?;
        Ok(csr)
    }
}

impl<T, A: Allocator> Csr<T, A> {
    /// [`Csr::build_in`] in place, its columns and `cursors` (left unspecified, in any allocator)
    /// reused: no allocation once they have the room. Panics on [`group_into`] errors.
    pub fn rebuild<I, B>(&mut self, rows: usize, pairs: I, cursors: &mut Vec<u32, B>)
    where
        I: IntoIterator<Item = (u32, T)>,
        I::IntoIter: Clone,
        B: Allocator,
    {
        if let Err(error) = group_into(rows, pairs, &mut self.starts, &mut self.items, cursors) {
            panic!("CSR rebuild failed: {error:?}");
        }
    }

    /// From columns of the form [`Csr::into_parts`] gives. Rejects invalid prefix sums.
    pub fn from_parts(starts: Vec<u32, A>, items: Vec<T, A>) -> Result<Self, CsrError> {
        let csr = Csr { starts, items };
        let end = csr.starts.last().copied().unwrap_or(0);
        if csr.starts.first().is_some_and(|&it| it != 0)
            || csr.starts.iter().zip(csr.starts.iter().skip(1)).any(|(a, b)| a > b)
            || usize::try_from(end) != Ok(csr.items.len())
        {
            return Err(CsrError::InvalidParts);
        }
        Ok(csr)
    }

    pub fn rows(&self) -> usize {
        self.starts.len().saturating_sub(1)
    }

    /// The items of every row.
    pub fn len(&self) -> usize {
        self.items.len()
    }

    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// One more than the rows (none for no rows): where each row begins, then the end.
    pub fn starts(&self) -> &[u32] {
        &self.starts
    }

    /// Every row's items, row after row.
    pub fn items(&self) -> &[T] {
        &self.items
    }

    /// Every row's items, to change in place (their rows stay as they are).
    pub fn items_mut(&mut self) -> &mut [T] {
        &mut self.items
    }

    /// Row `row`'s items, panics past the rows.
    #[inline]
    pub fn row(&self, row: usize) -> &[T] {
        let Some(items) = self.get(row) else { panic!("invalid CSR row {row}") };
        items
    }

    /// Row `row`'s items, `None` past the rows.
    #[inline]
    pub fn get(&self, row: usize) -> Option<&[T]> {
        self.items.get(self.range(row)?)
    }

    /// Where row `row`'s items are in [`Csr::items`], or `None` past the rows.
    #[inline]
    pub fn range(&self, row: usize) -> Option<core::ops::Range<usize>> {
        let [start, end, ..] = self.starts.get(row..)? else { return None };
        // Monotone boundaries end at items.len(), so both fit usize.
        Some(start.get()..end.get())
    }

    /// The starts and the items, as [`Csr::from_parts`] takes them back.
    pub fn into_parts(self) -> (Vec<u32, A>, Vec<T, A>) {
        (self.starts, self.items)
    }

    /// Each row's runs of equal items left as one, in place; with each row sorted first, its
    /// items become a set.
    pub fn dedup_rows(&mut self)
    where
        T: PartialEq,
    {
        let mut compact = Compact { csr: self, read: 0, write: 0, next: 0 };
        let Some((mut start_offset, rest)) = compact.csr.starts.split_first_mut() else {
            return;
        };
        for boundary in rest {
            compact.next += 1;
            let end = *boundary;
            *start_offset = compact.write;
            start_offset = boundary;
            let start = compact.read;
            let items = &mut compact.csr.items;
            while compact.read < end {
                // write <= read < end <= items.len(). After the first item
                // of this row there is always a retained predecessor.
                let read = compact.read.get();
                let write = compact.write.get();
                if compact.read == start || items.get(read) != items.get(write - 1) {
                    items.swap(write, read);
                    compact.write += 1;
                }
                compact.read += 1;
            }
        }
    }
}

/// `write..read` holds discarded duplicates. If equality panics, the current item
/// still belongs to the unread suffix, along with every following row.
struct Compact<'a, T, A: Allocator> {
    csr: &'a mut Csr<T, A>,
    read: u32,
    write: u32,
    next: usize,
}

impl<T, A: Allocator> Drop for Compact<'_, T, A> {
    fn drop(&mut self) {
        let removed = self.read - self.write;
        if removed == 0 {
            return;
        }
        for boundary in self.csr.starts.iter_mut().skip(self.next) {
            *boundary -= removed;
        }
        let items = &mut self.csr.items;
        let removed = removed.get();
        for at in self.read.get()..items.len() {
            items.swap(at - removed, at);
        }
        items.truncate(items.len() - removed);
    }
}

impl<A: Allocator + Clone> Csr<u32, A> {
    /// The graph of `edges` (`(source, target)`) over `nodes` nodes, in `alloc`, with the
    /// sources by target and the walks' cursors in `scratch`: row `s` holds the targets of `s`
    /// ascending, repeats kept, which is the order a sort of the edges by `(source, target)`
    /// gives. Two counting passes, by target and then stably by source, with no comparison.
    pub fn graph_in<I, S>(nodes: usize, edges: I, alloc: A, scratch: S) -> Result<Self, CsrError>
    where
        I: IntoIterator<Item = (u32, u32)>,
        I::IntoIter: Clone,
        S: Allocator + Clone,
    {
        let mut graph = Csr::new_in(alloc);
        let mut cursors = Vec::new_in(scratch.clone());
        graph.rebuild_graph(nodes, edges, &mut Csr::new_in(scratch), &mut cursors)?;
        Ok(graph)
    }
}

impl<A: Allocator> Csr<u32, A> {
    /// [`Csr::graph_in`] in place, with `by_target` and `cursors` as the reused scratch (left
    /// unspecified), each in any allocator.
    pub fn rebuild_graph<I, S: Allocator, B: Allocator>(
        &mut self,
        nodes: usize,
        edges: I,
        by_target: &mut Csr<u32, S>,
        cursors: &mut Vec<u32, B>,
    ) -> Result<(), CsrError>
    where
        I: IntoIterator<Item = (u32, u32)>,
        I::IntoIter: Clone,
    {
        group_into(
            nodes,
            edges.into_iter().map(|(source, target)| (target, source)),
            &mut by_target.starts,
            &mut by_target.items,
            cursors,
        )?;
        let by_target = &*by_target;
        let sources = targets(nodes).flat_map(move |target| {
            by_target.row(target.get()).iter().map(move |&source| (source, target))
        });
        group_into(nodes, sources, &mut self.starts, &mut self.items, cursors)
    }
}

// The number of nodes can exceed the largest representable target.
fn targets(nodes: usize) -> impl Iterator<Item = u32> + Clone {
    (0..=u32::MAX).take(nodes)
}

/// The counting sort under [`Csr::rebuild`], into bare columns: `starts` gets `rows + 1`
/// entries, `items` the items in row order, `cursors` is scratch; each in any allocator (a
/// query's frame, say). Invalid rows, count overflow or allocation failure leave the
/// previous columns intact. An inconsistent second walk clears both columns.
pub fn group_into<T, I, S, V, B>(
    rows: usize,
    pairs: I,
    starts: &mut Vec<u32, S>,
    items: &mut Vec<T, V>,
    cursors: &mut Vec<u32, B>,
) -> Result<(), CsrError>
where
    S: Allocator,
    V: Allocator,
    B: Allocator,
    I: IntoIterator<Item = (u32, T)>,
    I::IntoIter: Clone,
{
    let boundaries = rows.checked_add(1).ok_or(CsrError::RowCountOverflow)?;
    let pairs = pairs.into_iter();
    cursors.clear();
    starts.try_reserve_exact(boundaries.saturating_sub(starts.len())).map_err(CsrError::Reserve)?;
    cursors.try_reserve_exact(rows).map_err(CsrError::Reserve)?;
    cursors.resize(rows, 0);
    let mut total = 0u32;
    for (row, _) in pairs.clone() {
        let Ok(at) = usize::try_from(row) else {
            return Err(CsrError::InvalidRow { row, rows });
        };
        let count = cursors.get_mut(at).ok_or(CsrError::InvalidRow { row, rows })?;
        total = total.checked_add(1).ok_or(CsrError::ItemCountOverflow)?;
        *count += 1;
    }
    let Ok(total) = usize::try_from(total) else {
        return Err(CsrError::ItemCountOverflow);
    };
    items.try_reserve_exact(total.saturating_sub(items.len())).map_err(CsrError::Reserve)?;
    starts.clear();
    items.clear();
    let mut offset = 0u32;
    for count in cursors.iter_mut() {
        starts.push(offset);
        let size = core::mem::replace(count, offset);
        offset += size;
    }
    starts.push(offset);
    let pending = Pending { starts, items, cursors };
    let room = pending.items.spare_capacity_mut();
    let mut placed = 0usize;
    for (row, item) in pairs {
        let Ok(row) = usize::try_from(row) else {
            return Err(CsrError::ChangedRows);
        };
        let cursor = pending.cursors.get_mut(row).ok_or(CsrError::ChangedRows)?;
        let at = *cursor;
        // The cursor lookup proves row < rows and starts has rows + 1 entries.
        let end = pending.starts.get(row + 1).ok_or(CsrError::ChangedRows)?;
        if at >= *end {
            return Err(CsrError::ChangedRows);
        }
        let slot = room.get_mut(at.get()).ok_or(CsrError::ChangedRows)?;
        let _initialized = slot.write(item);
        *cursor = at + 1;
        placed += 1;
    }
    if placed != total {
        return Err(CsrError::ChangedRows);
    }
    // SAFETY: every write was at a row's cursor, below that row's end, and each cursor only
    // moved up from its row's start, so the writes were at distinct places of `0..total`;
    // `placed == total` of them means every place holds an initialised item.
    unsafe { pending.items.set_len(total) };
    // Ownership passed to the vector. Only a failed walk drops row prefixes.
    let _published = core::mem::ManuallyDrop::new(pending);
    Ok(())
}

/// Until the length is published, each row owns just its initialised prefix.
struct Pending<'a, T, S: Allocator, V: Allocator> {
    starts: &'a mut Vec<u32, S>,
    items: &'a mut Vec<T, V>,
    cursors: &'a mut [u32],
}

impl<T, S: Allocator, V: Allocator> Drop for Pending<'_, T, S, V> {
    fn drop(&mut self) {
        if core::mem::needs_drop::<T>() {
            let room = self.items.spare_capacity_mut();
            // Compact the initialized prefixes before invoking any destructor.
            // Vec::clear then drops the rest even if one destructor unwinds.
            let mut filled = 0;
            for (&start, &end) in self.starts.iter().zip(self.cursors.iter()) {
                for at in start.get()..end.get() {
                    room.swap(filled, at);
                    filled += 1;
                }
            }
            self.starts.clear();
            // SAFETY: cursors advance only after successful writes. The disjoint
            // prefixes are visited in increasing order, so filled <= at and each
            // swap moves one initialized value into the next slot without
            // disturbing any unread value. The vector previously had length zero.
            unsafe { self.items.set_len(filled) };
            self.items.clear();
        } else {
            self.starts.clear();
        }
    }
}
