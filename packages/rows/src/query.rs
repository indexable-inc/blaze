//! Queries retain closure types until the scan, including across adjacent filters.
use crate::plan::{ENTRY, Field, History, Key, Predicate, ROW, SIZE, START};
use core::cell::Cell;
use core::cmp::Ordering;
use std::collections::BinaryHeap;
pub use std::io::Error;

pub trait Source: Sized {
    type Row;
    type Entry;
    type Size: Copy;
    const FIELDS: &'static [Field] = &[];
    const STAT: bool = false;
    fn ordered(&self) -> Option<usize> {
        None
    }
    fn size(row: &Self::Row) -> Self::Size;
    fn explain(&self) -> String;
    fn scan(
        self,
        tests: &impl Checks<Self>,
        cutoff: &Cell<Option<Self::Size>>,
        emit: impl FnMut(Self::Row) -> bool,
    ) -> Result<(), Error>;
}

pub trait Checks<S: Source> {
    const HISTORY: History;
    fn entry(&self, e: &S::Entry, path: &String) -> bool;
    fn sized(&self, e: &S::Entry, path: &String, size: S::Size) -> bool;
    fn row(&self, r: &S::Row) -> bool;
    fn explain(&self, out: &mut String, stage: u8);
    fn needs_path(&self) -> bool {
        Self::HISTORY.path
    }
    fn can_prune(&self) -> bool {
        Self::HISTORY.prune
    }
    fn limit(&self) -> Option<usize> {
        None
    }
    fn bounded(self, _: usize) -> Self
    where
        Self: Sized,
    {
        self
    }
}

pub struct All(Option<usize>);
impl<S: Source> Checks<S> for All {
    const HISTORY: History = START;
    fn entry(&self, _: &S::Entry, _: &String) -> bool {
        true
    }
    fn sized(&self, _: &S::Entry, _: &String, _: S::Size) -> bool {
        true
    }
    fn row(&self, _: &S::Row) -> bool {
        true
    }
    fn explain(&self, _: &mut String, _: u8) {}
    fn limit(&self) -> Option<usize> {
        self.0
    }
    fn bounded(self, n: usize) -> Self {
        Self(Some(n))
    }
}

pub struct Then<P, F>(P, F);
impl<S: Source, P: Checks<S>, F: Fn(&S::Row) -> bool> Checks<S> for Then<P, F> {
    const HISTORY: History = Predicate::<S, P, F, ROW>::HISTORY;
    fn entry(&self, e: &S::Entry, path: &String) -> bool {
        self.0.entry(e, path) && Predicate::<S, P, F, ENTRY>::run(&self.1, (e, path))
    }
    fn sized(&self, e: &S::Entry, path: &String, size: S::Size) -> bool {
        self.0.sized(e, path, size) && Predicate::<S, P, F, SIZE>::run(&self.1, (e, path, size))
    }
    fn row(&self, r: &S::Row) -> bool {
        self.0.row(r) && Predicate::<S, P, F, ROW>::row(&self.1, r)
    }
    fn explain(&self, out: &mut String, stage: u8) {
        self.0.explain(out, stage);
        Predicate::<S, P, F, ROW>::explain(out, stage);
    }
}

pub struct Query<S, P = All> {
    pub(crate) source: S,
    tests: P,
}
impl<S: Source> Query<S> {
    pub fn new(source: S) -> Self {
        Self { source, tests: All(None) }
    }
}

impl<S: Source, P: Checks<S>> Query<S, P> {
    pub fn r#where<F: Fn(&S::Row) -> bool>(self, f: F) -> Query<S, Then<P, F>> {
        Query { source: self.source, tests: Then(self.tests, f) }
    }
    pub fn sort<K: Ord, F: Fn(&S::Row) -> K>(self, key: F) -> Query<Sorted<S, P, F>> {
        let ordered = Key::<F>::COLUMN.is_some() && Key::<F>::COLUMN == self.source.ordered();
        Query::new(Sorted { input: self, key, ordered })
    }
    pub fn take(self, n: usize) -> Query<Limited<S, P>> {
        Query::new(Limited(Query { source: self.source, tests: self.tests.bounded(n) }, n))
    }
    pub fn explain(&self) -> String {
        let mut out = self.source.explain();
        self.tests.explain(&mut out, ENTRY);
        if S::STAT {
            out.push_str("\nstat")
        }
        self.tests.explain(&mut out, SIZE);
        self.tests.explain(&mut out, ROW);
        out
    }
    /// Stream matching rows until the consumer returns false.
    pub fn drive(self, emit: impl FnMut(S::Row) -> bool) -> Result<(), Error> {
        self.source.scan(&self.tests, &Cell::new(None), emit)
    }
    pub(crate) fn try_drive(
        self,
        mut emit: impl FnMut(S::Row) -> Result<bool, Error>,
    ) -> Result<(), Error> {
        let mut result = Ok(());
        self.drive(|row| match emit(row) {
            Ok(more) => more,
            Err(error) => {
                result = Err(error);
                false
            }
        })?;
        result
    }
    pub fn run(self) -> Result<Vec<S::Row>, Error> {
        let mut rows = Vec::new();
        self.drive(|row| {
            rows.push(row);
            true
        })?;
        Ok(rows)
    }
    pub fn count(self) -> Result<usize, Error> {
        let mut n = 0;
        self.drive(|_| {
            n += 1;
            true
        })?;
        Ok(n)
    }
}

pub struct Limited<S, P>(Query<S, P>, usize);
impl<S: Source, P: Checks<S>> Source for Limited<S, P> {
    type Row = S::Row;
    type Entry = ();
    type Size = ();
    fn size(_: &Self::Row) {}
    fn ordered(&self) -> Option<usize> {
        self.0.source.ordered()
    }
    fn explain(&self) -> String {
        self.0.explain() + "\ntake " + &self.1.to_string()
    }
    fn scan(
        self,
        tests: &impl Checks<Self>,
        _: &Cell<Option<()>>,
        mut emit: impl FnMut(Self::Row) -> bool,
    ) -> Result<(), Error> {
        let mut left = self.1;
        if left == 0 {
            return Ok(());
        }
        self.0.drive(|row| {
            left -= 1;
            (!tests.row(&row) || emit(row)) && left != 0
        })
    }
}

pub struct Sorted<S, P, F> {
    input: Query<S, P>,
    key: F,
    ordered: bool,
}
impl<S: Source, P: Checks<S>, K: Ord, F: Fn(&S::Row) -> K> Source for Sorted<S, P, F> {
    type Row = S::Row;
    type Entry = ();
    type Size = ();
    fn size(_: &Self::Row) {}
    fn ordered(&self) -> Option<usize> {
        Key::<F>::COLUMN
    }
    fn explain(&self) -> String {
        let mut out = self.input.explain();
        if !self.ordered {
            out.push_str("\nsort ");
            out.push_str(&crate::explain::expression(&Key::<F>::CODE, Key::<F>::CODE.root));
        }
        out
    }
    fn scan(
        self,
        tests: &impl Checks<Self>,
        _: &Cell<Option<()>>,
        mut emit: impl FnMut(Self::Row) -> bool,
    ) -> Result<(), Error> {
        let mut send = |row| !tests.row(&row) || emit(row);
        if self.ordered {
            return self.input.drive(send);
        }
        let limit = tests.limit();
        let descending =
            Key::<F>::DESC.is_some_and(|i| matches!(S::FIELDS.get(i), Some(Field::Size)));
        let cutoff = Cell::new(None);
        let mut heap: BinaryHeap<Ranked<K, S::Row>> = BinaryHeap::new();
        let mut index = 0usize;
        self.input.source.scan(&self.input.tests, &cutoff, |row| {
            let item = Ranked { rank: ((self.key)(&row), index), row };
            index += 1;
            if Some(heap.len()) == limit {
                if let Some(mut last) = heap.peek_mut() {
                    if item < *last {
                        *last = item;
                    }
                }
            } else {
                heap.push(item)
            }
            if descending && Some(heap.len()) == limit {
                cutoff.set(heap.peek().map(|last| S::size(&last.row)));
            }
            true
        })?;
        for item in heap.into_sorted_vec() {
            if !send(item.row) {
                break;
            }
        }
        Ok(())
    }
}
// The input index breaks every tie. Rows themselves need no ordering.
struct Ranked<K, R> {
    rank: (K, usize),
    row: R,
}

impl<K: Ord, R> Ord for Ranked<K, R> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.rank.cmp(&other.rank)
    }
}

impl<K: Ord, R> PartialOrd for Ranked<K, R> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<K: Ord, R> PartialEq for Ranked<K, R> {
    fn eq(&self, other: &Self) -> bool {
        self.rank == other.rank
    }
}

impl<K: Ord, R> Eq for Ranked<K, R> {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::files::{Disk, Entry, Files, Size};
    use std::path::Path;

    struct Listing;

    impl Disk for Listing {
        type Handle = u64;
        fn list(&self, _: &Path) -> Result<Vec<Entry<u64>>, Error> {
            Ok([3, 4, 5]
                .into_iter()
                .map(|handle| Entry { name: handle.to_string(), handle, is_dir: false })
                .collect())
        }
        fn stat(&self, entry: &Entry<u64>) -> Result<u64, Error> {
            Ok(entry.handle)
        }
    }

    #[test]
    fn file_scan_does_not_emit_losing_rows_or_late_ties() {
        let mut emitted = Vec::new();
        Files::new(Listing, "src", false)
            .scan(&All(None), &Cell::new(Some(Size(4))), |row| {
                emitted.push(row.name);
                true
            })
            .unwrap();
        assert_eq!(emitted, ["5"]);
    }
}

/// File operations must use the disk that supplied the rows, even after sorting.
pub trait FileSource: Source<Row = crate::files::File> {
    type Disk: crate::files::Disk + Clone;
    fn disk(&self) -> Self::Disk;
}

impl<D: crate::files::Disk + Clone> FileSource for crate::files::Files<D> {
    type Disk = D;
    fn disk(&self) -> D {
        self.disk.clone()
    }
}

impl<S: FileSource, P: Checks<S>> FileSource for Limited<S, P> {
    type Disk = S::Disk;
    fn disk(&self) -> S::Disk {
        self.0.source.disk()
    }
}

impl<S: FileSource, P: Checks<S>, K: Ord, F: Fn(&S::Row) -> K> FileSource for Sorted<S, P, F> {
    type Disk = S::Disk;
    fn disk(&self) -> S::Disk {
        self.input.source.disk()
    }
}
