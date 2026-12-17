//! [`Runs`]: a table written in bulk and searched by halving, held as sorted columns in the
//! allocator the engine was handed (rule 75; docs/plan/design/runtime.md, "the engine's tables
//! are columns in the phase's memory").
//!
//! What a phase writes is appended to ONE column, the tail. The first question after writes seals
//! the tail: one sort, and its entries, each key once (the newest write of it), become a run, one
//! column. Runs are merged two at a time while the older is at most twice the newer, so a table of
//! `n` entries holds at most `log2(n) + 1` runs and an entry is moved `O(log n)` times over its
//! life. A key's newest write wins: in the tail by its place, between runs by age (a newer run
//! shadows an older one, and a merge keeps the newer of two equal keys).
//!
//! No map of vectors, no node a key: the table is a handful of columns whatever it holds.
//!
//! # Cost (rule 67, the floors)
//!
//! - A write: one push on the tail, amortized constant; the tail keeps its capacity after a seal,
//!   so a request's later phases write without allocating.
//! - A seal: a sort of the tail, `O(t log t)`, and ONE allocation, its run; a merge one more.
//!   So the allocations a phase makes are `O(columns)`, never `O(writes)`.
//! - A question: a binary search a run, `O(log n)` each, `O(log² n)` in all with the runs at most
//!   `log2(n) + 1`, plus the answer's length. The tail is empty after the seal a question makes.
//! - Memory: one entry `(K, V)` a key a run, until a merge drops the older of two equal keys; a
//!   tail entry carries its place (`u32`) as the sort's scratch, so the stable order a newest-wins
//!   sort needs costs no buffer beside it (`core` has no stable sort).
//!
//! Every allocation the table makes is counted ([`RunsCost::allocations`]): it is the only maker
//! of its columns, so the count is exact up to saturation at `u64::MAX`.

use core::cmp::Ordering;
use core::mem::size_of;

use blaze_own::{LinearGuard, SharedAlloc, Vec, cap::Vec as CapVec};

use crate::engine::SVec;
use crate::last::{guard_column, guarded_column};

/// The most writes a tail holds before it is sealed on its own (rule 18): a place is a `u32`.
pub const TAIL_CAP: usize = 0xffff_ffff;

/// Tail buffer capacity retained after a seal (bytes): larger tails are released back to the
/// allocator so a single heavy phase does not pin megabytes of idle scratch for the whole request.
const TAIL_RETAIN_BYTES: usize = 64 * 1024;

/// In a column sorted by key and then age, emit the last entry of each key.
pub(crate) fn newest_by<'a, T, K: Eq>(entries: &'a [T], key: impl Fn(&T) -> K + 'a) -> impl Iterator<Item = &'a T> {
    entries.windows(2).filter_map(move |pair| {
        let [current, next] = pair else { return None };
        (key(current) != key(next)).then_some(current)
    }).chain(entries.last())
}

/// What a table holds and has cost: the profile's counters.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct RunsCost {
    /// Entries held now, in the runs and the tail. A key written again after its run was sealed
    /// is held twice until a merge meets the two.
    pub entries: u64,
    /// Bytes of the columns' capacity now: the runs, the list of runs and the tail.
    pub bytes: u64,
    /// Allocations made since the table was made: each run sealed or merged, and each growth of
    /// the tail or of the list of runs.
    pub allocations: u64,
    /// Runs held now.
    pub runs: u32,
    /// Seals: sorts of the tail, saturating at `u32::MAX`.
    pub seals: u32,
}

/// A table of `K -> V`, newest write winning, as sorted columns (the module's doc).
pub struct Runs<'a, K, V> {
    alloc: SharedAlloc<'a>,
    /// Sealed runs, oldest first: each sorted by key, each key once, each more than twice as long
    /// as the next newer one.
    runs: CapVec<CapVec<(K, V)>>,
    /// Writes since the last seal, in the order written: the key, its place, the value.
    tail: CapVec<(K, u32, V)>,
    allocations: u64,
    seals: u32,
}

impl<K, V> Drop for Runs<'_, K, V> {
    fn drop(&mut self) {
        with alloc = self.alloc.local() {
            while let Some(run) = self.runs.pop() {
                run.free();
            }
            self.runs.clear_and_free();
            self.tail.clear_and_free();
        }
    }
}

impl<'a, K: Ord + Copy, V: Copy> Runs<'a, K, V> {
    /// An empty table over `alloc`: nothing allocated until the first write.
    pub fn new_in(alloc: SharedAlloc<'a>) -> Runs<'a, K, V> {
        Runs { alloc, runs: CapVec::new(), tail: CapVec::new(), allocations: 0, seals: 0 }
    }

    /// Limit speculative reservation to one retained buffer. Actual writes can
    /// grow the tail up to [`TAIL_CAP`] before sealing.
    pub fn reserve(&mut self, writes: usize) {
        let limit = TAIL_RETAIN_BYTES / size_of::<(K, u32, V)>();
        let len = self.tail.len();
        let target = len.saturating_add(writes).min(limit);
        let had = self.tail.capacity();
        if target > had {
            // Keep geometric growth without letting reserve double past the retention limit.
            let capacity = target.max(had.saturating_mul(2)).min(limit);
            with alloc = self.alloc.local() { self.tail.reserve_exact(capacity - len) };
            self.allocations = self.allocations.saturating_add(1);
        }
    }

    /// `key` holds `value` from now on.
    pub fn write(&mut self, key: K, value: V) {
        let place = match u32::try_from(self.tail.len()) {
            Ok(place) if place < u32::MAX => place,
            Ok(_) | Err(_) => {
                self.seal();
                0
            }
        };
        let had = self.tail.capacity();
        with alloc = self.alloc.local() { self.tail.push((key, place, value)) };
        self.allocations = self.allocations.saturating_add(u64::from(self.tail.capacity() != had));
    }

    /// Whether every write is in a run: a question walks no tail.
    pub fn is_sealed(&self) -> bool {
        self.tail.is_empty()
    }

    /// The tail sorted once into a run, each key its newest write, and the runs merged down to
    /// their geometric shape. Nothing when nothing was written since the last seal.
    pub fn seal(&mut self) {
        if self.tail.is_empty() {
            return;
        }
        // A comparison or allocation can unwind. Until the run is installed,
        // get() needs the original write order for its reverse scan.
        let mut tail = LinearGuard::new(self.tail.as_mut_slice(), |entries: &mut [(K, u32, V)]| {
            entries.sort_unstable_by_key(|entry| entry.1);
        });
        tail.sort_unstable_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
        let unique = newest_by(&**tail, |entry| entry.0).count();
        let cap = self.alloc.local();
        let mut run = guarded_column(unique, cap);
        self.allocations = self.allocations.saturating_add(1);
        for newest in newest_by(&**tail, |entry| entry.0) {
            with alloc = cap { run.push((newest.0, newest.2)) };
        }
        // Keep the old runs installed through every fallible merge. Removing
        // any suffix leaves room for the replacement without another growth.
        let mut keep = self.runs.len();
        for (at, older) in self.runs.iter().enumerate().rev() {
            if older.len() > run.len().saturating_mul(2) {
                break;
            }
            let mut both = guarded_column(older.len().saturating_add(run.len()), cap);
            merge_each(older, &run, |entry| with alloc = cap { both.push(entry) });
            run = both;
            self.allocations = self.allocations.saturating_add(1);
            keep = at;
        }
        let had = self.runs.capacity();
        with alloc = cap {
            // Reserve before releasing the guard. Growth can unwind.
            if keep == self.runs.len() {
                self.runs.reserve(1);
            }
            while self.runs.len() > keep {
                if let Some(retired) = self.runs.pop() {
                    retired.free();
                }
            }
            self.runs.push(LinearGuard::dismiss(run));
        }
        self.allocations = self.allocations.saturating_add(u64::from(self.runs.capacity() != had));
        self.seals = self.seals.saturating_add(1);
        LinearGuard::dismiss(tail);
        self.tail.clear();
        if self.tail.capacity().saturating_mul(size_of::<(K, u32, V)>()) > TAIL_RETAIN_BYTES {
            with alloc = self.alloc.local() { self.tail.clear_and_free() };
        }
    }

    /// The value `key` holds, `None` when it was never written.
    pub fn get(&self, key: &K) -> Option<V> {
        if let Some(found) = self.tail.iter().rev().find(|entry| entry.0 == *key) {
            return Some(found.2);
        }
        for run in self.runs.iter().rev() {
            if let Ok(at) = run.binary_search_by(|entry| entry.0.cmp(key)) {
                return run.get(at).map(|entry| entry.1);
            }
        }
        None
    }

    /// Every entry whose key `place` puts in the range (`Equal`; `Less`: before it, `Greater`:
    /// after it), with its age: a larger age is a newer write. `place` is monotone over `K`'s
    /// order, so the range is one stretch of each run, found by halving. An entry of the tail is
    /// newer than every run's; the tail is walked whole, so a caller seals before asking.
    pub fn each_in(&self, place: impl Fn(&K) -> Ordering, mut each: impl FnMut(&K, &V, u64)) {
        for (age, run) in (0u64..).zip(self.runs.iter()) {
            let from = run.partition_point(|entry| place(&entry.0) == Ordering::Less);
            for entry in run.iter().skip(from) {
                if place(&entry.0) != Ordering::Equal {
                    break;
                }
                each(&entry.0, &entry.1, age);
            }
        }
        let base = u64::try_from(self.runs.len()).unwrap_or(u64::MAX).saturating_add(1);
        for entry in self.tail.iter() {
            if place(&entry.0) == Ordering::Equal {
                each(&entry.0, &entry.2, base.saturating_add(u64::from(entry.1)));
            }
        }
    }

    /// The whole table as one sorted column, each key once with its newest value: the request's
    /// end, which reads it once.
    pub fn into_sorted(mut self) -> SVec<'a, (K, V)> {
        self.seal();
        // Materialize the public SVec only at the last merge.
        let cap = self.alloc.local();
        let Some(newest) = self.runs.pop() else { return Vec::new_in(self.alloc) };
        let mut run = guard_column(newest, cap);
        while let Some(older) = self.runs.pop() {
            let older = guard_column(older, cap);
            if self.runs.is_empty() {
                return merged(&older, &run, self.alloc);
            }
            let capacity = older.len().saturating_add(run.len());
            let mut both = guard_column(with alloc = cap { CapVec::with_capacity(capacity) }, cap);
            merge_each(&older, &run, |entry| with alloc = cap { both.push(entry) });
            run = both;
        }
        merged(&[], &run, self.alloc)
    }

    /// What the table holds and has cost so far.
    pub fn cost(&self) -> RunsCost {
        let mut entries = self.tail.len();
        let mut bytes = self.runs.capacity().saturating_mul(size_of::<CapVec<(K, V)>>())
            .saturating_add(self.tail.capacity().saturating_mul(size_of::<(K, u32, V)>()));
        for run in self.runs.iter() {
            entries = entries.saturating_add(run.len());
            bytes = bytes.saturating_add(run.capacity().saturating_mul(size_of::<(K, V)>()));
        }
        RunsCost {
            entries: u64::try_from(entries).unwrap_or(u64::MAX),
            bytes: u64::try_from(bytes).unwrap_or(u64::MAX),
            allocations: self.allocations,
            runs: u32::try_from(self.runs.len()).unwrap_or(u32::MAX),
            seals: self.seals,
        }
    }
}

/// Two sorted runs, each key once, as one: of two equal keys the newer's entry is kept.
pub(crate) fn merged<'a, K: Ord + Copy, V: Copy>(older: &[(K, V)], newer: &[(K, V)], alloc: SharedAlloc<'a>) -> SVec<'a, (K, V)> {
    let capacity = older.len().saturating_add(newer.len());
    let mut out: SVec<'a, (K, V)> = Vec::with_capacity_in(capacity, alloc);
    merge_each(older, newer, |entry| out.push(entry));
    out
}

fn merge_each<K: Ord + Copy, V: Copy>(older: &[(K, V)], newer: &[(K, V)], mut emit: impl FnMut((K, V))) {
    let mut left = older.iter().copied();
    let mut right = newer.iter().copied();
    let mut a = left.next();
    let mut b = right.next();
    while let (Some(old), Some(new)) = (a, b) {
        match old.0.cmp(&new.0) {
            Ordering::Less => {
                emit(old);
                a = left.next();
            }
            Ordering::Greater => {
                emit(new);
                b = right.next();
            }
            Ordering::Equal => {
                emit(new);
                a = left.next();
                b = right.next();
            }
        }
    }
    if let Some(last) = a.or(b) {
        emit(last);
    }
    left.chain(right).for_each(emit);
}
