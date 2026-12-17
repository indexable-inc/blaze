//! Bind a capability container to its original allocator when it escapes a
//! single call. Elements must have ordinary drop glue (including other guards).
use core::fmt;

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

// The callback accepts *any* allocator lifetime so the guard is covariant
// in the allocator borrow. Only the original grant is ever installed.
type Guard<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Guard<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    let cleanup: for<'b> fn((T, Alloc<'b>)) = release::<T>;
    LinearGuard::new((value, alloc), cleanup)
}

/// An owned sequence. Only the slice is exposed, keeping storage paired with its grant.
pub struct GuardedVec<'a, T>(Guard<'a, Vec<T>>);

impl<'a, T> GuardedVec<'a, T> {
    pub fn new() -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::new(), alloc))
    }

    pub fn new_in(alloc: Alloc<'a>) -> Self {
        with alloc = alloc { Self::new() }
    }

    /// Reserve at most 1 MiB up front. Grow beyond that only as elements arrive.
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'a> {
        let limit = (1usize << 20) / core::mem::size_of::<T>().max(1);
        Self(guard(Vec::with_capacity(capacity.min(limit)), alloc))
    }

    pub fn with_capacity_in(capacity: usize, alloc: Alloc<'a>) -> Self {
        with alloc = alloc { Self::with_capacity(capacity) }
    }

    pub fn as_slice(&self) -> &[T] {
        self.0.0.as_slice()
    }

    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.0.0.as_mut_slice()
    }

    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }

    pub fn iter(&self) -> core::slice::Iter<'_, T> {
        self.as_slice().iter()
    }

    pub fn iter_mut(&mut self) -> core::slice::IterMut<'_, T> {
        self.as_mut_slice().iter_mut()
    }

    pub fn get(&self, index: usize) -> Option<&T> {
        self.as_slice().get(index)
    }

    fn alloc(&self) -> Alloc<'a> {
        self.0.1
    }

    // Leave element parameters unmarked so Blaze rejects raw linear values.
    // Teardown runs ordinary element drops and only frees the outer buffer.
    pub fn push(&mut self, value: T) {
        with alloc = self.alloc() { self.0.0.push(value) }
    }

    pub fn pop(&mut self) -> Option<T> {
        self.0.0.pop()
    }

    pub fn insert_shift(&mut self, index: usize, value: T) {
        with alloc = self.alloc() { self.0.0.insert_shift(index, value) }
    }

    pub fn remove_shift(&mut self, index: usize) -> T {
        self.0.0.remove_shift(index)
    }

    pub fn clear(&mut self) {
        self.0.0.clear();
    }

    pub fn dedup_by(&mut self, mut same: impl FnMut(&T, &T) -> bool) {
        let mut kept = 0;
        // Each iteration retains at most one row, so kept <= read < len.
        // Leave duplicates initialized in the gap for ordinary drop at truncation.
        for read in 0..self.len() {
            let (processed, pending) = self.as_mut_slice().split_at_mut(read);
            let (unique, gap) = processed.split_at_mut(kept);
            if let Some(row) = pending.first_mut() {
                if !unique.last().is_some_and(|first| same(row, first)) {
                    if let Some(free) = gap.first_mut() {
                        core::mem::swap(free, row);
                    }
                    kept += 1;
                }
            }
        }
        self.0.0.truncate(kept);
    }

    pub fn dedup(&mut self)
    where
        T: PartialEq,
    {
        self.dedup_by(|later, first| later == first);
    }
}

impl<'a, T: Clone> GuardedVec<'a, T> {
    pub fn from_slice(values: &[T]) -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::from_slice(values), alloc))
    }

    pub fn from_slice_in(values: &[T], alloc: Alloc<'a>) -> Self {
        with alloc = alloc { Self::from_slice(values) }
    }

    pub fn from_elem(value: T, len: usize) -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::from_elem(value, len), alloc))
    }

    pub fn extend_from_slice(&mut self, values: &[T]) {
        with alloc = self.alloc() { self.0.0.extend_from_slice(values) }
    }

    pub fn resize(&mut self, len: usize, value: T) {
        with alloc = self.alloc() { self.0.0.resize(len, value) }
    }
}

/// As with slices, callers must supply an in-bounds index. Use `get` for guest offsets.
impl<T, I: core::slice::SliceIndex<[T]>> core::ops::Index<I> for GuardedVec<'_, T> {
    type Output = I::Output;

    fn index(&self, index: I) -> &Self::Output {
        core::ops::Index::index(self.as_slice(), index)
    }
}

impl<T, I: core::slice::SliceIndex<[T]>> core::ops::IndexMut<I> for GuardedVec<'_, T> {
    fn index_mut(&mut self, index: I) -> &mut Self::Output {
        core::ops::IndexMut::index_mut(self.as_mut_slice(), index)
    }
}

impl<'s, T> IntoIterator for &'s GuardedVec<'_, T> {
    type Item = &'s T;
    type IntoIter = core::slice::Iter<'s, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Pops in original order. Dropping the iterator releases all unread elements.
pub struct IntoIter<'a, T>(GuardedVec<'a, T>);

impl<T> Iterator for IntoIter<'_, T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.0.pop()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.0.len();
        (len, Some(len))
    }
}

impl<'a, T> IntoIterator for GuardedVec<'a, T> {
    type Item = T;
    type IntoIter = IntoIter<'a, T>;

    fn into_iter(mut self) -> Self::IntoIter {
        self.as_mut_slice().reverse();
        IntoIter(self)
    }
}

impl<T: Clone> Clone for GuardedVec<'_, T> {
    fn clone(&self) -> Self {
        Self::from_slice_in(self.as_slice(), self.alloc())
    }
}

impl<T: fmt::Debug> fmt::Debug for GuardedVec<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T: PartialEq> PartialEq for GuardedVec<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for GuardedVec<'_, T> {}

/// Owned UTF-8 with teardown bound to the same grant used for growth.
pub struct GuardedString<'a>(Guard<'a, String>);

impl<'a> GuardedString<'a> {
    pub fn new() -> Self using alloc: Alloc<'a> {
        Self(guard(String::new(), alloc))
    }

    pub fn new_in(alloc: Alloc<'a>) -> Self {
        with alloc = alloc { Self::new() }
    }

    pub fn from_str(text: &str) -> Self using alloc: Alloc<'a> {
        Self(guard(String::from_str(text), alloc))
    }

    pub fn from_str_in(text: &str, alloc: Alloc<'a>) -> Self {
        with alloc = alloc { Self::from_str(text) }
    }

    pub fn as_str(&self) -> &str {
        self.0.0.as_str()
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.as_str().as_bytes()
    }

    pub fn len(&self) -> usize {
        self.as_str().len()
    }

    pub fn is_empty(&self) -> bool {
        self.as_str().is_empty()
    }

    pub fn push_str(&mut self, text: &str) {
        with alloc = self.0.1 { self.0.0.push_str(text) }
    }

    pub fn push(&mut self, ch: char) {
        with alloc = self.0.1 { self.0.0.push(ch) }
    }
}

impl Clone for GuardedString<'_> {
    fn clone(&self) -> Self {
        Self::from_str_in(self.as_str(), self.0.1)
    }
}

impl PartialEq for GuardedString<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for GuardedString<'_> {}

impl fmt::Write for GuardedString<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.push_str(text);
        Ok(())
    }
}

impl fmt::Debug for GuardedString<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Display for GuardedString<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl core::borrow::Borrow<str> for GuardedString<'_> {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl PartialOrd for GuardedString<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for GuardedString<'_> {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.as_str().cmp(other.as_str())
    }
}

#[cfg(test)]
#[test]
fn dedup_preserves_the_first_owned_value_in_each_run() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut rows = GuardedVec::new_in(alloc);
    for (key, text) in [(1, "a"), (1, "b"), (2, "c"), (2, "d"), (3, "e")] {
        rows.push((key, GuardedString::from_str_in(text, alloc)));
    }
    rows.dedup_by(|later, first| later.0 == first.0);
    let mut rows = rows.into_iter();
    assert_eq!(rows.next().expect("first").1.as_str(), "a");
    assert_eq!(rows.next().expect("second").1.as_str(), "c");
    assert_eq!(rows.next().expect("third").1.as_str(), "e");
    assert!(rows.next().is_none());
}
