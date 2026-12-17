//! Bind a capability container to its original allocator when it escapes a
//! single call. Elements must have ordinary drop glue (including other guards).
use core::fmt;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

// The callback accepts *any* allocator lifetime so the guard is covariant
// in the allocator borrow. Only the original grant is ever installed.
pub(crate) type Guard<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

pub(crate) fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Guard<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    let release: for<'b> fn((T, Alloc<'b>)) = release::<T>;
    LinearGuard::new((value, alloc), release)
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

    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::with_capacity(capacity), alloc))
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

    pub fn alloc(&self) -> Alloc<'a> {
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

    pub fn remove_shift(&mut self, index: usize) -> Option<T> {
        self.as_slice().get(index)?;
        Some(self.0.0.remove_shift(index))
    }

    pub fn clear(&mut self) {
        self.0.0.clear();
    }

    // Move retained items into the prefix without cloning. The displaced
    // elements stay initialized until truncate, including on predicate panic.
    fn compact(&mut self, mut keep: impl FnMut(&T, Option<&T>) -> bool) {
        let mut kept: usize = 0;
        let mut i = 0;
        while let Some(item) = self.get(i) {
            if keep(item, kept.checked_sub(1).and_then(|last| self.get(last))) {
                if kept != i {
                    self.swap(kept, i);
                }
                kept += 1;
            }
            i += 1;
        }
        self.truncate(kept);
    }

    pub fn dedup_by(&mut self, mut same: impl FnMut(&T, &T) -> bool) {
        self.compact(|item, previous| previous.is_none_or(|first| !same(item, first)));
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

impl<T> Extend<T> for GuardedVec<'_, T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        with alloc = self.alloc() { self.0.0.extend_from_iter(iter) }
    }
}

impl<T> Deref for GuardedVec<'_, T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T> DerefMut for GuardedVec<'_, T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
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
        self.reverse();
        IntoIter(self)
    }
}

impl<T: Clone> Clone for GuardedVec<'_, T> {
    fn clone(&self) -> Self {
        Self::from_slice_in(self, self.alloc())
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

    pub fn push_str(&mut self, text: &str) {
        with alloc = self.0.1 { self.0.0.push_str(text) }
    }

    pub fn clear(&mut self) {
        self.0.0.clear();
    }
}

impl<'a, T> GuardedVec<'a, T> {
    pub fn reserve(&mut self, additional: usize) {
        with alloc = self.alloc() { self.0.0.reserve(additional) }
    }

    pub fn try_reserve(&mut self, additional: usize) -> Result<(), blaze_own::AllocFailure> {
        with alloc = self.alloc() { self.0.0.try_reserve(additional) }
    }

    pub fn try_push(&mut self, value: T) -> Result<(), blaze_own::Refused<T>> {
        with alloc = self.alloc() { self.0.0.try_push(value) }
    }

    pub fn remove_swap(&mut self, index: usize) -> Option<T> {
        self.as_slice().get(index)?;
        Some(self.0.0.remove_swap(index))
    }

    pub fn truncate(&mut self, len: usize) {
        self.0.0.truncate(len);
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.compact(|item, _| keep(item));
    }

    /// Drain the whole sequence in insertion order, retaining the allocation.
    pub fn drain(&mut self, _: core::ops::RangeFull) -> Drain<'_, 'a, T> {
        self.reverse();
        Drain(self)
    }
}

pub struct Drain<'s, 'a, T>(&'s mut GuardedVec<'a, T>);

impl<T> Iterator for Drain<'_, '_, T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.0.pop()
    }
}

impl<T> Drop for Drain<'_, '_, T> {
    fn drop(&mut self) {
        self.0.clear();
    }
}

// Only simulation fixtures may select the test heap implicitly.
#[cfg(test)]
impl<T> Default for GuardedVec<'static, T> {
    fn default() -> Self {
        Self::new_in(blaze_own::testing::heap().alloc())
    }
}

#[cfg(test)]
impl<T> FromIterator<T> for GuardedVec<'static, T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut values = Self::default();
        values.extend(iter);
        values
    }
}

#[cfg(test)]
#[test]
fn invalid_removals_leave_the_sequence_intact() {
    let mut items = GuardedVec::from_iter([1, 2, 3]);
    assert_eq!(items.remove_swap(3), None);
    assert_eq!(items.remove_shift(usize::MAX), None);
    assert_eq!(items.as_slice(), &[1, 2, 3]);
    assert_eq!(items.remove_swap(0), Some(1));
    assert_eq!(items.remove_shift(0), Some(3));
    assert_eq!(items.pop(), Some(2));
    assert_eq!(items.remove_swap(0), None);
}

#[cfg(test)]
#[test]
fn dropping_a_partial_drain_releases_only_unread_elements() {
    use core::cell::Cell;

    struct Item<'a>(usize, &'a Cell<usize>);
    impl Drop for Item<'_> {
        fn drop(&mut self) {
            self.1.set(self.1.get() + 1);
        }
    }

    let drops = Cell::new(0);
    let mut items = GuardedVec::new_in(blaze_own::testing::heap().alloc());
    items.extend((0..4).map(|i| Item(i, &drops)));
    let first = crate::test_support::must_some(items.drain(..).next(), "first item");
    assert_eq!(first.0, 0);
    assert_eq!(drops.get(), 3);
    assert!(items.is_empty());
    drop(first);
    assert_eq!(drops.get(), 4);
}
