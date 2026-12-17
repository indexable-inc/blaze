//! Scoped capability storage for build scripts and native proc macros.
//! The public owners bind growth and teardown to the original allocator.
//! Nested owners must have ordinary drop glue, including other guarded owners.

use core::fmt;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, replace_linear};

// Only reserve a bounded initial buffer. Further growth follows actual writes.
const INITIAL_BYTES: usize = 64 * 1024;

// An empty container owns no allocation. Replacing the live value with one
// keeps dereference total even during teardown, without storing a fn(T).
pub(crate) trait Container<'a>: DropWith<Alloc<'a>> {
    fn empty() -> Self;
}

impl<'a, T> Container<'a> for Vec<T> {
    fn empty() -> Self { Self::new() }
}

impl<'a> Container<'a> for String {
    fn empty() -> Self { Self::new() }
}

#[cfg(feature = "runner")]
impl<'a, K, V> Container<'a> for blaze_own::cap::BTreeMap<K, V> {
    fn empty() -> Self { Self::new() }
}

// A typed destructor keeps T covariant for short borrows such as Env::vars.
pub(crate) struct Guarded<'a, T: Container<'a>> {
    inner: (T, Alloc<'a>),
}

pub(crate) fn guard<'a, T: Container<'a>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    Guarded { inner: (value, alloc) }
}

#[cfg(feature = "runner")]
impl<'a, T: Container<'a>> Guarded<'a, T> {
    pub(crate) fn dismiss(#[blaze::consumes] mut self) -> (T, Alloc<'a>) {
        (replace_linear(&mut self.inner.0, T::empty()), self.inner.1)
    }
}

impl<'a, T: Container<'a>> Drop for Guarded<'a, T> {
    fn drop(&mut self) {
        replace_linear(&mut self.inner.0, T::empty()).drop_with(self.inner.1);
    }
}

impl<'a, T: Container<'a>> Deref for Guarded<'a, T> {
    type Target = (T, Alloc<'a>);

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl<'a, T: Container<'a>> DerefMut for Guarded<'a, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

impl<'a, T: Container<'a> + fmt::Debug> fmt::Debug for Guarded<'a, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0, f)
    }
}

impl<'a, T: Container<'a> + PartialEq> PartialEq for Guarded<'a, T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}

impl<'a, T: Container<'a> + Eq> Eq for Guarded<'a, T> {}

/// A scratch vector that releases its allocation on every exit path.
#[cfg(feature = "runner")]
pub(crate) struct Scratch<'a, T>(Guarded<'a, Vec<T>>);

#[cfg(feature = "runner")]
impl<'a, T> Scratch<'a, T> {
    pub(crate) fn new() -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::new(), alloc))
    }

    pub(crate) fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'a> {
        Self(GuardedVec::<T>::with_capacity(capacity).0)
    }
}

#[cfg(feature = "runner")]
impl<T> Deref for Scratch<'_, T> {
    type Target = Vec<T>;

    fn deref(&self) -> &Self::Target {
        &self.0.0
    }
}

#[cfg(feature = "runner")]
impl<T> DerefMut for Scratch<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0.0
    }
}

/// Keep the first of each equal run in an already sorted vector.
#[cfg(feature = "runner")]
pub(crate) fn dedup_sorted<T: Copy + PartialEq>(values: &mut Vec<T>) {
    values.dedup();
}

/// An owned sequence. Only the slice is exposed, keeping storage paired with its grant.
pub struct GuardedVec<'a, T>(Guarded<'a, Vec<T>>);

impl<'a, T> GuardedVec<'a, T> {
    pub(crate) fn from_iter(iter: impl IntoIterator<Item = T>) -> Self using alloc: Alloc<'a> {
        let mut out = Self::new();
        out.extend_from_iter(iter);
        out
    }

    pub fn new() -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::new(), alloc))
    }

    pub fn new_in(alloc: Alloc<'a>) -> Self {
        with alloc = alloc { Self::new() }
    }

    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'a> {
        let limit = INITIAL_BYTES / core::mem::size_of::<T>().max(1);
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

    pub fn extend_from_iter(&mut self, iter: impl IntoIterator<Item = T>) {
        with alloc = self.0.1 { self.0.0.extend_from_iter(iter) }
    }

    pub fn truncate(&mut self, len: usize) {
        self.0.0.truncate(len);
    }

    // Leave element parameters unmarked so Blaze rejects raw linear values.
    // Teardown runs ordinary element drops and only frees the outer buffer.
    pub fn push(&mut self, value: T) {
        with alloc = self.0.1 { self.0.0.push(value) }
    }

    pub fn pop(&mut self) -> Option<T> {
        self.0.0.pop()
    }

    pub fn insert_shift(&mut self, index: usize, value: T) {
        with alloc = self.0.1 { self.0.0.insert_shift(index, value) }
    }

    pub fn remove_shift(&mut self, index: usize) -> T {
        self.0.0.remove_shift(index)
    }

    pub fn clear(&mut self) {
        self.0.0.clear();
    }

    // Move survivors into the prefix in input order. Truncation drops each
    // discarded owner once, and a panicking predicate leaves all slots valid.
    fn compact(&mut self, mut keep: impl FnMut(&T, Option<&T>) -> bool) {
        let mut kept = 0usize;
        for i in 0..self.len() {
            let Some(value) = self.get(i) else { break };
            let previous = kept.checked_sub(1).and_then(|at| self.get(at));
            if keep(value, previous) {
                if kept != i {
                    self.swap(kept, i);
                }
                kept += 1;
            }
        }
        self.0.0.truncate(kept);
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.compact(|value, _| keep(value));
    }

    pub fn dedup_by(&mut self, mut same: impl FnMut(&T, &T) -> bool) {
        self.compact(|value, previous| !previous.is_some_and(|first| same(value, first)));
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

    pub fn extend_from_slice(&mut self, values: &[T]) {
        with alloc = self.0.1 { self.0.0.extend_from_slice(values) }
    }

    pub fn resize(&mut self, len: usize, value: T) {
        with alloc = self.0.1 { self.0.0.resize(len, value) }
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
        Self::from_slice_in(self, self.0.1)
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
pub struct GuardedString<'a>(Guarded<'a, String>);

impl<'a> GuardedString<'a> {
    #[cfg(feature = "runner")]
    pub(crate) fn from_guarded(value: Guarded<'a, String>) -> Self {
        Self(value)
    }

    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'a> {
        Self(guard(String::with_capacity(capacity.min(INITIAL_BYTES)), alloc))
    }

    pub fn with_capacity_in(capacity: usize, alloc: Alloc<'a>) -> Self {
        with alloc = alloc { Self::with_capacity(capacity) }
    }

    /// Keep at most `len` bytes, ending at the preceding UTF-8 boundary.
    pub fn truncate(&mut self, len: usize) {
        let text = self.as_str();
        let mut end = len.min(text.len());
        while !text.is_char_boundary(end) {
            end -= 1;
        }
        self.0.0.truncate(end);
    }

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

    pub fn push(&mut self, ch: char) {
        with alloc = self.0.1 { self.0.0.push(ch) }
    }
}

impl Deref for GuardedString<'_> {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl Extend<char> for GuardedString<'_> {
    fn extend<I: IntoIterator<Item = char>>(&mut self, iter: I) {
        for ch in iter {
            self.push(ch);
        }
    }
}

impl Clone for GuardedString<'_> {
    fn clone(&self) -> Self {
        Self::from_str_in(self, self.0.1)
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
fn filtered_and_unread_owners_are_released_once() {
    use core::cell::Cell;

    struct Count<'a>(&'a Cell<usize>);
    impl Drop for Count<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
        }
    }

    let dropped = Cell::new(0);
    fn collect_until_missing(dropped: &Cell<usize>, inputs: &[Option<&str>]) -> Option<()> using alloc: Alloc<'_> {
        let mut rows = GuardedVec::new();
        for &input in inputs {
            rows.push((GuardedString::from_str(input?), Count(dropped)));
        }
        Some(())
    }
    with alloc = blaze_own::testing::heap().alloc() {
        assert_eq!(collect_until_missing(&dropped, &[Some("a"), Some("b"), None]), None);
        assert_eq!(dropped.replace(0), 2);
        let mut rows = GuardedVec::new();
        for text in ["skip", "a", "a", "b", "c"] {
            rows.push((GuardedString::from_str(text), Count(&dropped)));
        }
        rows.retain(|row| row.0.as_str() != "skip");
        rows.dedup_by(|later, first| later.0 == first.0);
        assert_eq!(dropped.get(), 2);
        let mut iter = rows.into_iter();
        let first = iter.next().expect("first survivor");
        assert_eq!(first.0.as_str(), "a");
        drop(iter);
        assert_eq!(dropped.get(), 4);
        drop(first);
    }
    assert_eq!(dropped.get(), 5);
}
