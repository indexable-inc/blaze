use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, replace_linear, take_option};
use core::fmt;
use core::ops::{Deref, DerefMut};

/// Keeps a value and its teardown capability together. Calling DropWith directly
/// keeps borrows inside T covariant, which a stored fn(T) would prevent.
pub struct Guarded<'a, T: DropWith<Alloc<'a>>> {
    pair: Option<GuardedPair<'a, T>>,
}

/// Keep the fields private outside scope. A public mutable tuple would let callers
/// replace the allocator independently of the storage it must release.
pub struct GuardedPair<'a, T>(pub(crate) T, pub(crate) Alloc<'a>);

impl<'a, T: DropWith<Alloc<'a>>> AsRef<T> for Guarded<'a, T> {
    fn as_ref(&self) -> &T {
        &self.0
    }
}

pub(crate) fn guard<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    Guarded { pair: Some(GuardedPair(value, alloc)) }
}

impl<'a, T: DropWith<Alloc<'a>>> Drop for Guarded<'a, T> {
    fn drop(&mut self) {
        if let Some(GuardedPair(value, alloc)) = take_option(&mut self.pair) {
            value.drop_with(alloc);
        }
    }
}

impl<'a, T: DropWith<Alloc<'a>>> Deref for Guarded<'a, T> {
    type Target = GuardedPair<'a, T>;

    fn deref(&self) -> &Self::Target {
        self.pair.as_ref().expect("live scope guard")
    }
}

impl<'a, T: DropWith<Alloc<'a>>> DerefMut for Guarded<'a, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.pair.as_mut().expect("live scope guard")
    }
}

impl<'a, T: DropWith<Alloc<'a>> + fmt::Debug> fmt::Debug for Guarded<'a, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.0, f)
    }
}

/// Keep the first of each equal run in an already sorted vector.
pub(crate) fn dedup_sorted<T: Copy + PartialEq>(values: &mut Vec<T>) {
    dedup_sorted_by_key(values, |value| *value);
}

pub(crate) fn dedup_sorted_by_key<T: Copy, K: PartialEq>(values: &mut Vec<T>, mut key: impl FnMut(&T) -> K) {
    let mut kept = 0;
    for read in 0..values.len() {
        let value = values[read];
        if kept == 0 || key(&values[kept - 1]) != key(&value) {
            values[kept] = value;
            kept += 1;
        }
    }
    values.truncate(kept);
}

/// A capability vector that retains its teardown context across ordinary return boundaries.
/// The fixed teardown policy needs no per-vector function pointer.
pub struct GuardedVec<'a, T>(Vec<T>, Alloc<'a>);

const _: () = assert!(core::mem::size_of::<GuardedVec<'static, u8>>() <= 4 * core::mem::size_of::<usize>());

impl<T> Drop for GuardedVec<'_, T> {
    #[inline]
    fn drop(&mut self) {
        with alloc = self.1 { self.0.clear_and_free(); }
    }
}

impl<'a, T> GuardedVec<'a, T> {
    #[inline]
    pub(crate) fn from_guard(mut value: Guarded<'a, Vec<T>>) -> Self {
        let GuardedPair(vec, alloc) = take_option(&mut value.pair).expect("live scope guard");
        Self(vec, alloc)
    }

    #[inline]
    pub(crate) fn from_slice_in(items: &[T], alloc: Alloc<'a>) -> Self
    where
        T: Clone,
    {
        let value = with alloc = alloc { Vec::<T>::from_slice(items) };
        Self(value, alloc)
    }

    #[inline]
    pub fn from_iter_in(items: impl IntoIterator<Item = T>, alloc: Alloc<'a>) -> Self {
        let mut out = Self::new_in(alloc);
        out.extend(items);
        out
    }

    #[inline]
    pub fn reserve(&mut self, additional: usize) {
        with alloc = self.1 { self.0.reserve(additional) }
    }

    #[inline]
    pub(crate) fn insert_shift(&mut self, index: usize, value: T) {
        with alloc = self.1 { self.0.insert_shift(index, value) }
    }

    #[inline]
    pub(crate) fn remove_swap(&mut self, index: usize) -> T {
        self.0.remove_swap(index)
    }

    #[inline]
    pub(crate) fn remove_shift(&mut self, index: usize) -> T {
        self.0.remove_shift(index)
    }

    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        let mut kept = 0;
        for read in 0..self.len() {
            if keep(&self[read]) {
                if read != kept {
                    self.swap(kept, read);
                }
                kept += 1;
            }
        }
        self.truncate(kept);
    }

    #[inline]
    pub(crate) fn dedup_by_key<K: PartialEq>(&mut self, mut key: impl FnMut(&mut T) -> K) {
        self.dedup_by(|a, b| key(a) == key(b));
    }

    #[inline]
    pub const fn new_in(alloc: Alloc<'a>) -> Self {
        Self(Vec::new(), alloc)
    }

    #[inline]
    pub(crate) fn with_capacity_in(capacity: usize, alloc: Alloc<'a>) -> Self {
        let vec = with alloc = alloc { Vec::<T>::with_capacity(capacity) };
        Self(vec, alloc)
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self.0.as_slice()
    }

    #[inline]
    pub(crate) fn as_mut_slice(&mut self) -> &mut [T] {
        self.0.as_mut_slice()
    }

    #[inline]
    pub(crate) fn pop(&mut self) -> Option<T> {
        self.0.pop()
    }

    #[inline]
    pub(crate) fn truncate(&mut self, len: usize) {
        self.0.truncate(len);
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        self.0.clear();
    }

    #[inline]
    pub fn push(&mut self, value: T) {
        with alloc = self.1 { self.0.push(value) }
    }

    #[inline]
    pub(crate) fn extend_from_slice(&mut self, values: &[T])
    where
        T: Clone,
    {
        with alloc = self.1 { self.0.extend_from_slice(values) }
    }

    #[inline]
    pub(crate) fn resize(&mut self, len: usize, value: T)
    where
        T: Clone,
    {
        with alloc = self.1 { self.0.resize(len, value) }
    }

    #[inline]
    pub(crate) fn dedup(&mut self)
    where
        T: PartialEq,
    {
        self.dedup_by(|a, b| *a == *b);
    }

    #[inline]
    pub(crate) fn dedup_by(&mut self, mut same: impl FnMut(&mut T, &mut T) -> bool) {
        let len = self.len();
        if len <= 1 {
            return;
        }
        let mut write = 1;
        for read in 1..len {
            let (head, tail) = self.as_mut_slice().split_at_mut(read);
            if !same(&mut tail[0], &mut head[write - 1]) {
                if write != read {
                    self.as_mut_slice().swap(write, read);
                }
                write += 1;
            }
        }
        self.truncate(write);
    }
}

impl<T> Deref for GuardedVec<'_, T> {
    // Borrow only the elements. A mutable vector borrow could detach storage from its allocator.
    type Target = [T];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl<T> DerefMut for GuardedVec<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.as_mut_slice()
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

impl<T: Clone> Clone for GuardedVec<'_, T> {
    fn clone(&self) -> Self {
        Self::from_slice_in(self.as_slice(), self.1)
    }
}

impl<T> Extend<T> for GuardedVec<'_, T> {
    #[inline]
    fn extend<I: IntoIterator<Item = T>>(&mut self, items: I) {
        with alloc = self.1 { self.0.extend_from_iter(items) }
    }
}

/// Yield in insertion order without reversing the buffer. Each popped tail value
/// fills a consumed front slot. After the two meet, popping those slots yields
/// the remaining values in order. The guard always owns exactly the unread values.
pub struct GuardedIntoIter<'a, T> {
    values: GuardedVec<'a, T>,
    front: usize,
}

impl<'a, T> IntoIterator for GuardedVec<'a, T> {
    type Item = T;
    type IntoIter = GuardedIntoIter<'a, T>;

    fn into_iter(self) -> Self::IntoIter {
        GuardedIntoIter { values: self, front: 0 }
    }
}

impl<T> Iterator for GuardedIntoIter<'_, T> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<T> {
        let last = self.values.pop()?;
        if self.front >= self.values.len() {
            return Some(last);
        }
        let at = self.front;
        self.front += 1;
        Some(core::mem::replace(&mut self.values[at], last))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.values.len();
        (len, Some(len))
    }
}

impl<T> ExactSizeIterator for GuardedIntoIter<'_, T> {}

impl<'s, T> IntoIterator for &'s GuardedVec<'_, T> {
    type Item = &'s T;
    type IntoIter = core::slice::Iter<'s, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'s, T> IntoIterator for &'s mut GuardedVec<'_, T> {
    type Item = &'s mut T;
    type IntoIter = core::slice::IterMut<'s, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

/// Owned text crossing ordinary Rust returns and formatting callbacks.
pub struct GuardedString<'a>(String, Alloc<'a>);

impl Drop for GuardedString<'_> {
    #[inline]
    fn drop(&mut self) {
        replace_linear(&mut self.0, String::new()).drop_with(self.1);
    }
}

impl<'a> GuardedString<'a> {
    #[inline]
    pub(crate) fn with_capacity_in(capacity: usize, alloc: Alloc<'a>) -> Self {
        let text = with alloc = alloc { String::with_capacity(capacity) };
        Self(text, alloc)
    }

    #[inline]
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Self {
        Self(String::new(), alloc)
    }

    #[inline]
    pub fn from_str_in(s: &str, alloc: Alloc<'a>) -> Self {
        let text = with alloc = alloc { String::from_str(s) };
        Self(text, alloc)
    }

    #[inline]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    #[inline]
    pub(crate) fn truncate(&mut self, len: usize) {
        self.0.truncate(len);
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        self.truncate(0);
    }

    #[inline]
    pub(crate) fn push(&mut self, ch: char) {
        with alloc = self.1 { self.0.push(ch) }
    }

    #[inline]
    pub(crate) fn push_str(&mut self, s: &str) {
        with alloc = self.1 { self.0.push_str(s) }
    }
}

impl Deref for GuardedString<'_> {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Write for GuardedString<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.push_str(s);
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
        fmt::Display::fmt(self.as_str(), f)
    }
}

impl PartialEq for GuardedString<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for GuardedString<'_> {}

impl Clone for GuardedString<'_> {
    fn clone(&self) -> Self {
        Self::from_str_in(self.as_str(), self.1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::cell::Cell;

    struct Counted<'a>(usize, &'a Cell<usize>);

    impl Drop for Counted<'_> {
        fn drop(&mut self) {
            self.1.set(self.1.get() + 1);
        }
    }

    #[test]
    fn retain_and_remove_release_each_element_once() {
        let drops = Cell::new(0);
        let mut values = GuardedVec::from_iter_in((0..8).map(|i| Counted(i, &drops)), Alloc::global());
        values.retain(|item| item.0 % 2 == 1);
        assert_eq!(drops.get(), 4);
        let removed = values.remove_shift(1);
        assert_eq!(removed.0, 3);
        assert!(values.iter().map(|item| item.0).eq([1, 5, 7]));
        drop(values);
        assert_eq!(drops.get(), 7);
        drop(removed);
        assert_eq!(drops.get(), 8);
    }

    #[test]
    fn ordered_iteration_releases_every_unread_element() {
        for len in 0..10 {
            for take in 0..=len {
                let drops = Cell::new(0);
                let values = GuardedVec::from_iter_in((0..len).map(|i| Counted(i, &drops)), Alloc::global());
                let mut iter = values.into_iter();
                for i in 0..take {
                    assert_eq!(iter.len(), len - i);
                    assert_eq!(iter.next().expect("initialized element").0, i);
                }
                assert_eq!(drops.get(), take);
                drop(iter);
                assert_eq!(drops.get(), len);
            }
        }
    }
}
