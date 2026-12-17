//! Shared lifetime-covariant RAII guards and formatting helpers for `blaze_own::cap::*`
//! and `blaze_hash::cap::*` linear containers inside `blaze-ladder`.

use core::alloc::Allocator;
use core::borrow::Borrow;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::mem::ManuallyDrop;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, Erased, LinearGuard, SharedAlloc};

// Accept any allocator borrow in the teardown callback so the guard stays covariant in `'a`.
pub(crate) type Guarded<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

pub(crate) fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(
        #[blaze::consumes] (value, alloc): (T, Alloc<'_>),
    ) {
        value.drop_with(alloc);
    }
    LinearGuard::new((value, alloc), release::<T> as for<'b> fn((T, Alloc<'b>)))
}

/// Pairs a linear owner with its allocator for teardown on every exit path.
///
/// A teardown function pointer mentioning `T` would make owners invariant in the lifetimes of
/// their elements. Wrapping in `ManuallyDrop` keeps both `T` and `'a` covariant while shielding
/// enclosing structs from transitive linearity.
pub struct Covariant<'a, T: for<'b> DropWith<Alloc<'b>>>(ManuallyDrop<(T, Alloc<'a>)>);

impl<'a, T: for<'b> DropWith<Alloc<'b>>> Covariant<'a, T> {
    /// Use the same allocator that owns the buffer and supply it for subsequent growth.
    pub fn new(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Self {
        Self(ManuallyDrop::new((value, alloc)))
    }

    /// Borrow the owner and its matching allocator together.
    pub fn get(&self) -> &(T, Alloc<'a>) {
        &self.0
    }
}

impl<T: for<'b> DropWith<Alloc<'b>>> Deref for Covariant<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0.0
    }
}

impl<T: for<'b> DropWith<Alloc<'b>>> DerefMut for Covariant<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0.0
    }
}

// The allocator is only teardown state. Comparisons and hashing must agree with
// the borrowed slice used to query a map without constructing an owned key.
impl<T: PartialEq + for<'b> DropWith<Alloc<'b>>> PartialEq for Covariant<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.deref() == other.deref()
    }
}

impl<T: Eq + for<'b> DropWith<Alloc<'b>>> Eq for Covariant<'_, T> {}

impl<T: Hash + for<'b> DropWith<Alloc<'b>>> Hash for Covariant<'_, T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.deref().hash(state);
    }
}

impl<T> Borrow<[T]> for Covariant<'_, Vec<T>> {
    fn borrow(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T: Clone> Clone for Covariant<'_, Vec<T>> {
    fn clone(&self) -> Self {
        let (values, owner) = self.get();
        with alloc = *owner {
            Self::new(values.clone_in(), *owner)
        }
    }
}

impl Clone for Covariant<'_, String> {
    fn clone(&self) -> Self {
        let (text, owner) = self.get();
        with alloc = *owner {
            Self::new(String::from_str(text.as_str()), *owner)
        }
    }
}

/// A linear vector with its teardown capability retained across early returns.
pub type OwnedVec<'a, T> = Covariant<'a, Vec<T>>;

impl<'a, T> Covariant<'a, Vec<T>> {
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        Self::new(Vec::new(), alloc)
    }

    pub fn with_capacity_in(n: usize, alloc: Alloc<'a>) -> Self {
        with alloc = alloc { Self::new(Vec::with_capacity(n), alloc) }
    }

    pub fn from_slice_in(items: &[T], alloc: Alloc<'a>) -> Self where T: Clone {
        with alloc = alloc { Self::new(Vec::from_slice(items), alloc) }
    }

    pub fn allocator(&self) -> &Alloc<'a> {
        &self.get().1
    }

    pub fn clone_into_in<'b>(&self, alloc: Alloc<'b>) -> OwnedVec<'b, T> where T: Clone {
        OwnedVec::from_slice_in(self.as_slice(), alloc)
    }

    pub fn push_in(&mut self, #[blaze::consumes] value: T) {
        with alloc = self.get().1 { self.push(value); }
    }

    pub fn insert_shift_in(&mut self, index: usize, #[blaze::consumes] value: T) {
        with alloc = self.get().1 { self.insert_shift(index, value); }
    }

    pub fn extend_from_slice_in(&mut self, items: &[T]) where T: Clone {
        with alloc = self.get().1 { self.extend_from_slice(items); }
    }

    pub fn extend_in(&mut self, items: impl IntoIterator<Item = T>) {
        with alloc = self.get().1 { self.extend_from_iter(items); }
    }

    pub fn reserve_in(&mut self, additional: usize) {
        with alloc = self.get().1 { self.reserve(additional); }
    }

    pub fn resize_in(&mut self, len: usize, value: T) where T: Clone {
        with alloc = self.get().1 { self.resize(len, value); }
    }

    pub fn into_items(self) -> Items<T, Alloc<'a>> {
        self.into_iter()
    }
}

impl<T> Extend<T> for OwnedVec<'_, T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        self.extend_in(iter);
    }
}

/// The guard drops the unconsumed suffix and frees the buffer on early exit.
pub struct Items<T, A: Allocator + Copy>(SharedVec<T, A>);

impl<T, A: Allocator + Copy> Iterator for Items<T, A> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.0.values.pop()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.0.len();
        (len, Some(len))
    }
}

impl<T, A: Allocator + Copy> ExactSizeIterator for Items<T, A> {}

impl<'a, T> IntoIterator for OwnedVec<'a, T> {
    type Item = T;
    type IntoIter = Items<T, Alloc<'a>>;

    fn into_iter(mut self) -> Self::IntoIter {
        let owner = self.get().1;
        let values = ManuallyDrop::new(core::mem::replace(&mut *self, Vec::new()));
        SharedVec { values, owner }.into_iter()
    }
}

impl<'s, T> IntoIterator for &'s Covariant<'_, Vec<T>> {
    type Item = &'s T;
    type IntoIter = core::slice::Iter<'s, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'s, T> IntoIterator for &'s mut Covariant<'_, Vec<T>> {
    type Item = &'s mut T;
    type IntoIter = core::slice::IterMut<'s, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl<T: fmt::Debug + for<'b> DropWith<Alloc<'b>>> fmt::Debug for Covariant<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.deref(), f)
    }
}

impl fmt::Display for Covariant<'_, String> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}

impl PartialEq<&str> for Covariant<'_, String> {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl fmt::Write for Covariant<'_, String> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        with alloc = self.get().1 {
            self.push_str(text);
        }
        Ok(())
    }
}

impl<T: for<'b> DropWith<Alloc<'b>>> Drop for Covariant<'_, T> {
    fn drop(&mut self) {
        // SAFETY: `Drop::drop` runs at most once, so `(value, alloc)` is taken out once and
        // torn down via `DropWith<Alloc>`.
        let (value, alloc) = unsafe { ManuallyDrop::take(&mut self.0) };
        value.drop_with(alloc);
    }
}

pub(crate) fn format_into(out: &mut String, args: fmt::Arguments<'_>) using alloc: Alloc<'_> {
    struct Writer<'s, 'a>(&'s mut String, Alloc<'a>);

    impl fmt::Write for Writer<'_, '_> {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            with alloc = self.1 {
                self.0.push_str(text);
            }
            Ok(())
        }
    }

    blaze_own::text::format_into(&mut Writer(out, alloc), args);
}

/// Format into a string guarded by its allocator, including during formatting.
pub fn format_covariant<'a>(alloc: Alloc<'a>, args: fmt::Arguments<'_>) -> Covariant<'a, String> {
    let mut buffer = Covariant::new(String::new(), alloc);
    blaze_own::text::format_into(&mut buffer, args);
    buffer
}

pub(crate) fn format_scratch<'a>(
    alloc: Alloc<'a>,
    args: fmt::Arguments<'_>,
) -> Guarded<'a, String> {
    let mut buffer = guard(String::new(), alloc);
    with alloc = alloc {
        format_into(&mut buffer.0, args);
    }
    buffer
}

/// Keep the first of each equal run in an already sorted vector.
pub(crate) fn dedup_sorted<T: Copy + PartialEq>(values: &mut Vec<T>) {
    dedup_sorted_by(values, T::eq);
}

/// Keep the first row of each run according to the sorted key.
pub(crate) fn dedup_sorted_by<T: Copy>(values: &mut Vec<T>, same: impl FnMut(&T, &T) -> bool) {
    let kept = unique_prefix_by(values, same).len();
    values.truncate(kept);
}

/// Compact sorted rows in place so encoders can write a count without rescanning the runs.
pub(crate) fn unique_prefix_by<T: Copy>(values: &mut [T], mut same: impl FnMut(&T, &T) -> bool) -> &[T] {
    let Some(&first) = values.first() else { return values };
    let mut last = first;
    let mut kept = 1;
    for read in 1..values.len() {
        let Some(&value) = values.get(read) else { break };
        if !same(&value, &last) {
            if kept != read {
                let Some(slot) = values.get_mut(kept) else { break };
                *slot = value;
            }
            last = value;
            kept += 1;
        }
    }
    values.get(..kept).unwrap_or(values)
}

/// Borrows a capability vector for visitors whose output is typed as `Extend`.
pub(crate) struct ExtendScratch<'v, 'a, T>(pub(crate) &'v mut Vec<T>, pub(crate) Alloc<'a>);

impl<T> Extend<T> for ExtendScratch<'_, '_, T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        with alloc = self.1 {
            self.0.extend_from_iter(iter);
        }
    }
}

/// Write a record directly into its final capability buffer.
pub struct RecordAlloc<'a>(pub Alloc<'a>);

impl<'a> blaze_format::WriterIn for RecordAlloc<'a> {
    type Buffer = Covariant<'a, Vec<u8>>;

    fn buffer(self, capacity: usize) -> Self::Buffer {
        with alloc = self.0 {
            Covariant::new(Vec::with_capacity(capacity), self.0)
        }
    }
}

impl<'a> blaze_format::WriteBuffer for Covariant<'a, Vec<u8>> {
    type In = RecordAlloc<'a>;

    fn len(&self) -> usize {
        Vec::len(self)
    }

    fn clear(&mut self) {
        Vec::clear(self);
    }

    fn reserve(&mut self, additional: usize) {
        with alloc = self.get().1 {
            Vec::reserve(self, additional);
        }
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) {
        with alloc = self.get().1 {
            Vec::extend_from_slice(self, bytes);
        }
    }

    fn resize(&mut self, len: usize, fill: u8) {
        with alloc = self.get().1 {
            Vec::resize(self, len, fill);
        }
    }

    fn as_mut_slice(&mut self) -> &mut [u8] {
        Vec::as_mut_slice(self)
    }
}

/// Keep the allocator's thread-safety guarantees when a buffer crosses workers.
/// Only the temporary growth and teardown handles are erased.
pub struct SharedVec<T, A: Allocator + Copy = SharedAlloc<'static>> {
    values: ManuallyDrop<Vec<T>>,
    owner: A,
}

impl<T, A: Allocator + Copy> SharedVec<T, A> {
    pub fn new_in(owner: A) -> Self {
        Self { values: ManuallyDrop::new(Vec::new()), owner }
    }

    pub fn with_capacity_in(capacity: usize, owner: A) -> Self {
        let provider = Erased::new(owner);
        with alloc = provider.handle() {
            Self { values: ManuallyDrop::new(Vec::with_capacity(capacity)), owner }
        }
    }

    pub fn from_slice_in(slice: &[T], owner: A) -> Self where T: Clone {
        let provider = Erased::new(owner);
        with alloc = provider.handle() {
            Self { values: ManuallyDrop::new(Vec::from_slice(slice)), owner }
        }
    }

    pub fn push_in(&mut self, #[blaze::consumes] value: T) {
        let provider = Erased::new(self.owner);
        with alloc = provider.handle() { self.values.push(value); }
    }

    pub fn extend_in(&mut self, items: impl IntoIterator<Item = T>) {
        let provider = Erased::new(self.owner);
        with alloc = provider.handle() { self.values.extend_from_iter(items); }
    }

    pub fn extend_from_slice_in(&mut self, items: &[T]) where T: Clone {
        let provider = Erased::new(self.owner);
        with alloc = provider.handle() { self.values.extend_from_slice(items); }
    }

    pub fn resize_in(&mut self, len: usize, value: T) where T: Clone {
        let provider = Erased::new(self.owner);
        with alloc = provider.handle() { self.values.resize(len, value); }
    }

    pub fn reserve_in(&mut self, additional: usize) {
        let provider = Erased::new(self.owner);
        with alloc = provider.handle() { self.values.reserve(additional); }
    }

    pub fn as_slice(&self) -> &[T] { self.values.as_slice() }

    pub fn as_mut_slice(&mut self) -> &mut [T] { self.values.as_mut_slice() }

    pub fn clear(&mut self) { self.values.clear(); }

    pub fn truncate(&mut self, len: usize) { self.values.truncate(len); }

    pub fn dedup(&mut self) where T: Copy + PartialEq {
        self.values.dedup();
    }

    pub fn dedup_with(&mut self, teardown: impl FnMut(T)) where T: PartialEq {
        self.values.dedup_with(teardown);
    }

    pub fn into_items(self) -> Items<T, A> {
        self.into_iter()
    }
}

impl<T, A: Allocator + Copy> Drop for SharedVec<T, A> {
    fn drop(&mut self) {
        let provider = Erased::new(self.owner);
        let values = core::mem::replace(&mut self.values, ManuallyDrop::new(Vec::new()));
        ManuallyDrop::into_inner(values).drop_with(provider.handle());
    }
}

// Expose only the elements. A mutable Vec would let safe callers swap buffers
// without their owners or grow one with an unrelated allocation capability.
impl<T, A: Allocator + Copy> Deref for SharedVec<T, A> {
    type Target = [T];
    fn deref(&self) -> &[T] { self.as_slice() }
}

impl<T, A: Allocator + Copy> DerefMut for SharedVec<T, A> {
    fn deref_mut(&mut self) -> &mut [T] { self.as_mut_slice() }
}

impl<T: fmt::Debug, A: Allocator + Copy> fmt::Debug for SharedVec<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { self.as_slice().fmt(f) }
}

impl<T, A: Allocator + Copy> Borrow<[T]> for SharedVec<T, A> {
    fn borrow(&self) -> &[T] { self.as_slice() }
}

impl<T: Hash, A: Allocator + Copy> Hash for SharedVec<T, A> {
    fn hash<H: Hasher>(&self, state: &mut H) { self.as_slice().hash(state); }
}

impl<T: PartialEq, A: Allocator + Copy> PartialEq for SharedVec<T, A> {
    fn eq(&self, other: &Self) -> bool { self.as_slice() == other.as_slice() }
}

impl<T: Eq, A: Allocator + Copy> Eq for SharedVec<T, A> {}

impl<'s, T, A: Allocator + Copy> IntoIterator for &'s SharedVec<T, A> {
    type Item = &'s T;
    type IntoIter = core::slice::Iter<'s, T>;
    fn into_iter(self) -> Self::IntoIter { self.iter() }
}

impl<T, A: Allocator + Copy> AsRef<[T]> for SharedVec<T, A> {
    fn as_ref(&self) -> &[T] { self.as_slice() }
}

impl<T: Clone, A: Allocator + Copy> Clone for SharedVec<T, A> {
    fn clone(&self) -> Self { Self::from_slice_in(self.as_slice(), self.owner) }
}

impl<T, A: Allocator + Copy> IntoIterator for SharedVec<T, A> {
    type Item = T;
    type IntoIter = Items<T, A>;

    fn into_iter(mut self) -> Self::IntoIter {
        self.reverse();
        Items(self)
    }
}

impl<'s, T, A: Allocator + Copy> IntoIterator for &'s mut SharedVec<T, A> {
    type Item = &'s mut T;
    type IntoIter = core::slice::IterMut<'s, T>;
    fn into_iter(self) -> Self::IntoIter { self.iter_mut() }
}
