//! Shared lifetime-covariant RAII guards and formatting helpers for `blaze_own::cap::*`
//! and `blaze_hash::cap::*` linear containers inside `blaze-ladder`.

use core::borrow::Borrow;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::mem::ManuallyDrop;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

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

impl<T> Covariant<'_, Vec<T>> {
    /// Move elements in insertion order. The iterator owns the guard so an early
    /// exit drops the remaining elements and frees the buffer with its allocator.
    pub fn into_items(mut self) -> impl ExactSizeIterator<Item = T> {
        struct Items<'a, T>(Covariant<'a, Vec<T>>);

        impl<T> Iterator for Items<'_, T> {
            type Item = T;

            fn next(&mut self) -> Option<T> {
                self.0.pop()
            }

            fn size_hint(&self) -> (usize, Option<usize>) {
                let len = self.0.len();
                (len, Some(len))
            }
        }

        impl<T> ExactSizeIterator for Items<'_, T> {}

        self.reverse();
        Items(self)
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
