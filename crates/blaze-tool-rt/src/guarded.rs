//! Shared lifetime-covariant, `#![forbid(unsafe_code)]` RAII guards and formatting helpers for
//! `blaze_own::cap::*` and `blaze_hash::cap::*` linear containers across `blaze-cli` and sibling
//! tool binaries.

use core::fmt;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

// Accept any allocator borrow in the teardown callback so the guard stays covariant in `'a`,
// and hide the higher-ranked function pointer behind a nominal struct so generic callers never
// instantiate `for<'b> fn(...)` directly.
type Cleanup<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

pub struct Guarded<'a, T> {
    inner: Cleanup<'a, T>,
}

impl<'a, T> Guarded<'a, T> {
    pub fn dismiss(#[blaze::consumes] self) -> (T, Alloc<'a>) {
        LinearGuard::dismiss(self.inner)
    }
}

impl<'a, T> Deref for Guarded<'a, T> {
    type Target = (T, Alloc<'a>);

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl<'a, T> DerefMut for Guarded<'a, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

impl<T: fmt::Debug> fmt::Debug for Guarded<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.inner.0, f)
    }
}

impl<T: fmt::Display> fmt::Display for Guarded<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.inner.0, f)
    }
}

impl<T: PartialEq> PartialEq for Guarded<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.inner.0 == other.inner.0
    }
}

impl<T: Eq> Eq for Guarded<'_, T> {}

impl<T: PartialOrd> PartialOrd for Guarded<'_, T> {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        self.0.partial_cmp(&other.0)
    }
}

impl<T: Ord> Ord for Guarded<'_, T> {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.0.cmp(&other.0)
    }
}

impl Guarded<'_, String> {
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl fmt::Write for Guarded<'_, String> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        with alloc = self.1 {
            self.0.push_str(text);
        }
        Ok(())
    }
}

impl AsRef<str> for Guarded<'_, String> {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl core::borrow::Borrow<str> for Guarded<'_, String> {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

pub fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    let cleanup: for<'b> fn((T, Alloc<'b>)) = release::<T>;
    Guarded { inner: LinearGuard::new((value, alloc), cleanup) }
}

/// A scratch vector whose guard releases the allocation on every exit path.
pub struct Scratch<'a, T>(Guarded<'a, Vec<T>>);

impl<'a, T> Scratch<'a, T> {
    pub fn new() -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::new(), alloc))
    }

    /// Bound the initial reservation. Longer inputs grow the vector as items arrive.
    pub fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::with_capacity(capacity.min(1024)), alloc))
    }

    pub fn into_inner(self) -> Guarded<'a, Vec<T>> {
        self.0
    }
}

impl<T> Deref for Scratch<'_, T> {
    type Target = Vec<T>;

    fn deref(&self) -> &Self::Target {
        &self.0.0
    }
}

impl<T> DerefMut for Scratch<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0.0
    }
}

impl<T: fmt::Debug> fmt::Debug for Scratch<'_, T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), formatter)
    }
}

impl<T: PartialEq> PartialEq for Scratch<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for Scratch<'_, T> {}

/// Keeps the vector guarded even when a consumer stops before the last item.
pub struct ScratchIntoIter<'a, T>(Scratch<'a, T>);

impl<'a, T> IntoIterator for Scratch<'a, T> {
    type Item = T;
    type IntoIter = ScratchIntoIter<'a, T>;

    fn into_iter(mut self) -> Self::IntoIter {
        // Reverse once so each ordered move is an O(1) pop.
        self.as_mut_slice().reverse();
        ScratchIntoIter(self)
    }
}

impl<T> Iterator for ScratchIntoIter<'_, T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.0.pop()
    }
}

pub fn format_into(out: &mut String, args: fmt::Arguments<'_>) using alloc: Alloc<'_> {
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

pub fn format_scratch<'a>(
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
pub fn dedup_sorted<T: Copy + PartialEq>(values: &mut Vec<T>) {
    dedup_sorted_by_key(values, |value| *value);
}

/// Keep the first row of each run of equal keys. Skip writes until the first duplicate.
pub fn dedup_sorted_by_key<T, K: PartialEq>(rows: &mut Vec<T>, key: impl Fn(&T) -> K) {
    if rows.is_empty() {
        return;
    }
    let mut kept = 1;
    for read in 1..rows.len() {
        let slice = rows.as_slice();
        let Some((previous, current)) = slice.get(kept - 1).zip(slice.get(read)) else {
            return;
        };
        if key(previous) != key(current) {
            if read != kept {
                rows.swap(kept, read);
            }
            kept += 1;
        }
    }
    rows.truncate(kept);
}
