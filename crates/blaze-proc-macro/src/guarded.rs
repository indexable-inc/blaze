//! Shared lifetime-covariant, `#![forbid(unsafe_code)]` RAII guards and formatting helpers for
//! `blaze_own::cap::*` linear containers inside `blaze-proc-macro`.
#![forbid(unsafe_code)]

use core::fmt;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard, SharedAlloc};

// Accept any allocator borrow in the teardown callback so the guard stays covariant in `'a`,
// and hide the higher-ranked function pointer behind a nominal struct so generic callers never
// instantiate `for<'b> fn(...)` directly.
type Cleanup<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;
type SharedCleanup<'a, T> = LinearGuard<(T, SharedAlloc<'a>), for<'b> fn((T, SharedAlloc<'b>))>;

pub(crate) struct Guarded<'a, T> {
    inner: Cleanup<'a, T>,
}

impl<'a, T> Guarded<'a, T> {
    pub(crate) fn dismiss(#[blaze::consumes] self) -> (T, Alloc<'a>) {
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

impl<T: PartialEq> PartialEq for Guarded<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.inner.0 == other.inner.0
    }
}

impl<T: Eq> Eq for Guarded<'_, T> {}

/// A guard that can travel with a collection allocated from a shared heap.
pub(crate) struct SharedGuarded<'a, T> {
    inner: SharedCleanup<'a, T>,
}

impl<'a, T> Deref for SharedGuarded<'a, T> {
    type Target = (T, SharedAlloc<'a>);

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl<'a, T> DerefMut for SharedGuarded<'a, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

impl<T: fmt::Debug> fmt::Debug for SharedGuarded<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.inner.0, f)
    }
}

pub(crate) fn shared_guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: SharedAlloc<'a>,
) -> SharedGuarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(
        #[blaze::consumes] (value, alloc): (T, SharedAlloc<'_>),
    ) {
        value.drop_with(alloc.local());
    }
    SharedGuarded {
        inner: LinearGuard::new((value, alloc), release::<T> as for<'b> fn((T, SharedAlloc<'b>))),
    }
}

pub(crate) fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    Guarded { inner: LinearGuard::new((value, alloc), release::<T> as for<'b> fn((T, Alloc<'b>))) }
}

/// A scratch vector whose guard releases the allocation on every exit path.
pub(crate) struct Scratch<'a, T>(Guarded<'a, Vec<T>>);

impl<'a, T> Scratch<'a, T> {
    pub(crate) fn new() -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::new(), alloc))
    }

    pub(crate) fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::with_capacity(capacity), alloc))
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

struct Writer<'s, 'a>(&'s mut String, Alloc<'a>);

impl fmt::Write for Writer<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        with alloc = self.1 {
            self.0.push_str(text);
        }
        Ok(())
    }
}

pub(crate) fn format_into(out: &mut String, args: fmt::Arguments<'_>) using alloc: Alloc<'_> {
    blaze_own::text::format_into(&mut Writer(out, alloc), args);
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
    let mut kept = 0;
    for read in 0..values.len() {
        let value = values[read];
        if kept == 0 || values[kept - 1] != value {
            values[kept] = value;
            kept += 1;
        }
    }
    values.truncate(kept);
}
