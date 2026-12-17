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
pub(crate) struct Guarded<'a, T> {
    inner: LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>,
}

pub(crate) fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    let cleanup: for<'b> fn((T, Alloc<'b>)) = release::<T>;
    Guarded { inner: LinearGuard::new((value, alloc), cleanup) }
}

impl<'a, T> Deref for Guarded<'a, T> {
    type Target = (T, Alloc<'a>);

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl<T> DerefMut for Guarded<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

impl<T: fmt::Debug> fmt::Debug for Guarded<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.inner.0, f)
    }
}

// Keep the transferable grant until teardown on the receiving thread.
pub(crate) struct SharedGuarded<'a, T> {
    inner: LinearGuard<(T, SharedAlloc<'a>), for<'b> fn((T, SharedAlloc<'b>))>,
}

pub(crate) fn shared_guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: SharedAlloc<'a>,
) -> SharedGuarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, SharedAlloc<'_>)) {
        value.drop_with(alloc.local());
    }
    let cleanup: for<'b> fn((T, SharedAlloc<'b>)) = release::<T>;
    SharedGuarded { inner: LinearGuard::new((value, alloc), cleanup) }
}

impl<'a, T> Deref for SharedGuarded<'a, T> {
    type Target = (T, SharedAlloc<'a>);

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl<T> DerefMut for SharedGuarded<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

impl<T: fmt::Debug> fmt::Debug for SharedGuarded<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.inner.0, f)
    }
}

impl<'a, T> Guarded<'a, T> {
    pub(crate) fn dismiss(#[blaze::consumes] self) -> (T, Alloc<'a>) {
        LinearGuard::dismiss(self.inner)
    }
}

impl<T: PartialEq> PartialEq for Guarded<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.inner.0 == other.inner.0
    }
}

impl<T: Eq> Eq for Guarded<'_, T> {}

/// A scratch vector whose guard releases the allocation on every exit path.
pub(crate) struct Scratch<'a, T>(Guarded<'a, Vec<T>>);

impl<'a, T> Scratch<'a, T> {
    pub(crate) fn new() -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::new(), alloc))
    }

    pub(crate) fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::with_capacity(capacity.min(65_536)), alloc))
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

#[cfg(feature = "runtime")]
pub(crate) fn join_parts<'a>(parts: &[&str]) -> Guarded<'a, String> using alloc: Alloc<'a> {
    let mut out = guard(String::new(), alloc);
    for part in parts {
        out.0.push_str(part);
    }
    out
}
