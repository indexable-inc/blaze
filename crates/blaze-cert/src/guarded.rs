use core::fmt;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::String;
use blaze_own::{Alloc, DropWith, LinearGuard};

/// Owns a capability container and releases it with its original allocator on every exit.
pub struct Guarded<'a, T> {
    // The teardown callback accepts any allocator borrow so the guard stays covariant in 'a.
    inner: LinearGuard<Buffer<'a, T>, for<'b> fn(Buffer<'b, T>)>,
}

/// External callers can inspect the buffer but cannot separate it from its allocator.
pub struct Buffer<'a, T>(pub(crate) T, pub(crate) Alloc<'a>);

impl<'a> Guarded<'a, String> {
    /// Copy text into a certificate field and release it with the same allocator.
    pub fn from_str(text: &str) -> Self using alloc: Alloc<'a> {
        guard(String::from_str(text), alloc)
    }
}

impl<T> Deref for Buffer<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.0
    }
}

impl<'a, T> Deref for Guarded<'a, T> {
    type Target = Buffer<'a, T>;

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl<T> DerefMut for Guarded<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

impl<T: Deref> fmt::Debug for Guarded<'_, T>
where
    T::Target: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.0.deref(), f)
    }
}

pub(crate) fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] Buffer(value, alloc): Buffer<'_, T>) {
        value.drop_with(alloc);
    }
    let teardown: for<'b> fn(Buffer<'b, T>) = release::<T>;
    Guarded { inner: LinearGuard::new(Buffer(value, alloc), teardown) }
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

impl fmt::Write for Guarded<'_, String> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let Buffer(out, alloc) = &mut **self;
        fmt::Write::write_str(&mut Writer(out, *alloc), text)
    }
}

pub(crate) fn format_into(out: &mut String, args: fmt::Arguments<'_>) using alloc: Alloc<'_> {
    blaze_own::text::format_into(&mut Writer(out, alloc), args);
}

pub(crate) fn format_scratch<'a>(alloc: Alloc<'a>, args: fmt::Arguments<'_>) -> Guarded<'a, String> {
    let mut buffer = guard(String::new(), alloc);
    blaze_own::text::format_into(&mut buffer, args);
    buffer
}
