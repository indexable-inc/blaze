use core::fmt;

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

/// Owns a capability container and releases it with its original allocator on every exit.
pub struct Guarded<'a, T> {
    // The teardown callback accepts any allocator borrow so the guard stays covariant in 'a.
    inner: LinearGuard<Buffer<'a, T>, for<'b> fn(Buffer<'b, T>)>,
}

struct Buffer<'a, T>(T, Alloc<'a>);

impl<'a, T> Guarded<'a, T> {
    pub fn get(&self) -> &T {
        &self.inner.0
    }

    // External callers could swap buffers while leaving their allocators in place.
    pub(crate) fn get_mut(&mut self) -> &mut T {
        &mut self.inner.0
    }

    pub(crate) fn allocator(&self) -> Alloc<'a> {
        self.inner.1
    }

    pub(crate) fn parts_mut(&mut self) -> (&mut T, Alloc<'a>) {
        let Buffer(value, alloc) = &mut *self.inner;
        (value, *alloc)
    }
}

impl<'a> Guarded<'a, String> {
    /// Copy text into a certificate field and release it with the same allocator.
    pub fn from_str(text: &str) -> Self using alloc: Alloc<'a> {
        guard(String::from_str(text), alloc)
    }

    pub fn as_str(&self) -> &str {
        self.get().as_str()
    }

    pub fn len(&self) -> usize {
        self.as_str().len()
    }

    pub fn is_empty(&self) -> bool {
        self.as_str().is_empty()
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.as_str().as_bytes()
    }

    pub fn contains(&self, text: &str) -> bool {
        self.as_str().contains(text)
    }

    pub fn starts_with(&self, prefix: &str) -> bool {
        self.as_str().starts_with(prefix)
    }

    pub fn ends_with(&self, suffix: &str) -> bool {
        self.as_str().ends_with(suffix)
    }
}

impl<T> Guarded<'_, Vec<T>> {
    pub(crate) fn push(&mut self, #[blaze::consumes] value: T) {
        let (values, owner) = self.parts_mut();
        with alloc = owner {
            values.push(value);
        }
    }

    pub fn as_slice(&self) -> &[T] {
        self.get().as_slice()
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
}

// Translation validation inspects individual bitvector counterexamples by index.
impl<'a> core::ops::Index<usize> for Guarded<'a, Vec<(Guarded<'a, String>, u8, u64)>> {
    type Output = (Guarded<'a, String>, u8, u64);

    fn index(&self, index: usize) -> &Self::Output {
        core::ops::Index::index(self.as_slice(), index)
    }
}

impl<T> fmt::Debug for Guarded<'_, T>
where
    T: core::ops::Deref,
    T::Target: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(core::ops::Deref::deref(self.get()), f)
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
        let (out, alloc) = self.parts_mut();
        fmt::Write::write_str(&mut Writer(out, alloc), text)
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
