use core::ops::{Deref, DerefMut};

use blaze_own::{Alloc, DropWith, LinearGuard};

// Keep the allocator lifetime covariant and the teardown callback out of caller signatures.
type Cleanup<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

pub(crate) struct Guarded<'a, T> {
    inner: Cleanup<'a, T>,
}

impl<'a, T> Deref for Guarded<'a, T> {
    type Target = (T, Alloc<'a>);

    fn deref(&self) -> &Self::Target {
        Deref::deref(&self.inner)
    }
}

impl<'a, T> DerefMut for Guarded<'a, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        DerefMut::deref_mut(&mut self.inner)
    }
}

pub(crate) fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    let release_fn: for<'b> fn((T, Alloc<'b>)) = release::<T>;
    Guarded { inner: LinearGuard::new((value, alloc), release_fn) }
}
