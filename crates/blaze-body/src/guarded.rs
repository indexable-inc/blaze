use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, Erased, LinearGuard};
use core::alloc::Allocator;
use core::ops::{Deref, DerefMut};

// The teardown callback accepts any allocator borrow so the guard stays covariant in 'a.
pub(crate) type Guarded<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

pub(crate) fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    LinearGuard::new((value, alloc), release::<T> as for<'b> fn((T, Alloc<'b>)))
}

// Owning API results can outlive the constructor's allocator borrow. Keep the
// allocator by value inside `LinearGuard` so the wrapper is non-linear (shielding
// public structs like `Body` and `BodyBuilder` from transitive linearity) with zero `unsafe`.
pub(crate) struct Owned<T: for<'a> DropWith<Alloc<'a>>, A: Allocator> {
    guard: LinearGuard<(T, A), fn((T, A))>,
}

impl<T: for<'a> DropWith<Alloc<'a>>, A: Allocator> Deref for Owned<T, A> {
    type Target = T;

    fn deref(&self) -> &Self::Target {
        &self.guard.0
    }
}

impl<T: for<'a> DropWith<Alloc<'a>>, A: Allocator> DerefMut for Owned<T, A> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.guard.0
    }
}

impl<T: for<'a> DropWith<Alloc<'a>>, A: Allocator> Owned<T, A> {
    pub(crate) fn allocator(&self) -> &A {
        &self.guard.1
    }
}

pub(crate) fn own<T: for<'a> DropWith<Alloc<'a>>, A: Allocator>(
    #[blaze::consumes] value: T,
    backing: A,
) -> Owned<T, A> {
    fn release<T: for<'a> DropWith<Alloc<'a>>, A: Allocator>(
        #[blaze::consumes] (value, backing): (T, A),
    ) {
        let erased = Erased::new(&backing);
        value.drop_with(erased.handle());
    }
    Owned { guard: LinearGuard::new((value, backing), release::<T, A> as fn((T, A))) }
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
