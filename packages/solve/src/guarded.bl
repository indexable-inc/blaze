use blaze_own::{Alloc, DropWith, LinearGuard};

// Keep the allocator lifetime covariant and the teardown callback out of caller signatures.
pub(crate) type Guarded<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

pub(crate) fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    let release_fn: for<'b> fn((T, Alloc<'b>)) = release::<T>;
    LinearGuard::new((value, alloc), release_fn)
}
