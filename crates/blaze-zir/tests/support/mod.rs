//! Keep test allocations tied to their original grant through assertions and unwinding.

use blaze_own::{Alloc, DropWith, LinearGuard};

pub fn guarded<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T, alloc: Alloc<'a>,
) -> LinearGuard<T, impl FnOnce(T)> {
    LinearGuard::new(value, move |value: T| value.drop_with(alloc))
}
