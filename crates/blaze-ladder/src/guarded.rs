//! Shared lifetime-covariant RAII guards and formatting helpers for `blaze_own::cap::*`
//! and `blaze_hash::cap::*` linear containers inside `blaze-ladder`.
#![allow(dead_code)]

use core::fmt;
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

// A teardown function pointer mentioning `T` would make owners invariant in the lifetimes of
// their elements. Wrapping in `ManuallyDrop` keeps both `T` and `'a` covariant while shielding
// enclosing structs from transitive linearity.
pub(crate) struct Covariant<'a, T: for<'b> DropWith<Alloc<'b>>>(ManuallyDrop<(T, Alloc<'a>)>);

impl<'a, T: for<'b> DropWith<Alloc<'b>>> Covariant<'a, T> {
    pub(crate) fn new(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Self {
        Self(ManuallyDrop::new((value, alloc)))
    }

    pub(crate) fn get(&self) -> &(T, Alloc<'a>) {
        &self.0
    }

    pub(crate) fn get_mut(&mut self) -> &mut (T, Alloc<'a>) {
        &mut self.0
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
