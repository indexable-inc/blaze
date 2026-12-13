use core::mem::ManuallyDrop;
use core::ops::Deref;

use blaze_own::{Alloc, DropWith, LinearGuard};

// Accept any allocator lifetime in the teardown callback so the guard stays covariant in 'a.
type Cleanup<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

pub(crate) struct Guarded<'a, T>(Cleanup<'a, T>);

impl<'a, T> Guarded<'a, T> {
    pub(crate) fn get(&self) -> &(T, Alloc<'a>) {
        &self.0
    }

    pub(crate) fn get_mut(#[blaze::consumes] &mut self) -> &mut (T, Alloc<'a>) {
        &mut self.0
    }

    pub(crate) fn dismiss(#[blaze::consumes] self) -> (T, Alloc<'a>) {
        LinearGuard::dismiss(self.0)
    }
}

// Capability strings and vectors expose formatting on str and [T] respectively.
impl<T: Deref> core::fmt::Debug for Guarded<'_, T>
where
    T::Target: core::fmt::Debug,
{
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.get().0.deref(), f)
    }
}

impl core::fmt::Display for Guarded<'_, blaze_own::cap::String> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.as_str())
    }
}

impl<T> Extend<T> for Guarded<'_, blaze_own::cap::Vec<T>> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        let (items, alloc) = self.get_mut();
        with alloc = *alloc { items.extend_from_iter(iter); }
    }
}

impl<T> Guarded<'_, blaze_own::cap::Vec<T>> {
    pub(crate) fn as_slice(&self) -> &[T] {
        self.get().0.as_slice()
    }

    pub(crate) fn as_mut_slice(&mut self) -> &mut [T] {
        self.get_mut().0.as_mut_slice()
    }
}

impl Guarded<'_, blaze_own::cap::String> {
    pub(crate) fn as_str(&self) -> &str {
        self.get().0.as_str()
    }
}

pub(crate) fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    let cleanup: for<'b> fn((T, Alloc<'b>)) = release::<T>;
    Guarded(LinearGuard::new((value, alloc), cleanup))
}

#[cfg(unix)]
pub(crate) fn write_fmt(text: &mut blaze_own::cap::String, args: core::fmt::Arguments<'_>) using alloc: Alloc<'_> {
    struct Writer<'a, 'b> {
        text: &'a mut blaze_own::cap::String,
        alloc: Alloc<'b>,
    }

    impl core::fmt::Write for Writer<'_, '_> {
        fn write_str(&mut self, text: &str) -> core::fmt::Result {
            with alloc = self.alloc { self.text.push_str(text); }
            Ok(())
        }
    }

    // Writer never refuses a string. Surface a broken Display implementation
    // in the diagnostic itself instead of unwinding the viewer.
    if core::fmt::write(&mut Writer { text, alloc }, args).is_err() {
        text.push_str("<formatting failed>");
    }
}

#[cfg(unix)]
pub(crate) fn format<'a>(alloc: Alloc<'a>, args: core::fmt::Arguments<'_>) -> Guarded<'a, blaze_own::cap::String> {
    let mut text = guard(blaze_own::cap::String::new(), alloc);
    with alloc = alloc { write_fmt(&mut text.get_mut().0, args); }
    text
}

// A teardown function pointer mentioning T would make owners invariant in the
// lifetimes of their elements. Wrapping in ManuallyDrop keeps both T and 'a
// covariant while shielding enclosing structs from transitive linearity.
pub(crate) struct Covariant<'a, T: for<'b> DropWith<Alloc<'b>>>(ManuallyDrop<(T, Alloc<'a>)>);

impl<'a, T: for<'b> DropWith<Alloc<'b>>> Covariant<'a, T> {
    pub(crate) fn new(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Self {
        Self(ManuallyDrop::new((value, alloc)))
    }

    pub(crate) fn get(&self) -> &(T, Alloc<'a>) {
        &self.0
    }

    pub(crate) fn get_mut(#[blaze::consumes] &mut self) -> &mut (T, Alloc<'a>) {
        &mut self.0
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

