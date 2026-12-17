use blaze_own::{Alloc, DropWith};
use blaze_own::cap::Vec;
use core::mem::ManuallyDrop;
use crate::error::{StreamError, Table};

// Storing a fn(T) would make the borrows inside T invariant, even if the
// callback accepted every allocator lifetime. Keep only the owned pair.
pub(crate) struct Guarded<'a, T: DropWith<Alloc<'a>>> {
    pair: ManuallyDrop<(T, Alloc<'a>)>,
}

pub(crate) fn guard<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    Guarded { pair: ManuallyDrop::new((value, alloc)) }
}

impl<'a, T: DropWith<Alloc<'a>>> Drop for Guarded<'a, T> {
    fn drop(&mut self) {
        // SAFETY: guard initializes the private pair and only lends it until
        // this sole take. ManuallyDrop prevents a second drop on unwind.
        let (value, alloc) = unsafe { ManuallyDrop::take(&mut self.pair) };
        value.drop_with(alloc);
    }
}

impl<'a, T: DropWith<Alloc<'a>>> core::ops::Deref for Guarded<'a, T> {
    type Target = (T, Alloc<'a>);

    fn deref(&self) -> &Self::Target {
        &self.pair
    }
}

impl<'a, T: DropWith<Alloc<'a>>> core::ops::DerefMut for Guarded<'a, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.pair
    }
}

/// An owned column released through its original capability on every exit.
/// Slice access keeps callers from reallocating it through a different capability.
pub struct GuardedVec<'a, T>(Guarded<'a, Vec<T>>);

impl<'a, T> GuardedVec<'a, T> {
    /// Start a column whose storage lasts until this guard is dropped.
    pub fn empty() -> Self using alloc: Alloc<'a> {
        Self::new(guard(Vec::new(), alloc))
    }

    pub fn as_slice(&self) -> &[T] {
        self.0.0.as_slice()
    }

    pub fn push(&mut self, #[blaze::consumes] value: T) {
        with alloc = self.0.1 {
            self.0.0.push(value);
        }
    }

    pub fn truncate(&mut self, len: usize) {
        self.0.0.truncate(len);
    }

    pub(crate) fn try_reserve(&mut self, additional: usize, table: Table) -> Result<(), StreamError> {
        crate::limit::check_table::<T>(self.len(), additional, table)?;
        with alloc = self.0.1 {
            self.0.0.try_reserve(additional).map_err(|_| StreamError::TooLarge { table })
        }
    }

    pub(crate) fn new(inner: Guarded<'a, Vec<T>>) -> Self {
        Self(inner)
    }
}

impl<T> core::ops::Deref for GuardedVec<'_, T> {
    type Target = [T];

    fn deref(&self) -> &Self::Target {
        &self.0.0
    }
}

impl<T> core::ops::DerefMut for GuardedVec<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0.0
    }
}

impl GuardedVec<'_, u8> {
    pub fn extend_from_slice(&mut self, bytes: &[u8]) {
        with alloc = self.0.1 {
            self.0.0.extend_from_slice(bytes);
        }
    }
}

impl<'a, T: Clone> Clone for GuardedVec<'a, T> {
    fn clone(&self) -> Self {
        with alloc = self.0.1 {
            Self::new(guard(Vec::from_slice(self.as_slice()), self.0.1))
        }
    }
}

impl<T> AsRef<[T]> for GuardedVec<'_, T> {
    fn as_ref(&self) -> &[T] {
        self
    }
}

impl<T: core::fmt::Debug> core::fmt::Debug for GuardedVec<'_, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T: PartialEq> PartialEq for GuardedVec<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for GuardedVec<'_, T> {}

#[cfg(test)]
#[test]
fn guard_can_shorten_both_lifetimes_and_release_storage() {
    use blaze_own::{Erased, testing::{Counting, heap}};

    // Test the guard independently of the element variance of cap::Vec.
    #[blaze::linear]
    struct Column<'a> {
        name: &'a str,
        bytes: Vec<u8>,
    }

    impl DropWith<Alloc<'_>> for Column<'_> {
        #[blaze::consumes]
        fn drop_with(self, alloc: Alloc<'_>) {
            self.bytes.drop_with(alloc);
        }
    }

    fn shorten<'short, 'long: 'short>(
        column: Guarded<'long, Column<'static>>,
        _: &'short str,
    ) -> Guarded<'short, Column<'short>> {
        column
    }

    let counting = Counting::new(heap().alloc());
    let storage = Erased::new(&counting);
    let column = with alloc = storage.handle() {
        guard(Column { name: "name", bytes: Vec::<u8>::from_slice(b"name") }, storage.handle())
    };
    let bytes = *b"name";
    let name = core::str::from_utf8(&bytes).expect("ASCII");
    let borrowed = shorten(column, name);
    assert_eq!(borrowed.0.name, name);
    assert_eq!(borrowed.0.bytes.as_slice(), name.as_bytes());
    drop(borrowed);
    counting.assert_empty();
}
