use blaze_own::{Alloc, DropWith};
use blaze_own::cap::Vec;

// Storing a fn(T) would make the borrows inside T invariant, even if the
// callback accepted every allocator lifetime. Keep only the owned pair.
pub(crate) struct Guarded<'a, T: DropWith<Alloc<'a>>> {
    pair: Option<(T, Alloc<'a>)>,
}

pub(crate) fn guard<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    Guarded { pair: Some((value, alloc)) }
}

impl<'a, T: DropWith<Alloc<'a>>> Drop for Guarded<'a, T> {
    fn drop(&mut self) {
        let (value, alloc) = blaze_own::take_option(&mut self.pair)
            .expect("guard holds its value until drop");
        value.drop_with(alloc);
    }
}

impl<'a, T: DropWith<Alloc<'a>>> core::ops::Deref for Guarded<'a, T> {
    type Target = (T, Alloc<'a>);

    fn deref(&self) -> &Self::Target {
        self.pair.as_ref().expect("guard holds its value until drop")
    }
}

impl<'a, T: DropWith<Alloc<'a>>> core::ops::DerefMut for Guarded<'a, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.pair.as_mut().expect("guard holds its value until drop")
    }
}

/// A completed column. Readers can borrow the slice and discard the result on any exit.
pub struct GuardedVec<'a, T>(Guarded<'a, Vec<T>>);

impl<'a, T> GuardedVec<'a, T> {
    pub(crate) fn new(inner: Guarded<'a, Vec<T>>) -> Self {
        Self(inner)
    }
}

impl<T> core::ops::Deref for GuardedVec<'_, T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.0.0.as_slice()
    }
}

impl<T> AsRef<[T]> for GuardedVec<'_, T> {
    fn as_ref(&self) -> &[T] {
        self
    }
}

impl<T: core::fmt::Debug> core::fmt::Debug for GuardedVec<'_, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(&self[..], f)
    }
}

impl<T: PartialEq> PartialEq for GuardedVec<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self[..] == other[..]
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
