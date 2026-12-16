//! Scoped cleanup for capability storage that must survive a function return.
//! A typed Drop impl keeps borrowed elements covariant. A stored fn(T) would
//! also use T contravariantly and prevent shortening a borrow of parser data.
use core::fmt;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith};

/// A capability-backed result released through its original allocator on drop.
pub struct Guarded<'a, T: DropWith<Alloc<'a>>, const MUT: bool = true> {
    value: Option<T>,
    alloc: Alloc<'a>,
}

pub(crate) fn guard<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T, alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    Guarded { value: Some(value), alloc }
}

pub(crate) fn vector<T>(alloc: Alloc<'_>) -> Guarded<'_, Vec<T>> {
    guard(Vec::<T>::new(), alloc)
}

pub(crate) fn string(alloc: Alloc<'_>) -> Guarded<'_, String> {
    guard(String::new(), alloc)
}

impl<'a> Guarded<'a, String, false> {
    /// Copy text and release its buffer through the same capability on drop.
    pub fn from_str(text: &str) -> Self using alloc: Alloc<'a> {
        guard(String::from_str(text), alloc).freeze()
    }
}

impl<T: Copy> Guarded<'_, Vec<T>, false> {
    /// Edit elements in place without exposing the buffer or its allocation capability.
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.value_mut().as_mut_slice()
    }
}

impl<'a, T: DropWith<Alloc<'a>>> Guarded<'a, T, true> {
    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    // Never expose a mutable container independently of its teardown allocator.
    pub(crate) fn freeze(#[blaze::consumes] mut self) -> crate::Guarded<'a, T> {
        Guarded { value: blaze_own::take_option(&mut self.value), alloc: self.alloc }
    }
}

impl<'a, T: DropWith<Alloc<'a>>, const MUT: bool> Guarded<'a, T, MUT> {
    pub(crate) fn value_mut(&mut self) -> &mut T {
        self.value.as_mut().expect("guard holds its value until drop")
    }
}

impl<'a, T: DropWith<Alloc<'a>>, const MUT: bool> Drop for Guarded<'a, T, MUT> {
    fn drop(&mut self) {
        blaze_own::take_option(&mut self.value).drop_with(self.alloc);
    }
}

impl<'a, T: DropWith<Alloc<'a>>, const MUT: bool> Deref for Guarded<'a, T, MUT> {
    type Target = T;

    fn deref(&self) -> &T {
        self.value.as_ref().expect("guard holds its value until drop")
    }
}

impl<'a, T: DropWith<Alloc<'a>>> DerefMut for Guarded<'a, T, true> {
    fn deref_mut(&mut self) -> &mut T {
        self.value_mut()
    }
}

impl<T: fmt::Debug, const MUT: bool> fmt::Debug for Guarded<'_, Vec<T>, MUT> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

impl<const MUT: bool> fmt::Debug for Guarded<'_, String, MUT> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Write for Guarded<'_, String, true> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        with alloc = self.alloc {
            self.push_str(text);
        }
        Ok(())
    }
}
