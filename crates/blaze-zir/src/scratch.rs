//! Scoped cleanup for capability storage that must survive a function return.
//! A typed Drop impl keeps borrowed elements covariant. A stored fn(T) would
//! also use T contravariantly and prevent shortening a borrow of parser data.
use core::fmt;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith};

pub struct Guarded<'a, T: DropWith<Alloc<'a>>> {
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

impl<'a, T: DropWith<Alloc<'a>>> Guarded<'a, T> {
    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }
}

impl<'a, T: DropWith<Alloc<'a>>> Drop for Guarded<'a, T> {
    fn drop(&mut self) {
        blaze_own::take_option(&mut self.value).drop_with(self.alloc);
    }
}

impl<'a, T: DropWith<Alloc<'a>>> Deref for Guarded<'a, T> {
    type Target = T;

    fn deref(&self) -> &T {
        self.value.as_ref().expect("guard holds its value until drop")
    }
}

impl<'a, T: DropWith<Alloc<'a>>> DerefMut for Guarded<'a, T> {
    fn deref_mut(&mut self) -> &mut T {
        self.value.as_mut().expect("guard holds its value until drop")
    }
}

impl<T: fmt::Debug> fmt::Debug for Guarded<'_, Vec<T>> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

impl fmt::Debug for Guarded<'_, String> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Write for Guarded<'_, String> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        with alloc = self.alloc {
            self.push_str(text);
        }
        Ok(())
    }
}
