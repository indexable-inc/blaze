//! Scoped cleanup for capability storage that must survive a function return.
use core::fmt;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard, SharedAlloc};

// A stored fn((T, Alloc<'a>)) would make both borrows invariant. This zero-sized
// callback lets LinearGuard own the pair without preventing shorter parser borrows.
struct Release;

impl<'a, T: DropWith<Alloc<'a>>> FnOnce<((T, Alloc<'a>),)> for Release {
    type Output = ();

    extern "rust-call" fn call_once(self, #[blaze::consumes] args: ((T, Alloc<'a>),)) {
        let ((value, alloc),) = args;
        value.drop_with(alloc);
    }
}

/// A capability-backed result released through its original allocator on drop.
pub struct Guarded<'a, T: DropWith<Alloc<'a>>, const MUT: bool = true> {
    inner: LinearGuard<(T, Alloc<'a>), Release>,
}

pub(crate) fn guard<'a, T: DropWith<Alloc<'a>>>(
    #[blaze::consumes] value: T, alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    Guarded { inner: LinearGuard::new((value, alloc), Release) }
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
        self.inner.1
    }

    // Never expose a mutable container independently of its teardown allocator.
    pub(crate) fn freeze(#[blaze::consumes] self) -> crate::Guarded<'a, T> {
        Guarded { inner: self.inner }
    }
}

impl<'a, T: DropWith<Alloc<'a>>, const MUT: bool> Guarded<'a, T, MUT> {
    pub(crate) fn value_mut(&mut self) -> &mut T {
        &mut self.inner.0
    }
}

impl<'a, T: DropWith<Alloc<'a>>, const MUT: bool> Deref for Guarded<'a, T, MUT> {
    type Target = T;

    fn deref(&self) -> &T {
        &self.inner.0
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
        with alloc = self.alloc() {
            self.push_str(text);
        }
        Ok(())
    }
}

/// A worker buffer. Only the shared grant crosses threads, and every operation
/// that allocates or frees storage derives its local grant from that same grant.
pub(crate) struct SharedVec<'a, T> {
    value: Vec<T>,
    alloc: SharedAlloc<'a>,
}

impl<'a, T: Copy> SharedVec<'a, T> {
    pub(crate) fn copy_from(slice: &[T], shared: SharedAlloc<'a>) -> Self {
        with alloc = shared.local() {
            Self { value: Vec::from_slice(slice), alloc: shared }
        }
    }

    pub(crate) fn push(&mut self, value: T) {
        with alloc = self.alloc.local() {
            self.value.push(value);
        }
    }

    pub(crate) fn into_local(#[blaze::consumes] mut self) -> Guarded<'a, Vec<T>> {
        guard(blaze_own::replace_linear(&mut self.value, Vec::new()), self.alloc.local())
    }
}

impl<T> Drop for SharedVec<'_, T> {
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.value, Vec::new()).drop_with(self.alloc.local());
    }
}
