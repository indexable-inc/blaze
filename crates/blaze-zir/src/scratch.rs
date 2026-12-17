//! Scoped cleanup for capability storage that must survive a function return.
//! A typed Drop impl keeps borrowed elements covariant. A stored fn(T) would
//! also use T contravariantly and prevent shortening a borrow of parser data.
use core::fmt;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard, SharedAlloc};

// A stored fn((T, Alloc<'a>)) would make both borrows invariant. This zero-sized
// callback lets LinearGuard own the pair without preventing shorter parser borrows.
pub(crate) struct Release;

impl<A, T: DropWith<A>> FnOnce<((T, A),)> for Release {
    type Output = ();

    extern "rust-call" fn call_once(self, #[blaze::consumes] args: ((T, A),)) {
        let ((value, alloc),) = args;
        value.drop_with(alloc);
    }
}

/// A capability-backed result released through its original allocator on drop.
pub struct Scoped<T: DropWith<A>, A, const MUT: bool = true> {
    inner: LinearGuard<(T, A), Release>,
}

pub type Guarded<'a, T, const MUT: bool = true> = Scoped<T, Alloc<'a>, MUT>;
pub(crate) type Storage<'a, T> = LinearGuard<(T, Alloc<'a>), Release>;

pub(crate) fn storage<A, T: DropWith<A>>(
    #[blaze::consumes] value: T, alloc: A,
) -> LinearGuard<(T, A), Release> {
    LinearGuard::new((value, alloc), Release)
}

pub(crate) fn guard<A, T: DropWith<A>>(#[blaze::consumes] value: T, alloc: A) -> Scoped<T, A> {
    Scoped { inner: storage(value, alloc) }
}

/// Keep the original prefix on both failure and unwind.
pub(crate) fn try_append<E>(
    out: &mut String, append: impl FnOnce(&mut String) -> Result<(), E>,
) -> Result<(), E> {
    let prefix = out.len();
    let mut rollback = LinearGuard::new(out, move |buf: &mut String| buf.truncate(prefix));
    append(&mut **rollback)?;
    LinearGuard::dismiss(rollback);
    Ok(())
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
    pub(crate) fn freeze(#[blaze::consumes] self) -> crate::Guarded<'a, T> {
        Scoped { inner: self.inner }
    }
}

impl<T: DropWith<A>, A, const MUT: bool> Scoped<T, A, MUT> {
    pub(crate) fn value_mut(&mut self) -> &mut T {
        self.value.as_mut().expect("guard holds its value until drop")
    }
}

impl<'a, T: DropWith<Alloc<'a>>, const MUT: bool> Drop for Guarded<'a, T, MUT> {
    fn drop(&mut self) {
        blaze_own::take_option(&mut self.value).drop_with(self.alloc);
    }
}

impl<T: DropWith<A>, A, const MUT: bool> Deref for Scoped<T, A, MUT> {
    type Target = T;

    fn deref(&self) -> &T {
        self.value.as_ref().expect("guard holds its value until drop")
    }
}

impl<T: DropWith<A>, A: Copy> Scoped<T, A> {
    pub(crate) fn into_inner(#[blaze::consumes] self) -> T {
        LinearGuard::dismiss(self.inner).0
    }
}

impl<T: DropWith<A>, A> DerefMut for Scoped<T, A> {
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
