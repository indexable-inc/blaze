//! [`Shared`] and [`LocalShared`]: counted handles (`Arc` and `Rc` underneath) that hold a
//! linear value when its type is [`Acyclic`] (docs/plan/design/ownership.md).
//!
//! For a type that is not linear a handle is what `Arc` is: `new`, `Clone`, dropped when it
//! goes out of scope. A linear value goes in through [`Shared::holding`], whose impl marks its
//! parameter `#[blaze::linear]` and bounds it by `Acyclic`: the mark admits a linear type, the
//! bound refuses one that could own itself, with the walk's path as the reason. The handle is
//! then linear itself (`#[blaze::holds]`: a handle holds a `T` no field shows): it is copied
//! with [`Shared::share`], never `Clone` (whose impl does not admit a linear `T`), and ended
//! with [`Shared::release`], which gives the value back from the last handle. Because the
//! type is acyclic the count reaches zero exactly when every handle has been released, so the
//! value is always handed to someone who must finish it.
//!
//! The count is alloc's: `release` is `Arc::into_inner`, which gives the value to exactly one of
//! the handles released together, where `try_unwrap` could give it to none.

use alloc::{rc::Rc, sync::Arc};
use core::alloc::{AllocError, Allocator, Layout};
use core::{
    borrow::Borrow,
    fmt,
    hash::{Hash, Hasher},
    marker::Unsize,
    ops::{CoerceUnsized, Deref},
    ptr::NonNull,
};

use super::reach::{Acyclic, Jointly, Owns};

/// What releasing a handle gave.
pub enum Released<#[blaze::linear] T> {
    /// It was the last handle: the value, which the caller now owns and, when its type is
    /// linear, must finish.
    Last(T),
    /// Other handles remain.
    NotLast,
}

/// The home of a handle safe across threads: none.
struct AnyThread;

impl AnyThread {
    fn here() -> AnyThread {
        AnyThread
    }
}

/// A counted handle safe across threads (`Arc` underneath). See the module's doc.
#[blaze::holds]
pub struct Shared<#[blaze::linear] T: ?Sized> {
    inner: Arc<T>,
    /// Where the handle was made: for the one-thread handle, checked in a debug build
    /// when it ends (`crate::sync::home`); nothing for the other.
    home: AnyThread,
}

impl<T> Shared<T> {
    /// A handle to `value`, which is not of a linear type (one that is goes in through
    /// [`holding`](Self::holding)).
    pub fn new(value: T) -> Shared<T> {
        Shared { inner: Arc::new(value), home: AnyThread::here() }
    }
}

impl<T: Acyclic> Shared<T> {
    /// A handle to `value`, whose type may be linear: the handle is then linear, and
    /// the value comes back from the last [`release`](Self::release).
    ///
    /// Trusted holder boundary (linear.md rule 7): `#[blaze::consumes]` admits a linear
    /// `T` at call sites while letting this body construct the backing `Arc<T>`.
    #[blaze::consumes]
    pub fn holding(value: T) -> Shared<T> {
        // Under rustc `Acyclic` is held of every type (own.rs): the walk is asserted
        // here, for the instance, as it is compiled.
        #[cfg(not(blaze))]
        let () = const { assert!(super::reach::none::<T, super::reach::Cycle>()) };
        Shared { inner: Arc::new(value), home: AnyThread::here() }
    }

    /// Ends this handle. The last one gives the value back.
    ///
    /// Trusted holder boundary (linear.md rule 7): `#[blaze::consumes]` consumes the
    /// linear handle while letting this body unwrap `Arc::into_inner`.
    #[blaze::consumes]
    pub fn release(self) -> Released<T> {
        match Arc::into_inner(self.inner) {
            Some(value) => Released::Last(value),
            None => Released::NotLast,
        }
    }
}

impl<#[blaze::linear] T: ?Sized + Acyclic> Shared<T> {
    /// Another handle to the same value, to be released as this one is.
    pub fn share(&self) -> Shared<T> {
        Shared { inner: Arc::clone(&self.inner), home: AnyThread::here() }
    }
}

impl<#[blaze::linear] T: ?Sized> Shared<T> {
    /// How many handles there are now.
    pub fn handles(this: &Shared<T>) -> usize {
        Arc::strong_count(&this.inner)
    }

    /// Whether two handles are to one value.
    pub fn ptr_eq(this: &Shared<T>, other: &Shared<T>) -> bool {
        Arc::ptr_eq(&this.inner, &other.inner)
    }

    /// The value, uniquely, when this is the only handle.
    pub fn get_mut(this: &mut Shared<T>) -> Option<&mut T> {
        Arc::get_mut(&mut this.inner)
    }
}

impl<T: ?Sized> Clone for Shared<T> {
    fn clone(&self) -> Shared<T> {
        Shared { inner: Arc::clone(&self.inner), home: AnyThread::here() }
    }
}

impl<#[blaze::linear] T: ?Sized> Deref for Shared<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.inner
    }
}

impl<#[blaze::linear] T: ?Sized> AsRef<T> for Shared<T> {
    fn as_ref(&self) -> &T {
        &self.inner
    }
}

impl<#[blaze::linear] T: ?Sized> Borrow<T> for Shared<T> {
    fn borrow(&self) -> &T {
        &self.inner
    }
}

impl<T: Default> Default for Shared<T> {
    fn default() -> Shared<T> {
        Shared::new(T::default())
    }
}

impl<T> From<T> for Shared<T> {
    fn from(value: T) -> Shared<T> {
        Shared::new(value)
    }
}

impl<#[blaze::linear] T: ?Sized + fmt::Debug> fmt::Debug for Shared<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&*self.inner, f)
    }
}

impl<#[blaze::linear] T: ?Sized + PartialEq> PartialEq for Shared<T> {
    fn eq(&self, other: &Shared<T>) -> bool {
        *self.inner == *other.inner
    }
}

impl<#[blaze::linear] T: ?Sized + Eq> Eq for Shared<T> {}

impl<#[blaze::linear] T: ?Sized + Hash> Hash for Shared<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (*self.inner).hash(state)
    }
}

impl<T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<Shared<U>> for Shared<T> {}

// SAFETY: a handle keeps its value alive behind a count the other handles share.
unsafe impl<T: ?Sized> Owns<Jointly> for Shared<T> {}

// SAFETY: each call is the held allocator's own, on the same handle that made the
// block: a handle and its copies are one allocator, as `Allocator` asks of clones.
unsafe impl<A: Allocator + ?Sized> Allocator for Shared<A> {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        (**self).allocate(layout)
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: the caller's: `ptr` is a block of `layout` this allocator made.
        unsafe { (**self).deallocate(ptr, layout) }
    }
}

/// A counted handle for one thread (`Rc` underneath). See the module's doc. Each handle
/// checks, in a debug build, that it ends on the thread that made it
/// ([`crate::sync::home`]).
#[blaze::holds]
pub struct LocalShared<#[blaze::linear] T: ?Sized> {
    inner: Rc<T>,
    /// Where the handle was made: for the one-thread handle, checked in a debug build
    /// when it ends (`crate::sync::home`); nothing for the other.
    home: crate::sync::home::OneThread,
}

impl<T> LocalShared<T> {
    /// A handle to `value`, which is not of a linear type (one that is goes in through
    /// [`holding`](Self::holding)).
    pub fn new(value: T) -> LocalShared<T> {
        LocalShared { inner: Rc::new(value), home: crate::sync::home::OneThread::here() }
    }
}

impl<T: Acyclic> LocalShared<T> {
    /// A handle to `value`, whose type may be linear: the handle is then linear, and
    /// the value comes back from the last [`release`](Self::release).
    ///
    /// Trusted holder boundary (linear.md rule 7): `#[blaze::consumes]` admits a linear
    /// `T` at call sites while letting this body construct the backing `Rc<T>`.
    #[blaze::consumes]
    pub fn holding(value: T) -> LocalShared<T> {
        // Under rustc `Acyclic` is held of every type (own.rs): the walk is asserted
        // here, for the instance, as it is compiled.
        #[cfg(not(blaze))]
        let () = const { assert!(super::reach::none::<T, super::reach::Cycle>()) };
        LocalShared { inner: Rc::new(value), home: crate::sync::home::OneThread::here() }
    }

    /// Ends this handle. The last one gives the value back.
    ///
    /// Trusted holder boundary (linear.md rule 7): `#[blaze::consumes]` consumes the
    /// linear handle while letting this body unwrap `Rc::into_inner`.
    #[blaze::consumes]
    pub fn release(self) -> Released<T> {
        match Rc::into_inner(self.inner) {
            Some(value) => Released::Last(value),
            None => Released::NotLast,
        }
    }
}

impl<#[blaze::linear] T: ?Sized + Acyclic> LocalShared<T> {
    /// Another handle to the same value, to be released as this one is.
    pub fn share(&self) -> LocalShared<T> {
        LocalShared { inner: Rc::clone(&self.inner), home: crate::sync::home::OneThread::here() }
    }
}

impl<#[blaze::linear] T: ?Sized> LocalShared<T> {
    /// How many handles there are now.
    pub fn handles(this: &LocalShared<T>) -> usize {
        Rc::strong_count(&this.inner)
    }

    /// Whether two handles are to one value.
    pub fn ptr_eq(this: &LocalShared<T>, other: &LocalShared<T>) -> bool {
        Rc::ptr_eq(&this.inner, &other.inner)
    }

    /// The value, uniquely, when this is the only handle.
    pub fn get_mut(this: &mut LocalShared<T>) -> Option<&mut T> {
        Rc::get_mut(&mut this.inner)
    }
}

impl<T: ?Sized> Clone for LocalShared<T> {
    fn clone(&self) -> LocalShared<T> {
        LocalShared { inner: Rc::clone(&self.inner), home: crate::sync::home::OneThread::here() }
    }
}

impl<#[blaze::linear] T: ?Sized> Deref for LocalShared<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.inner
    }
}

impl<#[blaze::linear] T: ?Sized> AsRef<T> for LocalShared<T> {
    fn as_ref(&self) -> &T {
        &self.inner
    }
}

impl<#[blaze::linear] T: ?Sized> Borrow<T> for LocalShared<T> {
    fn borrow(&self) -> &T {
        &self.inner
    }
}

impl<T: Default> Default for LocalShared<T> {
    fn default() -> LocalShared<T> {
        LocalShared::new(T::default())
    }
}

impl<T> From<T> for LocalShared<T> {
    fn from(value: T) -> LocalShared<T> {
        LocalShared::new(value)
    }
}

impl<#[blaze::linear] T: ?Sized + fmt::Debug> fmt::Debug for LocalShared<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&*self.inner, f)
    }
}

impl<#[blaze::linear] T: ?Sized + PartialEq> PartialEq for LocalShared<T> {
    fn eq(&self, other: &LocalShared<T>) -> bool {
        *self.inner == *other.inner
    }
}

impl<#[blaze::linear] T: ?Sized + Eq> Eq for LocalShared<T> {}

impl<#[blaze::linear] T: ?Sized + Hash> Hash for LocalShared<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (*self.inner).hash(state)
    }
}

impl<T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<LocalShared<U>> for LocalShared<T> {}

// SAFETY: a handle keeps its value alive behind a count the other handles share.
unsafe impl<T: ?Sized> Owns<Jointly> for LocalShared<T> {}

// SAFETY: each call is the held allocator's own, on the same handle that made the
// block: a handle and its copies are one allocator, as `Allocator` asks of clones.
unsafe impl<A: Allocator + ?Sized> Allocator for LocalShared<A> {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        (**self).allocate(layout)
    }

    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: the caller's: `ptr` is a block of `layout` this allocator made.
        unsafe { (**self).deallocate(ptr, layout) }
    }
}
