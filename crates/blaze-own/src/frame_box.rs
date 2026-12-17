//! [`FrameBox`]: a value in an arena that owns its drop and frees nothing (`UNMANAGED-RULES`
//! section 2: "`Box<T>`" whose `T` needs drop). [`Arena::put`] lends a `&'a mut T` and refuses
//! at compile time a `T` that needs drop, as the arena never runs a destructor; a value whose
//! drop matters (it holds a file, a count, a collection of such values) goes here instead:
//! dropping the box drops the value in place, and the bytes are the arena's, reclaimed in bulk.
//!
//! **Size.** One pointer: 8 bytes for a sized `T`, 16 for a slice (`FrameBox<'a, [T]>`, the
//! pointer and the length) or a trait object (`FrameBox<'a, dyn Trait>`, the pointer and the
//! vtable). `Option<FrameBox>` is the same (the pointer is non-null). A `FrameBox<'a, [T; N]>`
//! or `FrameBox<'a, T>` becomes `FrameBox<'a, [T]>` or `FrameBox<'a, dyn Trait>` by the usual
//! unsizing coercion, as `Box` does.
//!
//! **Lifetime.** Invariant in `'a` (the arena borrow, `Arena`'s point 4), covariant in `T`
//! as `Box` is. The box never outlives the arena; the arena's bytes outlive every box.

use core::{
    borrow::{Borrow, BorrowMut},
    fmt,
    marker::{PhantomData, Unsize},
    mem::ManuallyDrop,
    ops::{CoerceUnsized, Deref, DerefMut},
    ptr::{self, NonNull},
};

use crate::{brand::Arena, error::AllocFailure, vec::Refused};
#[cfg(test)]
use crate::indexed_vec::{FrameVecIdx, LenIdx};

/// A `T` in the arena borrowed for `'a`, owned: its drop runs `T`'s destructor in place and
/// frees nothing.
///
/// Invariant: `ptr` points at an initialized `T` in a block of the arena (or, for a zero-sized
/// `T` or an empty slice, a dangling aligned address), live for `'a`, owned by this box alone.
pub struct FrameBox<'a, T: ?Sized> {
    ptr: NonNull<T>,
    /// Invariant in `'a`, as blaze-own's `Brand`: the box never outlives the arena borrow.
    _brand: PhantomData<fn(&'a ()) -> &'a ()>,
    /// Owns a `T`, for dropck.
    _owns: PhantomData<T>,
}

// SAFETY: the box owns its `T` alone and holds no allocator: as `Box<T>`.
unsafe impl<T: ?Sized + Send> Send for FrameBox<'_, T> {}
// SAFETY: `&FrameBox<T>` hands out only `&T`.
unsafe impl<T: ?Sized + Sync> Sync for FrameBox<'_, T> {}

impl<'a, T: ?Sized + Unsize<U>, U: ?Sized> CoerceUnsized<FrameBox<'a, U>> for FrameBox<'a, T> {}

// `T: 'a`: the arena lends `&'a mut T` (`Arena::try_place`), which is well-formed only when
// the value outlives the borrow; the struct itself does not require it.
impl<'a, T: 'a> FrameBox<'a, T> {
    /// `value` moved into the arena, owned; a refusing arena panics naming it.
    #[inline]
    #[track_caller]
    pub fn new_in(arena: &Arena<'a>, value: T) -> FrameBox<'a, T> {
        match FrameBox::try_new_in(arena, value) {
            Ok(boxed) => boxed,
            Err(refused) => arena.fail(refused.why),
        }
    }

    /// [`FrameBox::new_in`], the value given back with why when the arena refuses.
    #[inline]
    pub fn try_new_in(arena: &Arena<'a>, value: T) -> Result<FrameBox<'a, T>, Refused<T>> {
        let placed = arena.try_place(value)?;
        // SAFETY: `placed` is the arena's block for `'a`, initialized, lent to no one else.
        Ok(unsafe { FrameBox::from_place(placed) })
    }

    /// The value moved out; the bytes stay the arena's.
    #[inline]
    pub fn into_inner(boxed: FrameBox<'a, T>) -> T {
        let boxed = ManuallyDrop::new(boxed);
        // SAFETY: the box owns the initialized `T` and is consumed without its drop, so the
        // value is read once.
        unsafe { boxed.ptr.as_ptr().read() }
    }
}

impl<'a, T: 'a> FrameBox<'a, [T]> {
    /// Clones of `items` in the arena, owned; a clone that panics drops the clones made before
    /// it, and a refusing arena panics naming it.
    #[inline]
    #[track_caller]
    pub fn from_slice_clone_in(arena: &Arena<'a>, items: &[T]) -> FrameBox<'a, [T]>
    where
        T: Clone,
    {
        match FrameBox::try_from_slice_clone_in(arena, items) {
            Ok(boxed) => boxed,
            Err(why) => arena.fail(why),
        }
    }

    /// [`FrameBox::from_slice_clone_in`], with a refusal returned (no clone made).
    #[inline]
    pub fn try_from_slice_clone_in(arena: &Arena<'a>, items: &[T]) -> Result<FrameBox<'a, [T]>, AllocFailure>
    where
        T: Clone,
    {
        let placed = arena.try_place_slice_clone(items)?;
        // SAFETY: the arena returned a fully initialized slice of clones for `'a`.
        // The box takes over the unique borrow and sole responsibility for dropping them.
        Ok(unsafe { FrameBox::from_place(placed) })
    }

    /// The items of a known-length iterator in the arena, in order, owned.
    ///
    /// # Panics
    ///
    /// When the iterator gives fewer or more items than its `len()` said (the ones placed are
    /// dropped), or when the arena refuses (naming it).
    #[inline]
    #[track_caller]
    pub fn from_iter_in<It>(arena: &Arena<'a>, items: It) -> FrameBox<'a, [T]>
    where
        It: IntoIterator<Item = T, IntoIter: ExactSizeIterator>,
    {
        match FrameBox::try_from_iter_in(arena, items) {
            Ok(boxed) => boxed,
            Err(why) => arena.fail(why),
        }
    }

    /// [`FrameBox::from_iter_in`], with a refusal returned (the iterator dropped untaken).
    ///
    /// # Panics
    ///
    /// When the iterator gives fewer or more items than its `len()` said.
    #[track_caller]
    pub fn try_from_iter_in<It>(arena: &Arena<'a>, items: It) -> Result<FrameBox<'a, [T]>, AllocFailure>
    where
        It: IntoIterator<Item = T, IntoIter: ExactSizeIterator>,
    {
        let placed = arena.try_place_iter(items)?;
        // SAFETY: successful placement lends the initialized slice exclusively for `'a`.
        // The iterator has transferred ownership of its elements to that slice.
        Ok(unsafe { FrameBox::from_place(placed) })
    }
}

impl<'a, T: ?Sized> FrameBox<'a, T> {
    /// The box of a value placed in the arena.
    ///
    /// # Safety
    ///
    /// `placed` is initialized, in the arena borrowed for `'a` (or a dangling aligned address
    /// for zero bytes), and its owner is this box alone: no other drop of it runs, and the
    /// borrow is not used again.
    #[inline]
    unsafe fn from_place(placed: &'a mut T) -> FrameBox<'a, T> {
        FrameBox { ptr: NonNull::from(placed), _brand: PhantomData, _owns: PhantomData }
    }

    /// The value's address, for code that compares identities.
    #[inline]
    pub fn as_ptr(boxed: &FrameBox<'a, T>) -> *const T {
        boxed.ptr.as_ptr()
    }
}

#[cfg(test)]
impl<'id, T, I: LenIdx> FrameVecIdx<'id, T, I> {
    /// The elements as an owned slice in the arena: the vector is consumed, its block left to
    /// the arena, and the box's drop drops the elements. The form of [`FrameVecIdx::into_slice`]
    /// for a `T` that needs drop. The spare capacity stays the arena's (16 bytes, not 24).
    #[inline]
    pub fn into_boxed_slice(self) -> FrameBox<'id, [T]>
    where
        T: 'id,
    {
        let mut this = ManuallyDrop::new(self);
        let (ptr, len) = (this.as_mut_ptr(), this.len());
        // SAFETY: slots `0..len` hold initialized values in the arena's block for `'id` (the
        // vector grew only through an `Arena<'id>`, `Arena`'s points 1 to 4), or the pointer is
        // dangling and aligned for an empty vector; the one owner is consumed here without its
        // drop, so the box is the elements' only owner.
        unsafe { FrameBox::from_place(&mut *ptr::slice_from_raw_parts_mut(ptr, len)) }
    }
}

// SAFETY: `#[may_dangle]` applies only to `T`. Drop only invokes its drop glue, and
// `_owns: PhantomData<T>` preserves the drop-check requirements of that glue.
// The arena borrow `'a` stays live while the value is destroyed in place.
unsafe impl<'a, #[may_dangle] T: ?Sized> Drop for FrameBox<'a, T> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: the box owns the initialized `T` (the type's invariant), dropped once here;
        // the bytes are the arena's and are not freed.
        unsafe { ptr::drop_in_place(self.ptr.as_ptr()) };
    }
}

impl<T: ?Sized> Deref for FrameBox<'_, T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        // SAFETY: the box owns an initialized `T`, lent with `&self`.
        unsafe { self.ptr.as_ref() }
    }
}

impl<T: ?Sized> DerefMut for FrameBox<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: the box owns the initialized value, and the exclusive borrow of the
        // box prevents any other access to the value for the returned borrow's lifetime.
        unsafe { self.ptr.as_mut() }
    }
}

impl<T: ?Sized> AsRef<T> for FrameBox<'_, T> {
    #[inline]
    fn as_ref(&self) -> &T {
        self
    }
}

impl<T: ?Sized> AsMut<T> for FrameBox<'_, T> {
    #[inline]
    fn as_mut(&mut self) -> &mut T {
        self
    }
}

impl<T: ?Sized> Borrow<T> for FrameBox<'_, T> {
    #[inline]
    fn borrow(&self) -> &T {
        self
    }
}

impl<T: ?Sized> BorrowMut<T> for FrameBox<'_, T> {
    #[inline]
    fn borrow_mut(&mut self) -> &mut T {
        self
    }
}

impl<T: ?Sized + fmt::Debug> fmt::Debug for FrameBox<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

impl<T: ?Sized + PartialEq<U>, U: ?Sized> PartialEq<FrameBox<'_, U>> for FrameBox<'_, T> {
    #[inline]
    fn eq(&self, other: &FrameBox<'_, U>) -> bool {
        **self == **other
    }
}

impl<T: ?Sized + Eq> Eq for FrameBox<'_, T> {}

impl<T: ?Sized + core::hash::Hash> core::hash::Hash for FrameBox<'_, T> {
    #[inline]
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        (**self).hash(state);
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    use core::mem::size_of;
    assert!(size_of::<FrameBox<'static, u64>>() == 8);
    assert!(size_of::<Option<FrameBox<'static, u64>>>() == 8);
    assert!(size_of::<FrameBox<'static, [u64]>>() == 16);
    assert!(size_of::<FrameBox<'static, dyn fmt::Debug>>() == 16);
};
