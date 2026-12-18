//! RAII for capability containers. The linear representation stays allocator-free.

use core::{
    borrow::Borrow,
    fmt,
    hash::{Hash, Hasher},
    marker::PhantomData,
    mem::ManuallyDrop,
    ops::{Deref, DerefMut},
};

use super::{
    Arc, BTreeMap, BTreeSet, BitCol, Box, BucketWriter, Buckets, FlatMap, FlatSet, Heap4,
    Lists, Packed, RawBuf, Rc, SharedSegs, SmallTagCol, Soa, String, StringIdx, ThinArc,
    ThinStr, Vec, VecDeque, VecIdx,
};
use crate::{
    Alloc, DropWith, LenIdx, MayDangleDropWith, Pack, SharedAlloc,
    soa::{CloneColumns, ColumnAt, Columns},
};

// SAFETY: RawParts owns T via PhantomData<T>. Its sealed length and pointer
// representations contain only metadata. free_in drops the initialized slice.
unsafe impl<T, I: LenIdx> MayDangleDropWith<Alloc<'_>> for VecIdx<T, I> {}
// SAFETY: Box witnesses T directly and drops it in place under a deallocation guard.
unsafe impl<T> MayDangleDropWith<Alloc<'_>> for Box<T> {}
// SAFETY: RawSoa witnesses C, the actual row tuple. Sealed Columns drops
// initialized runs of its fields with slice glue before the slab is released.
unsafe impl<C: Columns> MayDangleDropWith<Alloc<'_>> for Soa<C> {}
// SAFETY: RawBuf witnesses T but only deallocates storage, with no element access.
unsafe impl<T> MayDangleDropWith<Alloc<'_>> for RawBuf<T> {}
// SAFETY: PhantomData<T> covers both initialized runs. Ring metadata alone
// determines the two slices to drop and the block to release.
unsafe impl<T> MayDangleDropWith<Alloc<'_>> for VecDeque<T> {}
// SAFETY: RawBTree witnesses (K, V). IntoIter tears down nodes and entries
// by structural position without comparing keys or inspecting values.
unsafe impl<K, V> MayDangleDropWith<Alloc<'_>> for BTreeMap<K, V> {}
// SAFETY: The sole map owns (T, ()) and receives the context unchanged.
unsafe impl<T> MayDangleDropWith<Alloc<'_>> for BTreeSet<T> {}

// SAFETY: The owned vector witnesses (K, V) and drops entries without sorting.
unsafe impl<K, V> MayDangleDropWith<Alloc<'_>> for FlatMap<K, V> {}
// SAFETY: The owned vector witnesses K and drops keys without comparing them.
unsafe impl<K> MayDangleDropWith<Alloc<'_>> for FlatSet<K> {}
// SAFETY: The data vector owns T. Teardown delegates without invoking Ord.
unsafe impl<T: Ord> MayDangleDropWith<Alloc<'_>> for Heap4<T> {}
// SAFETY: Only the items vector owns elements and receives contextual teardown.
unsafe impl<T, const K: usize> MayDangleDropWith<Alloc<'_>> for Buckets<T, K> {}
// SAFETY: PhantomData<T> covers the initialized prefixes selected by the
// cursors. drop_written runs slice glue, including on the unwind path.
unsafe impl<T, const K: usize> MayDangleDropWith<Alloc<'_>> for BucketWriter<T, K> {}
// SAFETY: The two vectors own T and u32. Both use ordinary vector teardown.
unsafe impl<T> MayDangleDropWith<Alloc<'_>> for Lists<T> {}
// SAFETY: Only bytes and indices are owned. No T is materialized or decoded.
unsafe impl<T: Pack, const K: usize> MayDangleDropWith<Alloc<'_>> for Packed<T, K> {}
// SAFETY: PhantomData<T> covers the published prefix. Exclusive teardown
// uses segment pointers and length to run drop glue and release each block.
unsafe impl<T> MayDangleDropWith<Alloc<'_>> for SharedSegs<T> {}

// SAFETY: ArcInner owns T through the handle's PhantomData. Release touches
// only the count until the last handle runs drop glue and frees the block.
unsafe impl<T> MayDangleDropWith<Alloc<'_>> for Arc<T> {}
// SAFETY: RcInner likewise witnesses T. Only the count is read before final drop.
unsafe impl<T> MayDangleDropWith<Alloc<'_>> for Rc<T> {}
// SAFETY: PhantomData<(H, T)> covers header and tail. Only the count and
// length are inspected before final slice and header drop glue.
unsafe impl<H, T> MayDangleDropWith<Alloc<'_>> for ThinArc<H, T> {}
// SAFETY: Delegates to the owning ThinArc with no borrowed payload.
unsafe impl MayDangleDropWith<Alloc<'_>> for ThinStr {}
// SAFETY: Only the byte vector is released. LenIdx is sealed to integers.
unsafe impl<I: LenIdx> MayDangleDropWith<Alloc<'_>> for StringIdx<I> {}
// SAFETY: Delegates to the owned tag column without interpreting bits.
unsafe impl MayDangleDropWith<Alloc<'_>> for BitCol {}
// SAFETY: The words vector owns only integers and receives the context unchanged.
unsafe impl<const BITS: u32> MayDangleDropWith<Alloc<'_>> for SmallTagCol<BITS> {}

mod private {
    pub trait Sealed {}
    impl Sealed for crate::Alloc<'_> {}
    impl Sealed for crate::SharedAlloc<'_> {}
}

/// A retained handle whose copies always identify the same allocator.
pub trait OwnerAlloc: private::Sealed + Copy {
    fn handle(&self) -> Alloc<'_>;
}

impl OwnerAlloc for Alloc<'_> {
    fn handle(&self) -> Alloc<'_> {
        *self
    }
}

impl OwnerAlloc for SharedAlloc<'_> {
    fn handle(&self) -> Alloc<'_> {
        self.local()
    }
}

/// An owner that retains the live allocator through teardown. Send and Sync
/// follow both fields automatically. Use [`SharedOwned`] for a shared allocator.
///
/// Only the outer container receives `DropWith`. Its elements, boxed value or
/// row fields must support ordinary drop glue. For nested containers, use
/// [`OwnedVec`], [`OwnedBox`] or [`OwnedSoa`] in place of bare linear handles.
/// Each nested owner runs its own teardown with its retained allocator.
///
/// The marker restores the ownership edge hidden by ManuallyDrop. In particular
/// element destructors that access references still require live referents.
///
/// ```compile_fail,E0597
/// use blaze_own::{Alloc, OwnedVec};
/// struct Read<'n>(&'n str);
/// impl Drop for Read<'_> {
///     fn drop(&mut self) { assert!(!self.0.is_empty()); }
/// }
/// fn reject(a: Alloc<'_>) {
///     let mut owner = OwnedVec::new_in(a);
///     {
///         let text = String::from("temporary");
///         owner.push_in(Read(&text));
///     }
/// }
/// ```
///
/// ```compile_fail,E0597
/// use blaze_own::{Alloc, OwnedBox};
/// struct Read<'n>(&'n str);
/// impl Drop for Read<'_> {
///     fn drop(&mut self) { assert!(!self.0.is_empty()); }
/// }
/// fn reject(a: Alloc<'_>) {
///     let owner;
///     {
///         let text = String::from("temporary");
///         owner = OwnedBox::new_in(Read(&text), a);
///     }
/// }
/// ```
///
/// ```compile_fail,E0597
/// use blaze_own::{Alloc, OwnedSoa};
/// struct Read<'n>(&'n str);
/// impl Drop for Read<'_> {
///     fn drop(&mut self) { assert!(!self.0.is_empty()); }
/// }
/// fn reject(a: Alloc<'_>) {
///     let mut owner = OwnedSoa::new_in(a);
///     {
///         let text = String::from("temporary");
///         owner.push_in((Read(&text), 0u8));
///     }
/// }
/// ```
pub struct Owner<T: for<'b> MayDangleDropWith<Alloc<'b>>, A: OwnerAlloc> {
    value: ManuallyDrop<T>,
    alloc: A,
    _owns: PhantomData<T>,
}

pub type Owned<'a, T> = Owner<T, Alloc<'a>>;
pub type SharedOwned<'a, T> = Owner<T, SharedAlloc<'a>>;
pub type OwnedVec<'a, T> = Owned<'a, Vec<T>>;
pub type OwnedBox<'a, T> = Owned<'a, Box<T>>;
pub type OwnedSoa<'a, C> = Owned<'a, Soa<C>>;
pub type OwnedString<'a> = Owned<'a, String>;

impl<T: for<'b> MayDangleDropWith<Alloc<'b>>, A: OwnerAlloc> Owner<T, A> {
    /// Adopt an existing linear owner.
    ///
    /// # Safety
    /// All backing allocations must belong to `alloc` and remain live through
    /// teardown. Any aliases must respect that pairing and thread affinity.
    /// For custom handles, all safe operations on the targets of `Deref` and
    /// `DerefMut` must preserve this pairing, including swaps of mutable targets.
    /// Payloads dropped by ordinary drop glue must have no outstanding linear
    /// obligations that require separate contextual teardown.
    pub unsafe fn from_parts(#[blaze::consumes] value: T, alloc: A) -> Self {
        Self { value: ManuallyDrop::new(value), alloc, _owns: PhantomData }
    }

    pub fn allocator(&self) -> &A {
        &self.alloc
    }

    /// Borrow the linear handle directly.
    ///
    /// # Safety
    /// Use this owner's exact allocator for any backing storage added through
    /// the borrow, including segments allocated by an appender. Keep that
    /// allocator live until all derived handles (including shares) have been
    /// torn down with it, and respect its thread affinity throughout.
    ///
    /// ```compile_fail,E0133
    /// use blaze_own::OwnedBox;
    /// fn reject(owner: &OwnedBox<'_, u32>) {
    ///     let _handle = owner.as_inner();
    /// }
    /// ```
    pub unsafe fn as_inner(&self) -> &T {
        &self.value
    }

    /// Resume linear ownership without retaining the allocator.
    ///
    /// # Safety
    /// The caller must keep the backing allocator live until the returned
    /// value and all its aliases are torn down with that exact allocator.
    /// Respect its thread affinity and use it for all backing storage changes.
    ///
    /// ```compile_fail,E0133
    /// use blaze_own::{OwnedBox, cap};
    /// fn reject(owner: OwnedBox<'_, u32>) -> cap::Box<u32> {
    ///     owner.into_inner()
    /// }
    /// ```
    #[blaze::consumes]
    pub unsafe fn into_inner(self) -> T {
        let mut this = ManuallyDrop::new(self);
        // SAFETY: self is consumed and its destructor suppressed. A is Copy.
        unsafe { ManuallyDrop::take(&mut this.value) }
    }
}

// SAFETY: A stays live. T's contract permits moving it into contextual teardown
// after non-dropping borrows expire. PhantomData<T> preserves all transitive
// drop obligations. The value is taken once even when teardown unwinds.
unsafe impl<#[may_dangle] T: for<'b> MayDangleDropWith<Alloc<'b>>, A: OwnerAlloc> Drop for Owner<T, A> {
    fn drop(&mut self) {
        // SAFETY: into_inner suppresses Drop and this is the only other take.
        let value = unsafe { ManuallyDrop::take(&mut self.value) };
        DropWith::drop_with(value, self.alloc.handle());
    }
}

// Expose the contents for mutation, never an &mut to the unbranded owner.
// Swapping two bare containers would detach both from their allocators.
impl<T: Deref + for<'b> MayDangleDropWith<Alloc<'b>>, A: OwnerAlloc> Deref for Owner<T, A> {
    type Target = T::Target;

    fn deref(&self) -> &Self::Target {
        T::deref(&self.value)
    }
}

impl<T: DerefMut + for<'b> MayDangleDropWith<Alloc<'b>>, A: OwnerAlloc> DerefMut for Owner<T, A> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        T::deref_mut(&mut self.value)
    }
}

impl<C: Columns, A: OwnerAlloc> Deref for Owner<Soa<C>, A> {
    type Target = Soa<C>;

    fn deref(&self) -> &Self::Target {
        &self.value
    }
}

impl<T: for<'b> MayDangleDropWith<Alloc<'b>>, A: OwnerAlloc> PartialEq for Owner<T, A>
where
    Self: Deref,
    <Self as Deref>::Target: PartialEq,
{
    fn eq(&self, other: &Self) -> bool {
        self.deref() == other.deref()
    }
}

impl<T: for<'b> MayDangleDropWith<Alloc<'b>>, A: OwnerAlloc> Eq for Owner<T, A>
where
    Self: Deref,
    <Self as Deref>::Target: Eq,
{}

impl<T: for<'b> MayDangleDropWith<Alloc<'b>>, A: OwnerAlloc> Hash for Owner<T, A>
where
    Self: Deref,
    <Self as Deref>::Target: Hash,
{
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.deref().hash(state);
    }
}

impl<T: for<'b> MayDangleDropWith<Alloc<'b>>, A: OwnerAlloc> fmt::Debug for Owner<T, A>
where
    Self: Deref,
    <Self as Deref>::Target: fmt::Debug,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.deref(), f)
    }
}

impl<T, I: LenIdx, A: OwnerAlloc> Borrow<[T]> for Owner<VecIdx<T, I>, A> {
    fn borrow(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T, I: LenIdx, A: OwnerAlloc> Owner<VecIdx<T, I>, A> {
    pub fn new_in(alloc: A) -> Self {
        // SAFETY: empty storage has no allocator provenance yet.
        unsafe { Self::from_parts(VecIdx::new(), alloc) }
    }

    pub fn with_capacity_in(capacity: usize, provider: A) -> Self {
        with alloc = provider.handle() {
            // SAFETY: the retained handle supplied this allocation.
            unsafe { Self::from_parts(VecIdx::with_capacity(capacity), provider) }
        }
    }

    pub fn from_slice_in(items: &[T], provider: A) -> Self where T: Clone {
        with alloc = provider.handle() {
            // SAFETY: the retained handle supplied this allocation.
            unsafe { Self::from_parts(VecIdx::from_slice(items), provider) }
        }
    }

    pub fn as_slice(&self) -> &[T] {
        self.value.as_slice()
    }

    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.value.as_mut_slice()
    }

    pub fn clone_into_in<'a>(&self, alloc: Alloc<'a>) -> Owned<'a, VecIdx<T, I>> where T: Clone {
        Owned::<VecIdx<T, I>>::from_slice_in(self.as_slice(), alloc)
    }

    pub fn push_in(&mut self, value: T) {
        with alloc = self.alloc.handle() { self.value.push(value); }
    }

    pub fn reserve_in(&mut self, additional: usize) {
        with alloc = self.alloc.handle() { self.value.reserve(additional); }
    }

    pub fn extend_from_slice_in(&mut self, items: &[T]) where T: Clone {
        with alloc = self.alloc.handle() { self.value.extend_from_slice(items); }
    }

    pub fn extend_in(&mut self, items: impl IntoIterator<Item = T>) {
        with alloc = self.alloc.handle() { self.value.extend_from_iter(items); }
    }

    pub fn insert_shift_in(&mut self, index: usize, value: T) {
        with alloc = self.alloc.handle() { self.value.insert_shift(index, value); }
    }

    pub fn resize_in(&mut self, len: usize, value: T) where T: Clone {
        with alloc = self.alloc.handle() { self.value.resize(len, value); }
    }
}

impl<T, I: LenIdx, A: OwnerAlloc> Extend<T> for Owner<VecIdx<T, I>, A> {
    fn extend<It: IntoIterator<Item = T>>(&mut self, iter: It) {
        self.extend_in(iter);
    }
}

impl<T: Clone, I: LenIdx, A: OwnerAlloc> Clone for Owner<VecIdx<T, I>, A> {
    fn clone(&self) -> Self {
        Self::from_slice_in(self.as_slice(), self.alloc)
    }
}

impl<T, A: OwnerAlloc> Owner<Box<T>, A> {
    pub fn new_in(value: T, provider: A) -> Self {
        with alloc = provider.handle() {
            // SAFETY: the retained handle supplied this allocation.
            unsafe { Self::from_parts(Box::new(value), provider) }
        }
    }
}

impl<T: Clone, A: OwnerAlloc> Clone for Owner<Box<T>, A> {
    fn clone(&self) -> Self {
        Self::new_in((**self).clone(), self.alloc)
    }
}

impl<C: Columns, A: OwnerAlloc> Owner<Soa<C>, A> {
    pub fn new_in(alloc: A) -> Self {
        // SAFETY: the empty slab owns no allocation.
        unsafe { Self::from_parts(Soa::new(), alloc) }
    }

    pub fn push_in(&mut self, row: C) {
        with alloc = self.alloc.handle() { self.value.push(row); }
    }

    pub fn column_mut<const I: usize>(&mut self) -> &mut [<C as ColumnAt<I>>::T]
    where
        C: ColumnAt<I>,
    {
        self.value.column_mut::<I>()
    }

    pub fn columns_mut(&mut self) -> C::SlicesMut<'_> {
        self.value.columns_mut()
    }
}

impl<C: CloneColumns, A: OwnerAlloc> Clone for Owner<Soa<C>, A> {
    fn clone(&self) -> Self {
        with alloc = self.alloc.handle() {
            // SAFETY: the clone was allocated with this same handle.
            unsafe { Self::from_parts(self.value.clone_in(), self.alloc) }
        }
    }
}

impl<I: LenIdx, A: OwnerAlloc> Owner<StringIdx<I>, A> {
    pub fn new_in(alloc: A) -> Self {
        // SAFETY: empty storage has no allocator provenance yet.
        unsafe { Self::from_parts(StringIdx::new(), alloc) }
    }

    pub fn from_str_in(text: &str, provider: A) -> Self {
        with alloc = provider.handle() {
            // SAFETY: the retained handle supplied this allocation.
            unsafe { Self::from_parts(StringIdx::from_str(text), provider) }
        }
    }

    pub fn push_str_in(&mut self, text: &str) {
        with alloc = self.alloc.handle() { self.value.push_str(text); }
    }

    pub fn as_str(&self) -> &str {
        self.value.as_str()
    }
}

impl<I: LenIdx, A: OwnerAlloc> Clone for Owner<StringIdx<I>, A> {
    fn clone(&self) -> Self {
        Self::from_str_in(self, self.alloc)
    }
}
