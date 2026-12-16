//! Invariant lifetime branding ([`Brand`], [`with_brand`]), branded allocator capabilities
//! ([`BrandedAlloc`], [`BrandedBump`]), and contextual teardown ([`DropWith`]).
//!
//! See `docs/plan/design/drop-with.md` for the full design.

use core::{
    alloc::{Allocator, Layout},
    any::type_name,
    mem::{DropGuard, ManuallyDrop, size_of},
    ops::{Deref, DerefMut},
    ptr::{self, NonNull},
};

pub use blaze_fixed::{Brand, with_brand};

use crate::{
    Alloc, Bump, BumpAlloc, Headed, Provide,
    alloc_ref::{ExtendTop, Extension},
    error::{AllocFailure, fail_in},
    vec::Refused,
};

/// An allocator `A` paired with an invariant [`Brand<'id>`].
///
/// Used with [`UnmanagedVecIdx<'id, T, I>`](crate::UnmanagedVecIdx) and
/// [`UnmanagedStringIdx<'id, I>`](crate::UnmanagedStringIdx) to tie growth and [`DropWith`]
/// teardown to a brand. Use [`BrandedAlloc::scope`] to bind a fresh brand to a live allocator.
/// Marked `#[blaze::capability]` so `#![blaze::sans_io]` ADTs cannot store it as a field and
/// must accept `&BrandedAlloc<'id, A>` as a method argument instead.
#[blaze::capability]
#[derive(Clone, Copy, Debug)]
pub struct BrandedAlloc<'id, A> {
    alloc: A,
    brand: Brand<'id>,
}

impl<A> BrandedAlloc<'_, A> {
    /// Lends a single allocator under a fresh invariant brand for the duration of `f`.
    ///
    /// The scope owns `alloc` throughout the call, keeping any borrows in `A` live. The
    /// callback must work for every `'id`, so neither its result `R` nor an outer binding
    /// can carry a container with that brand. Consume unmanaged containers inside `f`.
    ///
    /// Each call binds its brand to one allocator. Even nested calls get distinct brands,
    /// so growth and teardown stay with the original allocator without a runtime check.
    /// This guarantee requires using only scoped construction. Until [`BrandedAlloc::new`]
    /// is removed or made unsafe, it can still pair the same brand with a different allocator.
    ///
    /// A vector cannot escape the scope.
    ///
    /// ```compile_fail
    /// use blaze_own::{BrandedAlloc, Inline, UnmanagedVecIdx};
    /// let storage = Inline::<256>::new();
    /// let escaped = BrandedAlloc::scope(&storage, |alloc| {
    ///     UnmanagedVecIdx::<u8, u32>::from_slice_in(alloc, &[1])
    /// });
    /// ```
    ///
    /// An inner allocator cannot free an outer vector.
    ///
    /// ```compile_fail
    /// use blaze_own::{BrandedAlloc, Inline, UnmanagedVecIdx};
    /// let first = Inline::<256>::new();
    /// let second = Inline::<256>::new();
    /// BrandedAlloc::scope(&first, |outer| {
    ///     let v = UnmanagedVecIdx::<u8, u32>::from_slice_in(outer, &[1]);
    ///     BrandedAlloc::scope(&second, |inner| v.free(inner));
    /// });
    /// ```
    #[inline]
    pub fn scope<#[blaze::linear] R>(
        alloc: A,
        #[blaze::consumes] f: impl for<'id> FnOnce(&BrandedAlloc<'id, A>) -> R,
    ) -> R {
        with_brand(move |brand| f(&BrandedAlloc { alloc, brand }))
    }
}

impl<'id, A> BrandedAlloc<'id, A> {
    /// Legacy pairing for callers migrating to [`BrandedAlloc::scope`].
    ///
    /// Container safety relies on every use of `'id` naming the same allocator and on its
    /// storage remaining live through the last access and teardown. Reusing a copied brand
    /// with another allocator can send a block to the wrong allocator for growth or release.
    /// Dropping a borrowed arena early can leave dangling slices. This constructor enforces
    /// neither invariant. Never use [`Brand::PHANTOM`] or rebind a scope's brand here.
    #[inline]
    pub const fn new(alloc: A, brand: Brand<'id>) -> Self {
        Self { alloc, brand }
    }

    /// The underlying allocator.
    #[inline]
    pub const fn alloc(&self) -> &A {
        &self.alloc
    }

    /// The invariant brand identifying this allocator scope.
    #[inline]
    pub const fn brand(&self) -> Brand<'id> {
        self.brand
    }

    /// Unwraps and returns the underlying allocator.
    #[inline]
    pub fn into_inner(self) -> A {
        self.alloc
    }
}

impl<'a, 'id, 'b> Provide<'a, Alloc<'b>> for BrandedAlloc<'id, Alloc<'b>> {
    #[inline(always)]
    fn provide(&'a self) -> Alloc<'b> {
        self.alloc
    }
}

/// A bulk-reclaimed bump/frame arena `A` paired with an invariant [`Brand<'id>`]: the one value
/// is [`Arena<'a>`] (`BrandedBump<'a, Bump<'a>>`), whose brand is the arena borrow's own
/// lifetime (see [`Arena`] for why that is sound).
///
/// Individual allocations made through a `BrandedBump` are never deallocated one by one: the
/// arena reclaims all of them in O(1) when reset or dropped. There is no public constructor:
/// [`Arena::of`] and [`Arena::of_frame`] are the only ways to one, so a
/// branded container's brand is always the lifetime its memory is borrowed for. (A generative
/// `with_brand` brand paired with a bump handle let an arena container outlive the arena
/// borrow, since `'id` was free of it; that constructor is gone.) Marked `#[blaze::capability]`
/// so `#![blaze::sans_io]` ADTs cannot store it as a field and must accept `&BrandedBump<'id, A>`
/// as a method argument instead.
#[blaze::capability]
#[blaze::bump_alloc]
#[derive(Clone, Copy, Debug)]
pub struct BrandedBump<'id, A> {
    alloc: A,
    brand: Brand<'id>,
}

impl<'id, A> BrandedBump<'id, A> {
    /// The underlying bump/frame allocator, for this crate's containers to allocate through.
    #[inline]
    pub(crate) const fn inner(&self) -> &A {
        &self.alloc
    }

    /// Grows the block at `ptr` from `old` to `new` where it lies, when it is this arena's
    /// newest block: the one in-place resize an arena container makes (`Arena`'s point 1).
    /// `Ok(Some(block))`: grown, and `block` (this arena's pointer, not `ptr`) is the
    /// container's from here on; `Ok(None)`: not the newest block, or no room after it, nothing
    /// changed, so take a fresh block and copy; `Err`: the arena refused. An arena type that
    /// cannot answer says `Ok(None)` ([`ExtendTop`]).
    ///
    /// # Safety
    ///
    /// [`ExtendTop::extend_top`]'s: `[ptr, ptr + old.size())` is a live block the caller owns,
    /// from any bump arena live for `'id`; `old.size() > 0`, `new.align() == old.align()`,
    /// `new.size() >= old.size()`.
    #[inline]
    pub unsafe fn try_extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Extension
    where
        A: Allocator,
    {
        // SAFETY: the caller owns the live nonempty bump block and supplies a
        // nondecreasing size with unchanged alignment. We forward both layouts intact.
        unsafe { ExtendTop::extend_top(&self.alloc, ptr, old, new) }
    }

    /// The invariant brand identifying this arena scope.
    #[inline]
    pub const fn brand(&self) -> Brand<'id> {
        self.brand
    }
}

/// Contextual teardown for unmanaged or linear types.
///
/// Unlike [`Drop`], `DropWith` receives an external capability or context `C` (such as
/// `&BrandedAlloc<'id, A>`, `&GpuDevice<'dev>`, or `&mut Slab<'s>`) without storing it inside the
/// value. Under blaze's linear-type checker (`docs/plan/design/drop-with.md`), a
/// `#[blaze::linear]` value implementing `DropWith<C>` is torn down automatically whenever exactly
/// one live, unborrowed binding of type `C` is in scope. That elaboration is not built yet: the
/// linearity check refuses a linear value left at its scope's end, so call `drop_with` (or the
/// type's own `free`) explicitly.
#[blaze::drop_with]
pub trait DropWith<C>: Sized {
    #[blaze::consumes]
    fn drop_with(self, cx: C);
}

impl<T: DropWith<C>, C> DropWith<C> for Option<T> {
    #[inline]
    fn drop_with(self, cx: C) {
        if let Some(value) = self {
            value.drop_with(cx);
        }
    }
}

impl<T: DropWith<C>, E, C> DropWith<C> for Result<T, E> {
    #[inline]
    fn drop_with(self, cx: C) {
        if let Ok(value) = self {
            value.drop_with(cx);
        }
    }
}

impl<T: DropWith<C>, U: DropWith<C>, C: Copy> DropWith<C> for (T, U) {
    #[inline]
    fn drop_with(self, cx: C) {
        let (first, second) = self;
        // Run `second.drop_with(cx)` even if `first.drop_with(cx)` unwinds.
        let _guard = LinearGuard::new(second, move |s| s.drop_with(cx));
        first.drop_with(cx);
    }
}

/// Scoped teardown guard for `#[blaze::linear]` values (counterpart to [`core::mem::DropGuard`]).
///
/// [`LinearGuard::new`] takes ownership of `value` (`#[blaze::consumes]`) and pairs it with a
/// teardown closure `f: FnOnce(T)`. Either [`LinearGuard::dismiss`] returns `value` by value
/// (restoring its linear obligation in the caller) and drops `f` without calling it, or dropping
/// the guard invokes `f(value)` so `value` is explicitly consumed on early return or unwind.
pub struct LinearGuard<T, F: FnOnce(T)> {
    value: ManuallyDrop<T>,
    f: ManuallyDrop<F>,
}

impl<T, F: FnOnce(T)> LinearGuard<T, F> {
    /// Guards `value` with teardown closure `f`, which runs if the guard drops without being
    /// dismissed.
    #[inline]
    pub fn new(#[blaze::consumes] value: T, f: F) -> Self {
        Self { value: ManuallyDrop::new(value), f: ManuallyDrop::new(f) }
    }

    /// Consumes the guard without running its teardown closure, returning the guarded value.
    #[inline]
    pub fn dismiss(#[blaze::consumes] guard: Self) -> T {
        let mut guard = ManuallyDrop::new(guard);
        // SAFETY: `guard` is wrapped in `ManuallyDrop` so `Drop::drop` will not run; `value` is
        // taken out once and `f` is dropped once.
        let value = unsafe { ManuallyDrop::take(&mut guard.value) };
        // SAFETY: `f` has not been dropped or taken and `guard` will not drop again.
        unsafe { ManuallyDrop::drop(&mut guard.f) };
        value
    }
}

impl<T, F: FnOnce(T)> Deref for LinearGuard<T, F> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        &self.value
    }
}

impl<T, F: FnOnce(T)> DerefMut for LinearGuard<T, F> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.value
    }
}

impl<T, F: FnOnce(T)> Drop for LinearGuard<T, F> {
    #[inline]
    fn drop(&mut self) {
        // SAFETY: dismissal suppresses Drop, so the guard still owns the initialized value.
        let value = unsafe { ManuallyDrop::take(&mut self.value) };
        // SAFETY: taking the value left the callback intact. ManuallyDrop prevents a
        // second drop of the callback even if invoking it unwinds.
        let f = unsafe { ManuallyDrop::take(&mut self.f) };
        f(value);
    }
}

/// Linear-preserving counterpart to [`core::mem::replace`]: moves `src` into `dest` and returns
/// the previous value by value without dropping either.
#[inline]
pub fn replace_linear<T>(#[blaze::consumes] dest: &mut T, #[blaze::consumes] src: T) -> T {
    core::mem::replace(dest, src)
}

/// Linear-preserving counterpart to [`core::mem::swap`]: exchanges `*a` and `*b` in place without
/// dropping either value.
#[inline]
pub fn swap_linear<T>(#[blaze::consumes] a: &mut T, #[blaze::consumes] b: &mut T) {
    core::mem::swap(a, b);
}

/// Linear-preserving counterpart to [`Option::take`]: replaces `*slot` with `None` and returns the
/// previous value by value without dropping it.
#[inline]
pub fn take_option<T>(#[blaze::consumes] slot: &mut Option<T>) -> Option<T> {
    slot.take()
}

/// A bump arena borrowed for `'a`, as a value: one word, `Copy`. What a function takes to build
/// arena-lived collections (`fn lower<'a>(arena: Arena<'a>, ..) -> FrameVecIdx<'a, Item<'a>, u32>`),
/// and what their growing methods take first after `self` (`v.push(&arena, x)`,
/// `s.push_str(&arena, "..")`).
///
/// # Why the brand is the borrow's lifetime
///
/// A [`FrameVecIdx<'a, T, I>`](crate::FrameVecIdx) (and every arena container built on it) may be grown
/// through any `Arena<'a>`, not only the one that made its buffer. That is sound because:
///
/// 1. **An arena container never frees, shrinks, or calls `grow` through the arena.** Its
///    `Drop` runs element destructors only, and no block is ever handed back to an allocator,
///    so never to one that did not make it. Growth first asks the arena it was handed to
///    extend the block where it lies ([`BrandedBump::try_extend_top`], `FrameVecIdx::try_grow_cold`
///    and `FrameDeque::try_grow_to`), and otherwise allocates a fresh block and copies. The
///    request is safe to make of any arena, even one that did not make the block: each arena
///    decides on addresses alone and says yes only for the block that ends at its own cursor,
///    inside the bytes it handed out ([`ExtendTop`]: `Inline`, blaze-mem's `Frame` and
///    `ArenaLocal`, the test arenas). A block that ends there is that arena's newest (two live
///    blocks never overlap; a block of an arena nested in another's newest block lies inside
///    that one allocation, so it is still that arena's memory); a block of any other arena, a
///    frame lent to an inner task (whose bump end is the lend's cursor), or a frame's earlier
///    block fails the check. The grown block is re-derived from the arena's own pointer, so its
///    provenance covers the new bytes. `'a` is untouched: the extension lives as the arena's
///    other blocks do (point 2).
/// 2. **A borrowed arena handle's blocks live for the borrow.** [`Bump<'a>`] is built only by
///    `Bump::of(&'a T)` with `T: Headed + BumpAlloc` (`alloc_ref.rs`, the one constructor;
///    `Erased::bump` calls it), and [`BumpAlloc`]'s
///    contract is that what a shared borrow of the arena hands out stays live while that borrow
///    does. [`Arena::of_frame`] takes `&'a T`, never an owned arena, so `'a` is a borrow.
/// 3. **Nothing reclaims through a shared borrow.** blaze-mem's `Frame::reset`, `reset_to` and
///    `trim` take `&mut Frame` (frame.rs); `Frame::scope` runs its closure under a fresh
///    higher-ranked borrow, so nothing allocated inside can be named after it rewinds;
///    `trim_tail` frees only blocks past the one in use. blaze-mem's own `Arena` type (what an
///    `ArenaLocal<'a>` borrows) resets through `&mut` (arena.rs, `reset`). A child frame (`Frame::child`, bound.rs) is an owned
///    `Frame` of its own, borrowed like any other; its lease gives back budget, not memory. So
///    while `'a` lasts no block of the arena is freed or reused.
/// 4. **The brand is invariant** ([`Brand`] is `PhantomData<fn(&'a ()) -> &'a ()>`), so a
///    container of `'a` is never coerced to a longer `'a`, and its `Drop` is not
///    `#[may_dangle]` in `'a`: the container cannot outlive (or be dropped after) the borrow.
///
/// So a container of `'a` points only at blocks that live at least `'a`, and lives at most
/// `'a`; [`FrameVecIdx::into_slice`](crate::FrameVecIdx::into_slice) may hand its buffer out as
/// `&'a mut [T]`. A longer arena is passed where a shorter one is wanted by
/// `Arena::of(arena.bump())` (a [`Bump`] is covariant). A generative [`with_brand`] brand stays
/// what [`crate::UnmanagedVecIdx`] and [`crate::ArenaBase`] use, where the identity of one
/// allocator matters.
///
/// A container cannot outlive the arena it grew in:
///
/// ```compile_fail
/// use blaze_own::{Arena, Erased, FrameVecIdx, Inline};
///
/// let mut v = FrameVecIdx::<u64, u32>::new();
/// {
///     let inline = Inline::<256>::new();
///     let erased = Erased::new(&inline);
///     let arena = Arena::of_frame(&erased);
///     v.push(&arena, 1);
/// } // error: `erased` and `inline` do not live long enough: `v` is dropped later
/// ```
///
/// nor be frozen into a slice that does:
///
/// ```compile_fail
/// use blaze_own::{Arena, Erased, FrameVecIdx, Inline};
///
/// let frozen: &[u64] = {
///     let inline = Inline::<256>::new();
///     let erased = Erased::new(&inline);
///     let arena = Arena::of_frame(&erased);
///     let mut v = FrameVecIdx::<u64, u32>::new();
///     v.push(&arena, 1);
///     v.into_slice()
/// }; // error: `erased` does not live long enough
/// assert_eq!(frozen, [1]);
/// ```
///
/// while the same code with the arena outside the block compiles:
///
/// ```
/// use blaze_own::{Arena, Erased, FrameVecIdx, Inline};
///
/// let inline = Inline::<256>::new();
/// let erased = Erased::new(&inline);
/// let arena = Arena::of_frame(&erased);
/// let frozen: &[u64] = {
///     let mut v = FrameVecIdx::<u64, u32>::new();
///     v.push(&arena, 1);
///     v.into_slice()
/// };
/// assert_eq!(frozen, [1]);
/// ```
pub type Arena<'a> = BrandedBump<'a, Bump<'a>>;

impl<'a> BrandedBump<'a, Bump<'a>> {
    /// The arena `bump` stands for; the brand is the borrow's lifetime (see [`Arena`]).
    #[inline]
    pub fn of(bump: Bump<'a>) -> Arena<'a> {
        // SAFETY: `bump` is a `Bump<'a>`, whose blocks live for `'a` (`Arena`'s point 2); the
        // brand is paired with it, its one use (`Brand::of_arena_borrow`'s contract).
        BrandedBump { alloc: bump, brand: unsafe { Brand::of_arena_borrow() } }
    }

    /// The arena of a borrowed bump allocator that carries its own header: `of(Bump::of(arena))`.
    /// A bump without a header (an `Inline` buffer, a test's bump) is wrapped first:
    /// `Arena::of_frame(&Erased::new(&inline))`. blaze-mem's `Frame`, `SharedBump` and
    /// `ArenaLocal` carry one: `frame.arena()`, `shared.arena()`, `local.as_arena()`.
    #[inline]
    pub fn of_frame<T: Headed + BumpAlloc>(arena: &'a T) -> Arena<'a> {
        Arena::of(Bump::of(arena))
    }

    /// The bump handle, for code that takes a [`Bump`].
    #[inline]
    pub fn bump(self) -> Bump<'a> {
        self.alloc
    }

    /// The erased handle, to call code that stays general (an allocator-generic callee, or one
    /// a heap also reaches): a downgrade, one way. No route leads back from an `Alloc` to an
    /// `Arena`; code that needs one takes it.
    #[inline]
    pub fn alloc(self) -> Alloc<'a> {
        self.alloc.alloc()
    }

    /// `value` moved into the arena, for `'a`. Its destructor would never run (the arena frees
    /// in bulk), so a `T` that needs drop is refused at compile time: such a value goes in a
    /// [`FrameBox`](crate::FrameBox), whose drop runs it.
    #[inline]
    #[track_caller]
    pub fn put<T>(self, value: T) -> &'a mut T {
        match self.try_put(value) {
            Ok(placed) => placed,
            Err(refused) => fail_in(refused.why, &self.alloc),
        }
    }

    /// [`Arena::put`], the value given back with why when the arena refuses.
    #[inline]
    pub fn try_put<T>(self, value: T) -> Result<&'a mut T, Refused<T>> {
        const { assert!(!core::mem::needs_drop::<T>(), "Arena::put: a value that needs drop goes in a FrameBox") };
        self.try_place(value)
    }

    /// `value` moved into the arena, for `'a`, any `T`: the one placing path of [`Arena::put`]
    /// and [`FrameBox`](crate::FrameBox), whichever owns the drop.
    #[inline]
    pub(crate) fn try_place<T>(self, value: T) -> Result<&'a mut T, Refused<T>> {
        let layout = Layout::new::<T>();
        if layout.size() == 0 {
            // SAFETY: a zero-sized `T` is read and written at any aligned non-null address,
            // and `value` is moved there, so it is not dropped here.
            return Ok(unsafe { place(NonNull::dangling(), value) });
        }
        match self.alloc.allocate(layout) {
            // SAFETY: a fresh block of `layout`, so sized and aligned for one `T`, live for `'a`
            // (`Arena`'s point 2) and handed out here only.
            Ok(block) => Ok(unsafe { place(block.cast(), value) }),
            Err(_) => Err(Refused { value, why: AllocFailure::Refused { what: type_name::<T>(), layout } }),
        }
    }

    /// A copy of `items` in the arena, for `'a`.
    #[inline]
    #[track_caller]
    pub fn put_slice<T: Copy>(self, items: &[T]) -> &'a mut [T] {
        match self.try_put_slice(items) {
            Ok(placed) => placed,
            Err(why) => fail_in(why, &self.alloc),
        }
    }

    /// [`Arena::put_slice`], with a refusal returned.
    pub fn try_put_slice<T: Copy>(self, items: &[T]) -> Result<&'a mut [T], AllocFailure> {
        let dst = self.try_block::<T>(items.len())?;
        // SAFETY: the block is fresh (or zero bytes), sized and aligned for `items.len()` `T`s,
        // so it does not overlap `items`; `T: Copy`, so a bitwise copy is a copy. It lives for
        // `'a` (`Arena`'s point 2) and is handed out here only.
        unsafe {
            ptr::copy_nonoverlapping(items.as_ptr(), dst.as_ptr(), items.len());
            Ok(core::slice::from_raw_parts_mut(dst.as_ptr(), items.len()))
        }
    }

    /// Clones of `items` in the arena, for `'a`. A `T` that needs drop is refused at compile
    /// time (as [`Arena::put`]'s; `FrameBox::from_slice_clone_in` is its owning form); a clone
    /// that panics drops the clones made before it.
    #[inline]
    #[track_caller]
    pub fn put_slice_clone<T: Clone>(self, items: &[T]) -> &'a mut [T] {
        match self.try_put_slice_clone(items) {
            Ok(placed) => placed,
            Err(why) => fail_in(why, &self.alloc),
        }
    }

    /// [`Arena::put_slice_clone`], with a refusal returned (no clone made).
    pub fn try_put_slice_clone<T: Clone>(self, items: &[T]) -> Result<&'a mut [T], AllocFailure> {
        const { assert!(!core::mem::needs_drop::<T>(), "Arena::put_slice_clone: values that need drop go in a FrameBox") };
        self.try_place_slice_clone(items)
    }

    /// Clones of `items` in the arena, any `T`: the one path of [`Arena::put_slice_clone`] and
    /// `FrameBox::from_slice_clone_in`.
    pub(crate) fn try_place_slice_clone<T: Clone>(self, items: &[T]) -> Result<&'a mut [T], AllocFailure> {
        let dst = self.try_block::<T>(items.len())?;
        // SAFETY: the block is fresh (or zero bytes), sized and aligned for `items.len()` `T`s,
        // live for `'a` (`Arena`'s point 2), and handed out here only.
        Ok(unsafe { fill(dst, items.len(), |at| items[at].clone()) })
    }

    /// The items of a known-length iterator in the arena, for `'a`, in order. A `T` that needs
    /// drop is refused at compile time (as [`Arena::put`]'s; `FrameBox::from_iter_in` is its
    /// owning form); an iterator that panics drops the items placed before.
    ///
    /// # Panics
    ///
    /// When the iterator gives fewer or more items than its `len()` said (the ones placed are
    /// dropped), or when the arena refuses (naming it).
    #[inline]
    #[track_caller]
    pub fn put_iter<T, It>(self, items: It) -> &'a mut [T]
    where
        It: IntoIterator<Item = T, IntoIter: ExactSizeIterator>,
    {
        match self.try_put_iter(items) {
            Ok(placed) => placed,
            Err(why) => fail_in(why, &self.alloc),
        }
    }

    /// [`Arena::put_iter`], with a refusal returned (the iterator dropped untaken).
    ///
    /// # Panics
    ///
    /// When the iterator gives fewer or more items than its `len()` said.
    #[track_caller]
    pub fn try_put_iter<T, It>(self, items: It) -> Result<&'a mut [T], AllocFailure>
    where
        It: IntoIterator<Item = T, IntoIter: ExactSizeIterator>,
    {
        const { assert!(!core::mem::needs_drop::<T>(), "Arena::put_iter: values that need drop go in a FrameBox") };
        self.try_place_iter(items)
    }

    /// The items of a known-length iterator in the arena, any `T`: the one path of
    /// [`Arena::put_iter`] and `FrameBox::from_iter_in`.
    ///
    /// # Panics
    ///
    /// When the iterator gives fewer or more items than its `len()` said.
    #[track_caller]
    pub(crate) fn try_place_iter<T, It>(self, items: It) -> Result<&'a mut [T], AllocFailure>
    where
        It: IntoIterator<Item = T, IntoIter: ExactSizeIterator>,
    {
        let mut items = items.into_iter();
        let len = items.len();
        let dst = self.try_block::<T>(len)?;
        // SAFETY: the block is fresh (or zero bytes), sized and aligned for `len` `T`s, live for
        // `'a` (`Arena`'s point 2), and handed out here only.
        let placed = unsafe {
            fill(dst, len, |at| match items.next() {
                Some(item) => item,
                None => panic!("blaze_own::Arena::put_iter: the iterator said {len} items and gave {at}"),
            })
        };
        // Both the final probe and the iterator's destructor can unwind after
        // fill has relinquished ownership of the initialized slice.
        let guard = DropGuard::new(placed, |slice| {
            // SAFETY: all elements are initialized and the slice has no other owner.
            unsafe { ptr::drop_in_place(slice) };
        });
        if items.next().is_some() {
            panic!("blaze_own::Arena::put_iter: the iterator said {len} items and gave more");
        }
        drop(items);
        Ok(DropGuard::dismiss(guard))
    }

    /// A block for `len` `T`s: fresh from the arena, or a dangling aligned address when that
    /// is zero bytes.
    fn try_block<T>(self, len: usize) -> Result<NonNull<T>, AllocFailure> {
        let overflow = AllocFailure::CapacityOverflow { what: type_name::<T>(), len: 0, additional: len };
        let layout = Layout::array::<T>(len).map_err(|_| overflow)?;
        if layout.size() == 0 {
            return Ok(NonNull::dangling());
        }
        match self.alloc.allocate(layout) {
            Ok(block) => Ok(block.cast()),
            Err(_) => Err(AllocFailure::Refused { what: type_name::<T>(), layout }),
        }
    }

    /// A copy of `text` in the arena, for `'a`.
    #[inline]
    #[track_caller]
    pub fn put_str(self, text: &str) -> &'a str {
        match self.try_put_str(text) {
            Ok(placed) => placed,
            Err(why) => fail_in(why, &self.alloc),
        }
    }

    /// [`Arena::put_str`], with a refusal returned.
    #[inline]
    pub fn try_put_str(self, text: &str) -> Result<&'a str, AllocFailure> {
        let bytes = self.try_put_slice(text.as_bytes())?;
        // SAFETY: the bytes are a copy of `text`'s, which are UTF-8.
        Ok(unsafe { core::str::from_utf8_unchecked(bytes) })
    }

    /// Stops with `failure`, naming this arena when it says why it was full
    /// ([`crate::alloc_ref::Describe::refusal`]): the panic of every infallible arena method,
    /// for arena containers outside this crate (blaze-hash's `FrameMap`).
    #[cold]
    #[inline(never)]
    #[track_caller]
    pub fn fail(self, failure: AllocFailure) -> ! {
        fail_in(failure, &self.alloc)
    }
}

/// Writes `make(0)..make(len)` to `dst` and lends the slice for `'a`. A `make` that panics drops
/// the values written before it, once; nothing is left half-counted.
///
/// # Safety
///
/// `dst` is valid for writes of `len` `T`s, aligned, live for `'a`, and lent nowhere else.
unsafe fn fill<'a, T>(dst: NonNull<T>, len: usize, mut make: impl FnMut(usize) -> T) -> &'a mut [T] {
    let mut written = DropGuard::new(0usize, |written| {
        // SAFETY: slots `0..written` hold the values written so far, dropped once here.
        unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(dst.as_ptr(), written)) };
    });
    while *written < len {
        let value = make(*written);
        // SAFETY: `*written < len`: an empty slot of the block.
        unsafe { dst.as_ptr().add(*written).write(value) };
        *written += 1;
    }
    let _ = DropGuard::dismiss(written);
    // SAFETY: slots `0..len` hold values; the block is the caller's to lend for `'a`.
    unsafe { core::slice::from_raw_parts_mut(dst.as_ptr(), len) }
}

/// Moves `value` to `at` and lends it for `'a`.
///
/// # Safety
///
/// `at` is valid for writes of one `T`, aligned, live for `'a`, and lent nowhere else.
#[inline(always)]
unsafe fn place<'a, T>(at: NonNull<T>, value: T) -> &'a mut T {
    // SAFETY: the caller lends an aligned, exclusive slot for `'a`. The write
    // initializes it before we form the reference.
    unsafe {
        at.as_ptr().write(value);
        &mut *at.as_ptr()
    }
}

const _: () = assert!(size_of::<Arena<'static>>() == size_of::<usize>());

impl<'a, 'b> Provide<'a, Alloc<'b>> for Arena<'b> {
    #[inline(always)]
    fn provide(&'a self) -> Alloc<'b> {
        self.alloc()
    }
}

impl<'a, 'b> Provide<'a, Bump<'b>> for Arena<'b> {
    #[inline(always)]
    fn provide(&'a self) -> Bump<'b> {
        self.bump()
    }
}
