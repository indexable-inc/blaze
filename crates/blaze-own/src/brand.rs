//! Invariant lifetime branding ([`Brand`], [`with_brand`]), branded allocator capabilities
//! ([`BrandedAlloc`], [`BrandedBump`]), and contextual teardown ([`DropWith`]).
//!
//! See `docs/plan/design/drop-with.md` for the full design.

use core::{
    alloc::{Allocator, AllocatorClone, Layout},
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
/// Used with [`crate::cap::BrandedVecIdx`] and [`crate::cap::BrandedBox`] to tie growth and [`DropWith`]
/// teardown to a brand. Use [`BrandedAlloc::scope`] to bind a fresh brand to a live allocator.
/// Marked `#[blaze::capability]` so `#![blaze::sans_io]` ADTs cannot store it as a field and
/// must accept `&BrandedAlloc<'id, A>` as a method argument instead.
///
/// Cloning the capability requires [`AllocatorClone`]. A plain `Clone` could
/// create an independent allocator unable to free the original's blocks.
///
/// ```compile_fail
/// use blaze_own::BrandedAlloc;
/// fn duplicate<'id, A: Clone>(a: &BrandedAlloc<'id, A>) -> BrandedAlloc<'id, A> {
///     (*a).clone()
/// }
/// ```
#[blaze::capability]
#[derive(Debug)]
pub struct BrandedAlloc<'id, A> {
    alloc: A,
    brand: Brand<'id>,
}

impl<A: AllocatorClone> Clone for BrandedAlloc<'_, A> {
    #[inline]
    fn clone(&self) -> Self {
        Self { alloc: self.alloc.clone(), brand: self.brand }
    }
}

impl<A: AllocatorClone + Copy> Copy for BrandedAlloc<'_, A> {}

impl<A> BrandedAlloc<'_, A> {
    /// Lends a single allocator under a fresh invariant brand for the duration of `f`.
    ///
    /// The scope owns `alloc` throughout the call, keeping any borrows in `A` live. The
    /// callback must work for every `'id`, so neither its result `R` nor an outer binding
    /// can carry a container with that brand. Consume unmanaged containers inside `f`.
    ///
    /// Each call binds its brand to one allocator. Even nested calls get distinct brands,
    /// so growth and teardown stay with the original allocator without a runtime check.
    /// Only this method pairs a brand with an allocator. Copying the marker returned by
    /// [`BrandedAlloc::brand`] cannot bind another allocator to the same brand.
    ///
    /// A vector cannot escape the scope.
    ///
    /// ```compile_fail
    /// use blaze_own::{BrandedAlloc, Inline, cap::BrandedVecIdx};
    /// let storage = Inline::<256>::new();
    /// let escaped = BrandedAlloc::scope(&storage, |alloc| {
    ///     BrandedVecIdx::<u8, u32>::from_slice_in(alloc, &[1])
    /// });
    /// ```
    ///
    /// An inner allocator cannot free an outer vector.
    ///
    /// ```compile_fail
    /// use blaze_own::{BrandedAlloc, Inline, cap::BrandedVecIdx};
    /// let first = Inline::<256>::new();
    /// let second = Inline::<256>::new();
    /// BrandedAlloc::scope(&first, |outer| {
    ///     let v = BrandedVecIdx::<u8, u32>::from_slice_in(outer, &[1]);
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

/// Contextual teardown suitable for a `#[may_dangle]` owner.
///
/// # Safety
/// Given a live matching context, moving `Self` into `drop_with` and executing
/// it (including unwind paths) must be valid even after borrowed payloads
/// expire. Only access live storage metadata, release storage through the
/// context and run ordinary drop glue on owned values. Never inspect payloads,
/// invoke their methods or dispatch to arbitrary contextual destructors.
/// Every value receiving drop glue must be visible to dropck through owning
/// fields or `PhantomData`, including values behind pointers or in partial buffers.
/// A safe `DropWith` alone can read a borrowed field and gives no such guarantee.
///
/// ```compile_fail,E0277
/// use blaze_own::{Alloc, DropWith, MayDangleDropWith};
/// struct Reader<'n>(&'n str);
/// impl DropWith<Alloc<'_>> for Reader<'_> {
///     fn drop_with(self, _: Alloc<'_>) { assert!(!self.0.is_empty()); }
/// }
/// fn eligible<T: for<'a> MayDangleDropWith<Alloc<'a>>>() {}
/// eligible::<Reader<'static>>();
/// ```
pub unsafe trait MayDangleDropWith<C>: DropWith<C> {}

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

/// Named callback for [`LinearGuard`] fields that own a value and its teardown context.
/// Keeping the target concrete lets effect checking follow the call to [`DropWith`].
pub struct DropPair;

impl<T: DropWith<C>, C> FnOnce<((T, C),)> for DropPair {
    type Output = ();

    extern "rust-call" fn call_once(self, #[blaze::consumes] args: ((T, C),)) {
        let ((value, context),) = args;
        value.drop_with(context);
    }
}

/// Scoped teardown guard for `#[blaze::linear]` values (counterpart to [`core::mem::DropGuard`]).
///
/// Legacy guard. For owners such as [`crate::cap::Vec`] that store no allocator,
/// use a lexical `region` and explicit `DropWith<Alloc<'_>>` with the original
/// allocator. Preserve teardown on early return and unwind when migrating.
/// This guard will be removed once external callers migrate.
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
    ///
    /// Dismissal drops the closure's captures. If one panics, the extracted value receives
    /// ordinary drop glue only. Keep captures' destructors nonpanicking when the value needs
    /// contextual teardown.
    #[inline]
    pub fn dismiss(#[blaze::consumes] guard: Self) -> T {
        let mut guard = ManuallyDrop::new(guard);
        // SAFETY: consuming the live guard gives exclusive access to its initialized value.
        // ManuallyDrop suppresses the guard's Drop even if dropping the callback unwinds.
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

// Neither parameter may dangle. The arbitrary closure can inspect T and its captures.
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

/// Unstable heapsort with O(n log n) comparisons and constant scratch space.
/// Every swap leaves a complete permutation, even if the next comparison panics.
pub fn sort_linear_by<T, F: FnMut(&T, &T) -> core::cmp::Ordering>(
    #[blaze::consumes] mut heap: &mut [T],
    mut cmp: F,
) {
    let mut sift_down = |heap: &mut [T], mut root: usize| {
        // Only internal nodes have children, so the left index is in bounds.
        while root < heap.len() / 2 {
            let left = 2 * root + 1;
            let Some((parents, children)) = heap.split_at_mut_checked(left) else { break };
            let Some(parent) = parents.get_mut(root) else { break };
            let [first, rest @ ..] = children else { break };
            let (next, child) = match rest.first_mut() {
                Some(second) if cmp(first, second).is_lt() => (left + 1, second),
                Some(_) | None => (left, first),
            };
            if !cmp(parent, child).is_lt() {
                break;
            }
            swap_linear(parent, child);
            root = next;
        }
    };

    for root in (0..heap.len() / 2).rev() {
        sift_down(heap, root);
    }
    while let Some((last, prefix)) = heap.split_last_mut() {
        let Some(first) = prefix.first_mut() else { break };
        swap_linear(first, last);
        heap = prefix;
        sift_down(heap, 0);
    }
}

#[test]
fn sort_linear_by_preserves_each_record() {
    struct Record(usize);
    for len in 0..=65 {
        let mut records: [Record; 65] = core::array::from_fn(Record);
        let rows = &mut records[..len];
        // Repeated keys across complete and incomplete heap levels.
        sort_linear_by(rows, |a, b| (a.0 % 7).cmp(&(b.0 % 7)));
        assert!(rows.windows(2).all(|w| w[0].0 % 7 <= w[1].0 % 7));
        sort_linear_by(rows, |a, b| b.0.cmp(&a.0));
        for (i, row) in rows.iter().rev().enumerate() {
            assert_eq!(row.0, i);
        }
    }
}

/// Linear-preserving counterpart to [`Option::take`]: replaces `*slot` with `None` and returns the
/// previous value by value without dropping it.
#[inline]
pub fn take_option<T>(#[blaze::consumes] slot: &mut Option<T>) -> Option<T> {
    slot.take()
}

impl<'a> Bump<'a> {
    /// Moves `value` into the arena for the duration of the borrow. The arena reclaims
    /// the storage in bulk without running the destructor. Use [`Arena::put`] to reject
    /// values that need drop at compile time.
    #[inline]
    #[track_caller]
    pub fn alloc_val<T>(self, value: T) -> &'a mut T {
        let arena = Arena::of(self);
        match arena.try_place(value) {
            Ok(placed) => placed,
            Err(refused) => arena.fail(refused.why),
        }
    }
}

/// A one-word, `Copy` handle to a bump arena borrowed for `'a`. [`Arena::put`] returns a
/// reference tied to that borrow. [`crate::BucketBuilder`] uses the handle to grow
/// its scratch buffer while staging items.
///
/// # Why the brand is the borrow's lifetime
///
/// An arena buffer may grow through any `Arena<'a>`, even when a different arena supplied
/// its storage. That is sound because:
///
/// 1. **An arena container never frees, shrinks, or calls `grow` through the arena.** Its
///    `Drop` runs element destructors only, and no block is ever handed back to an allocator,
///    so never to one that did not make it. Growth first asks the arena it was handed to
///    extend the block in place (see [`BrandedBump::try_extend_top`] and
///    `RawParts::try_grow_in_bump`), and otherwise allocates a fresh block and copies. The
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
/// `'a`. [`Arena::put_str`] can likewise return an arena copy as `&'a str`.
/// A longer arena is passed where a shorter one is wanted by
/// `Arena::of(arena.bump())` (a [`Bump`] is covariant). A generative [`with_brand`] brand stays
/// what [`crate::cap::BrandedVecIdx`] and [`crate::ArenaBase`] use, where the identity of one
/// allocator matters.
///
/// A reference returned by [`Arena::put`] cannot outlive the arena borrow:
///
/// ```compile_fail
/// use blaze_own::{Arena, Erased, Inline};
///
/// let value = {
///     let inline = Inline::<256>::new();
///     let erased = Erased::new(&inline);
///     let arena = Arena::of_frame(&erased);
///     arena.put(1u32)
/// }; // error: `erased` does not live long enough
/// assert_eq!(*value, 1);
/// ```
///
/// Nor can a string copied into the arena outlive it:
///
/// ```compile_fail
/// use blaze_own::{Arena, Erased, Inline};
///
/// let frozen: &str = {
///     let inline = Inline::<256>::new();
///     let erased = Erased::new(&inline);
///     let arena = Arena::of_frame(&erased);
///     arena.put_str("a")
/// }; // error: `erased` does not live long enough
/// assert_eq!(frozen, "a");
/// ```
///
/// The same code with the arena outside the block compiles:
///
/// ```
/// use blaze_own::{Arena, Erased, Inline};
///
/// let inline = Inline::<256>::new();
/// let erased = Erased::new(&inline);
/// let frozen: &str = {
///     let arena = Arena::of_frame(&erased);
///     arena.put_str("a")
/// };
/// assert_eq!(frozen, "a");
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
    /// in bulk), so a `T` that needs drop is refused at compile time.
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
        const { assert!(!core::mem::needs_drop::<T>(), "Arena::put: T must not need drop") };
        self.try_place(value)
    }

    /// Shared placement for [`Arena::try_put`] and [`Bump::alloc_val`].
    #[inline]
    fn try_place<T>(self, value: T) -> Result<&'a mut T, Refused<T>> {
        let layout = Layout::new::<T>();
        if layout.size() == 0 {
            // SAFETY: dangling::<T> is non-null and aligned even for over-aligned T.
            // Moving value initializes the slot and the empty byte range aliases no storage.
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
    /// time, as in [`Arena::put`].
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
        const { assert!(!core::mem::needs_drop::<T>(), "Arena::put_slice_clone: T must not need drop") };
        self.try_place_iter(items.iter().cloned())
    }

    /// The items of a known-length iterator in the arena, for `'a`, in order. A `T` that needs
    /// drop is refused at compile time, as in [`Arena::put`].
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
        const { assert!(!core::mem::needs_drop::<T>(), "Arena::put_iter: T must not need drop") };
        self.try_place_iter(items)
    }

    /// Places the exact number of items promised by the iterator.
    #[track_caller]
    fn try_place_iter<T, It>(self, items: It) -> Result<&'a mut [T], AllocFailure>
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
    /// ([`crate::alloc_ref::Describe::refusal`]).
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
        // SAFETY: the caller supplies len exclusive, aligned slots. The guard counts
        // only initialized slots, so this index is in bounds and still vacant.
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
