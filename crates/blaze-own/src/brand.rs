//! Invariant lifetime branding ([`Brand`], [`with_brand`]), branded allocator capabilities
//! ([`BrandedAlloc`], [`BrandedBump`]), and contextual teardown ([`DropWith`]).
//!
//! See `docs/v2/plan/design/drop-with.md` for the full design.

use core::mem::DropGuard;

pub use blaze_fixed::{Brand, with_brand};

use crate::BumpAlloc;

/// An allocator `A` paired with a unique invariant [`Brand<'id>`].
///
/// Used with [`UnmanagedVec<'id, T, I>`](crate::UnmanagedVec) and
/// [`UnmanagedString<'id, I>`](crate::UnmanagedString) so every growth, shrink, and
/// [`DropWith`] teardown is statically tied to the allocator instance that owns the backing block.
/// Marked `#[blaze::capability]` so `#![blaze::sans_io]` ADTs cannot store it as a field and
/// must accept `&BrandedAlloc<'id, A>` as a method argument instead.
#[blaze::capability]
#[derive(Clone, Copy, Debug)]
pub struct BrandedAlloc<'id, A> {
    alloc: A,
    brand: Brand<'id>,
}

impl<'id, A> BrandedAlloc<'id, A> {
    /// Pairs `alloc` with `brand`.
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

/// A bulk-reclaimed bump/frame arena `A` paired with a unique invariant [`Brand<'id>`].
///
/// Individual allocations made through a `BrandedBump` are never deallocated one by one: the
/// arena reclaims all of them in O(1) when reset or dropped. Construction requires
/// [`BumpAlloc`], preventing general-purpose heap allocators from being wrapped here and leaking
/// old slices on growth. Marked `#[blaze::capability]` so `#![blaze::sans_io]` ADTs cannot store
/// it as a field and must accept `&BrandedBump<'id, A>` as a method argument instead.
#[blaze::capability]
#[derive(Clone, Copy, Debug)]
pub struct BrandedBump<'id, A> {
    alloc: A,
    brand: Brand<'id>,
}

impl<'id, A: BumpAlloc> BrandedBump<'id, A> {
    /// Pairs a bulk-reclaimed bump/frame allocator `alloc` with `brand`.
    #[inline]
    pub const fn new(alloc: A, brand: Brand<'id>) -> Self {
        Self { alloc, brand }
    }
}

impl<'id, A> BrandedBump<'id, A> {
    /// The underlying bump/frame allocator.
    #[inline]
    pub const fn alloc(&self) -> &A {
        &self.alloc
    }

    /// The invariant brand identifying this arena scope.
    #[inline]
    pub const fn brand(&self) -> Brand<'id> {
        self.brand
    }

    /// Unwraps and returns the underlying bump/frame allocator.
    #[inline]
    pub fn into_inner(self) -> A {
        self.alloc
    }
}

/// Contextual teardown for unmanaged or linear types.
///
/// Unlike [`Drop`], `DropWith` receives an external capability or context `C` (such as
/// `&BrandedAlloc<'id, A>`, `&GpuDevice<'dev>`, or `&mut Slab<'s>`) without storing it inside the
/// value. Under blaze's linear-type checker (`docs/v2/plan/design/drop-with.md`), a
/// `#[blaze::linear]` value implementing `DropWith<C>` is torn down automatically whenever exactly
/// one live, unborrowed binding of type `C` is in scope.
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
        let _guard = DropGuard::new(second, move |s| s.drop_with(cx));
        first.drop_with(cx);
    }
}
