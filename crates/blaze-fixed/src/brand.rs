//! Zero-sized invariant lifetime branding ([`Brand`], [`with_brand`]).
//!
//! Two scopes entered via [`with_brand`] produce distinct `'id` lifetimes that the borrow checker
//! can never unify. Pairing handles, leases, or unmanaged containers with `Brand<'id>` statically
//! proves at compile time that they can only be used with the exact ring, allocator, or arena that
//! created them.

use core::{fmt, marker::PhantomData, mem::size_of};

/// Zero-sized invariant lifetime brand.
///
/// Constructible only inside [`with_brand`]; empty branded containers that need invariance without
/// holding a brand value may store [`Brand::PHANTOM`] or `PhantomData<Brand<'id>>`.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Brand<'id>(PhantomData<fn(&'id ()) -> &'id ()>);

impl<'id> Brand<'id> {
    /// Zero-sized invariant brand marker for empty branded containers (e.g. `FrameVec`,
    /// `FrameDeque`, `IntoIter`) that hold no allocation yet and cannot outlive `'id`.
    pub const PHANTOM: Brand<'id> = Brand(PhantomData);

    /// The brand of an arena borrowed for `'id`: the borrow's own lifetime, not a generative one.
    ///
    /// # Safety
    ///
    /// The brand must be paired with a borrowed bump arena whose allocated blocks stay live for
    /// all of `'id` and are never individually freed or reclaimed through a shared borrow.
    #[inline(always)]
    pub const unsafe fn of_arena_borrow() -> Brand<'id> {
        Brand(PhantomData)
    }
}

const _: () = assert!(size_of::<Brand<'_>>() == 0);

impl fmt::Debug for Brand<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Brand")
    }
}

/// Enters a generative scope with a fresh, unforgeable invariant [`Brand<'id>`].
///
/// The higher-ranked `for<'id>` bound guarantees that two calls to `with_brand` yield distinct
/// lifetimes `'id1` and `'id2` that can never be unified at compile time.
#[inline]
pub fn with_brand<#[blaze::linear] R>(#[blaze::consumes] f: impl for<'id> FnOnce(Brand<'id>) -> R) -> R {
    f(Brand(PhantomData))
}
