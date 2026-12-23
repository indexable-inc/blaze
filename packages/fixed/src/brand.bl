//! Zero-sized invariant lifetime branding ([`Brand`], [`with_brand`]).
//!
//! Two scopes entered via [`with_brand`] produce distinct `'id` lifetimes that the borrow checker
//! can never unify. An API that assigns a fresh lifetime to each arena can use invariance to
//! keep handles from different scopes apart.

use core::{fmt, marker::PhantomData, mem::size_of};

/// Zero-sized invariant lifetime brand.
///
/// [`with_brand`] introduces a fresh lifetime. Because [`Brand::PHANTOM`] is public, a
/// brand value alone cannot prove that an arena is live or identify a specific allocator.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Brand<'id>(PhantomData<fn(&'id ()) -> &'id ()>);

impl<'id> Brand<'id> {
    /// Zero-sized invariant marker for empty containers that hold no allocation yet
    /// but must still carry the brand `'id`.
    pub const PHANTOM: Brand<'id> = Brand(PhantomData);

    /// The brand of an arena borrowed for `'id`: the borrow's own lifetime, not a generative one.
    ///
    /// # Safety
    ///
    /// The brand must be paired with a borrowed bump arena whose allocated blocks stay live for
    /// all of `'id` and are never individually freed or reclaimed through a shared borrow.
    #[inline(always)]
    #[expect(unsafe_code, reason = "callers must uphold the borrowed arena lifetime contract")]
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

/// Enters a generative scope with a fresh lifetime for the invariant [`Brand<'id>`].
///
/// The higher-ranked `for<'id>` bound guarantees that two calls to `with_brand` yield distinct
/// lifetimes `'id1` and `'id2` that can never be unified at compile time.
#[inline]
pub fn with_brand<#[blaze::linear] R>(#[blaze::consumes] f: impl for<'id> FnOnce(Brand<'id>) -> R) -> R {
    f(Brand(PhantomData))
}
