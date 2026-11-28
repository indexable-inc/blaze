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
/// holding a brand value may store `PhantomData<Brand<'id>>`.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Brand<'id>(PhantomData<fn(&'id ()) -> &'id ()>);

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
pub fn with_brand<R>(f: impl for<'id> FnOnce(Brand<'id>) -> R) -> R {
    f(Brand(PhantomData))
}
