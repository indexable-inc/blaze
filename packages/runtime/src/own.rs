//! Ownership properties and counted handles.
//!
//! - [`Shared`] and [`LocalShared`]: counted handles. Over an acyclic type they hold a linear
//!   value ([`Shared::holding`]); the handle is then linear, copied with `share` and ended
//!   with `release`, which hands the value back from the last one.
//!
//! Which to use: borrow from a scope when the owners' lifetimes nest (the default); `Shares`
//! when their number is fixed; `Shared` over an acyclic type when it is not.

mod shared;

pub use blaze_reach::*;
pub use shared::{LocalShared, Released, Shared};

/// Is a [`Secret`](crate::keys::Secret) reachable from the type? For an event or a log record:
/// `const _: () = assert!(none::<Event, AnySecret>());`.
pub struct AnySecret;

impl Question for AnySecret {
    const ASK: Ask = Ask {
        find: Find::Type(raw::id::<crate::keys::Secret>()),
        through: Through::Borrowed,
        noun: "a secret",
        unseen_refuses: true,
        vouch: None,
    };
}

impl Capability for crate::io::Io {}
impl Capability for crate::fs::Fs {}
impl<#[blaze::linear] P: crate::fs::Rights> Capability for crate::fs::Dir<P> {}
impl<#[blaze::linear] P: crate::fs::Rights> Capability for crate::fs::File<P> {}
impl Capability for crate::net::Net {}
impl Capability for crate::clock::Clock {}
impl Capability for crate::rng::Rng {}
impl Capability for crate::env::Env {}
impl Capability for crate::args::Args {}
impl Capability for crate::host::Host {}
impl Capability for crate::mem::Mem {}
impl Capability for crate::keys::Keys {}
