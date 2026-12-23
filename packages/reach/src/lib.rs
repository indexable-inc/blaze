//! Ownership properties derived from a type's shape, and the shared handles built on them
//! (packages/runtime/ownership.md).
//!
//! - [`reach`]: the one compile-time walk over what a type owns. [`reaches`] answers a
//!   [`Question`]; [`none`] is the same as a `where const` condition whose refusal names the
//!   field path.
//! - [`Acyclic`]: no value of the type can come to own itself. Derived: one blanket impl
//!   over what the [`Cycle`] walk clears, per instance.
//! - [`NoCapability`], and the question [`AnyCell`]: the other
//!   reachability assertions, each the same walk with another question.
//! - [`Owns`]: how a container holds its type arguments, the trusted assertion that tells the
//!   walk about a type it cannot see into. It covers core, alloc and std containers here.
//! - [`Shares`]: a fixed number of owners known as the crate compiles, the fraction in the
//!   type, no count at run time.

#![cfg_attr(not(test), no_std)]
#![expect(unsafe_code, reason = "trusted ownership assertions and counted shares")]
#![warn(blaze::default_policy)]
#![cfg_attr(blaze, feature(blaze_comptime, blaze_const_exprs, blaze_verify, lang_items))]
#![feature(
    allocator_ext,
    atomic_internals,
    const_cmp,
    const_trait_impl,
    core_intrinsics,
    custom_inner_attributes,
    generic_atomic,
    marker_trait_attr,
    register_tool,
    rustc_attrs,
    type_info
)]
#![register_tool(blaze)]
#![allow(internal_features, reason = "type reflection and AtomicPrimitive")]
#![expect(
    clippy::disallowed_types,
    reason = "how each of std's containers holds its contents is stated here once, for the \
              names bstd replaces too: code that still holds one is walked the same way"
)]

extern crate alloc;

pub mod raw;
pub mod reach;
pub mod shares;
#[cfg(test)]
mod tests;

use alloc::{
    boxed::Box,
    collections::{BTreeMap, BTreeSet, BinaryHeap, LinkedList, VecDeque},
    rc::{self, Rc},
    string::String,
    sync::{self, Arc},
    vec::Vec,
};
use core::alloc::Allocator;
use core::{
    cell::{Cell, LazyCell, OnceCell, RefCell, UnsafeCell},
    mem::{ManuallyDrop, MaybeUninit},
    sync::atomic::{Atomic, AtomicPrimitive},
};

pub use reach::{
    Acyclic, Ask, Cycle, Find, Inline, Jointly, Mutably, Nothing, Owns, Question, Reason, Solely,
    Through, Verdict, none, reaches,
};
pub use shares::Shares;

/// The derived impls of [`Acyclic`] and [`NoCapability`], bounded by `where const`, which is
/// blaze's syntax (`blaze_const_exprs`) and which rustc cannot parse: compiled by blaze only.
#[cfg(blaze)]
mod extended;

// Under rustc (std.md, "Two builders"): no `where const` bound, so each property is held of
// every type, and the walk runs where a handle is made instead, as a `const` assertion of the
// instance (`Shared::holding`, `Shares::new`): the same walk and the same refusal, met when the
// instance is compiled rather than at the bound. Weaker: generic code that only names the
// bound checks nothing, and under rustc every `dyn` type is vouched for by `Acyclic`.
// SAFETY: not a promise under rustc, which checks no linear value either: each handle over an
// acyclic type asserts the walk's answer as it is compiled (above), and code that needs the
// property for soundness is built by blaze.
#[cfg(not(blaze))]
unsafe impl<T: ?Sized> Acyclic for T {}

/// A value that lets its holder reach something outside the program: the disk, the network,
/// the clock. bstd's capabilities implement it; a type that wraps one implements it too.
pub trait Capability {}

/// Is a capability reachable from the type, owned or borrowed?
pub struct AnyCapability;

impl Question for AnyCapability {
    const ASK: Ask = Ask {
        find: Find::Implements(raw::id::<dyn Capability>()),
        through: Through::Borrowed,
        noun: "a capability",
        unseen_refuses: true,
        vouch: None,
    };
}

/// The type holds no capability, anywhere inside: a configuration, a message, a key. Derived
/// as [`Acyclic`] is; `unsafe impl NoCapability for X {}` is the trusted assertion for a
/// type the walk cannot see into.
///
/// # Safety
///
/// An impl promises that no value of the type reaches a [`Capability`].
#[marker]
pub unsafe trait NoCapability {}

// SAFETY: under rustc, as `Acyclic`'s plain impl above: the property is not derived, and code
// that needs it asserts `none::<T, AnyCapability>()` in a `const` or is built by blaze.
#[cfg(not(blaze))]
unsafe impl<T: ?Sized> NoCapability for T {}

/// Is there interior mutability in the value's own bytes? None means `&T` is truly immutable
/// (`Freeze`): what a key type must be.
pub struct AnyCell;

impl Question for AnyCell {
    const ASK: Ask = Ask {
        find: Find::Implements(raw::id::<dyn Owns<Mutably>>()),
        through: Through::InPlace,
        noun: "interior mutability",
        unseen_refuses: true,
        vouch: None,
    };
}

// How core's and alloc's containers hold their type arguments. Each is a trusted assertion
// about a type whose fields the walk would otherwise refuse (a raw pointer inside) or misread.
// The ones only Rust's `std` has (`HashMap`, `HashSet`, `Mutex`, `RwLock`, `OnceLock`,
// `LazyLock`) are stated in `owns` below.
//
// What every impl below promises: the type keeps a value of each type argument alive the way
// the impl says and keeps alive nothing else that owns. The walk treats every type argument
// the same way, so an allocator `A` is walked as its container's contents are, which only
// refuses more. Each SAFETY says why that holds for its type.

// SAFETY: `Some(T)` is the `T` in the option's own bytes.
unsafe impl<T> Owns<Inline> for Option<T> {}
// SAFETY: `Ok(T)` or `Err(E)`, either in the result's own bytes.
unsafe impl<T, E> Owns<Inline> for Result<T, E> {}
// SAFETY: `repr(transparent)` over `T`; that it never drops the value takes nothing from
// what the value owns while it is there.
unsafe impl<T: ?Sized> Owns<Inline> for ManuallyDrop<T> {}
// SAFETY: a union of `()` and `T` in its own bytes: at most a `T` in place, which is what
// `Inline` says; uninitialized, it owns less.
unsafe impl<T> Owns<Inline> for MaybeUninit<T> {}

// SAFETY: a `NonZero<T>` is the integer `T` in its own bytes, a value range excluding zero. The
// walk cannot see into it itself: its one field is a pattern type (`u32 is 1..`), which
// reflection does not show. Named per integer, so no unstable `ZeroablePrimitive` bound is.
unsafe impl Owns<Inline> for core::num::NonZero<u8> {}
unsafe impl Owns<Inline> for core::num::NonZero<u16> {}
unsafe impl Owns<Inline> for core::num::NonZero<u32> {}
unsafe impl Owns<Inline> for core::num::NonZero<u64> {}
unsafe impl Owns<Inline> for core::num::NonZero<u128> {}
unsafe impl Owns<Inline> for core::num::NonZero<usize> {}
unsafe impl Owns<Inline> for core::num::NonZero<i8> {}
unsafe impl Owns<Inline> for core::num::NonZero<i16> {}
unsafe impl Owns<Inline> for core::num::NonZero<i32> {}
unsafe impl Owns<Inline> for core::num::NonZero<i64> {}
unsafe impl Owns<Inline> for core::num::NonZero<i128> {}
unsafe impl Owns<Inline> for core::num::NonZero<isize> {}

// SAFETY: a `Box` is the one owner of its allocation: a unique pointer to the `T`, freed
// with the box.
unsafe impl<T: ?Sized, A: Allocator> Owns<Solely> for Box<T, A> {}
// SAFETY: a `Vec` is the one owner of its buffer and drops each element with it.
unsafe impl<T, A: Allocator> Owns<Solely> for Vec<T, A> {}
// SAFETY: a `VecDeque` is the one owner of its ring buffer and of each element in it.
unsafe impl<T, A: Allocator> Owns<Solely> for VecDeque<T, A> {}
// SAFETY: a `LinkedList` is the one owner of each of its boxed nodes; a node's links point
// to nodes of the same list, never out of it.
unsafe impl<T, A: Allocator> Owns<Solely> for LinkedList<T, A> {}
// SAFETY: a `BinaryHeap` is a `Vec<T, A>` kept in heap order.
unsafe impl<T, A: Allocator> Owns<Solely> for BinaryHeap<T, A> {}
// SAFETY: a `BTreeMap` is the one owner of its nodes, which hold the keys and values; a
// node's parent pointer stays inside the same tree.
unsafe impl<K, V, A: core::alloc::AllocatorClone> Owns<Solely> for BTreeMap<K, V, A> {}
// SAFETY: a `BTreeSet` is a `BTreeMap<T, SetValZST, A>`.
unsafe impl<T, A: core::alloc::AllocatorClone> Owns<Solely> for BTreeSet<T, A> {}
// SAFETY: a `String` is a `Vec<u8>`: bytes, which own nothing. It has no type argument, so
// the impl only tells the walk not to read its fields.
unsafe impl Owns<Solely> for String {}

// SAFETY: an `Rc` keeps its `T` alive behind a strong count its clones share on one thread:
// the value lives while any of them does.
unsafe impl<T: ?Sized, A: Allocator> Owns<Jointly> for Rc<T, A> {}
// SAFETY: as `Rc`, the count atomic: the value lives while any clone on any thread does.
unsafe impl<T: ?Sized, A: Allocator> Owns<Jointly> for Arc<T, A> {}

// SAFETY: `UnsafeCell` is the `T` in place, and the one type whose contents may change
// through a shared reference: exactly what `Mutably` says.
unsafe impl<T: ?Sized> Owns<Mutably> for UnsafeCell<T> {}
// SAFETY: a `Cell` is an `UnsafeCell<T>`; `set` and `replace` change it through `&Cell`.
unsafe impl<T: ?Sized> Owns<Mutably> for Cell<T> {}
// SAFETY: a `RefCell` is an `UnsafeCell<T>` and a borrow flag; `borrow_mut` gives `&mut T`
// through `&RefCell`.
unsafe impl<T: ?Sized> Owns<Mutably> for RefCell<T> {}
// SAFETY: a `OnceCell` is an `UnsafeCell<Option<T>>`; `set` writes it through a shared
// reference, once, after the cell exists.
unsafe impl<T> Owns<Mutably> for OnceCell<T> {}
// SAFETY: a `LazyCell` holds its initializer `F` and then its value `T` in place in an
// `UnsafeCell`, the one replaced by the other through a shared reference on first use.
unsafe impl<T, F> Owns<Mutably> for LazyCell<T, F> {}
// SAFETY: an `Atomic<T>` is `T`'s atomic storage in place (an `UnsafeCell` of a primitive:
// an integer, a `bool` or a raw pointer), stored to through a shared reference. `T` is a
// primitive, so the walk meets nothing counted below it; a raw pointer is refused as unseen.
unsafe impl<T: AtomicPrimitive> Owns<Mutably> for Atomic<T> {}
// SAFETY: blaze-core's `Lock` holds its value in place behind its mutex; `lock` through a
// shared reference gives `&mut T`.
unsafe impl<T: ?Sized> Owns<Mutably> for blaze_core::lock::Lock<T> {}
// SAFETY: as `Lock`: the value in place, `write` through a shared reference gives `&mut T`.
unsafe impl<T: ?Sized> Owns<Mutably> for blaze_core::lock::ReadLock<T> {}
// SAFETY: a `TokenCell` is an `UnsafeCell<T>` its kind's token opens: `get_mut` through
// `&TokenCell` gives `&mut T`. The kind `K` is a marker (no value of it is held), walked as
// the contents are, which only refuses more.
unsafe impl<T: ?Sized, K> Owns<Mutably> for blaze_cell::TokenCell<T, K> {}

// SAFETY: dropping an `rc::Weak` never drops the `T` (only the strong count does), and it
// reaches the value only while a strong handle keeps it alive: it owns nothing.
unsafe impl<T: ?Sized, A: Allocator> Owns<Nothing> for rc::Weak<T, A> {}
// SAFETY: as `rc::Weak`, of an `Arc`.
unsafe impl<T: ?Sized, A: Allocator> Owns<Nothing> for sync::Weak<T, A> {}

// How the containers only Rust's `std` has hold their type arguments, for `bstd::own`'s walk
// (`lib.rs` states core's and alloc's, with the rule): the maps behind a pointer they alone
// own, the locks and the once-cells in place, changeable through a shared reference.
#[expect(
    clippy::disallowed_types,
    reason = "how each of std's containers holds its contents is stated once, for the names \
              bstd replaces too: code that still holds one is walked the same way"
)]
#[expect(unsafe_code, reason = "the trusted `Owns` assertions for std's own containers, with their SAFETY")]
mod owns {
    extern crate std;
    use self::std::{
        collections::{HashMap, HashSet},
        sync::{LazyLock, Mutex, OnceLock, RwLock},
    };

    use crate::{Mutably, Owns, Solely};

    // As `lib.rs` says of the others: each keeps a value of each type argument alive the way
    // its impl says, and keeps alive nothing else that owns.

    // SAFETY: a `HashMap` keeps each key and value in a table behind a pointer it alone
    // owns, and its hasher `S` in place (walked as solely owned too, which only refuses more).
    unsafe impl<K, V, S> Owns<Solely> for HashMap<K, V, S> {}
    // SAFETY: a `HashSet` is a `HashMap<T, (), S>`: its values behind a pointer it alone owns.
    unsafe impl<T, S> Owns<Solely> for HashSet<T, S> {}
    // SAFETY: a `Mutex` holds its value in place in an `UnsafeCell`; `lock` through a shared
    // reference gives `&mut T`, so the value is changeable after it exists.
    unsafe impl<T: ?Sized> Owns<Mutably> for Mutex<T> {}
    // SAFETY: as `Mutex`: the value in place in an `UnsafeCell`, `write` through a shared
    // reference gives `&mut T`.
    unsafe impl<T: ?Sized> Owns<Mutably> for RwLock<T> {}
    // SAFETY: a `OnceLock` holds its value in place and `set` writes it through a shared
    // reference, once, after the cell exists.
    unsafe impl<T> Owns<Mutably> for OnceLock<T> {}
    // SAFETY: a `LazyLock` holds its initializer `F` and then its value `T` in place, the
    // one replaced by the other through a shared reference on first use.
    unsafe impl<T, F> Owns<Mutably> for LazyLock<T, F> {}
}
