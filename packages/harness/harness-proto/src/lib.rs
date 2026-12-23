//! The one schema harness speaks: between `harnessd` and every client (the native app's daemon link, the TUI and CLI,
//! the Bun ts kernel in `mcp/`), and in every chat's log. One version, [`SCHEMA`], for all of it.
//!
//! - [`cbor`]: deterministic CBOR, the only encoding: map keys sorted by their encoded bytes, shortest integers and
//!   floats, definite lengths only, and an integral float written as the integer it is (dCBOR's numeric reduction), so
//!   Rust and the kernel's JavaScript write the same bytes for the same value.
//! - [`frame`]: the socket's frames, `[type u8][len u32 BE][payload]`: [`frame::T_CBOR`] a message ([`msg::Up`] from a
//!   client, [`msg::Down`] from the daemon), [`frame::T_EVENT`] a chat event ([`event::Event`]), [`frame::T_DATA`] raw
//!   terminal bytes. Every connection starts with the client's [`msg::Up::Hello`] naming [`SCHEMA`]; the daemon answers
//!   with its own [`msg::Down::Hello`], or an error naming both versions, and closes.
//! - [`event`]: a chat's agent-neutral events (the table is in packages/harness/harness/src/chat/mod.rs).
//! - [`log`]: a chat's log, `objects/<id>/chat`: [`log::MAGIC`], then the [`frame::T_EVENT`] frames the socket carried,
//!   appended. A replay sends a log's frames as they are, so it is the same bytes as the live feed.
//! - [`migrate`]: the one-time conversion of a chat log from the NDJSON of before [`SCHEMA`] 1, as a sans-IO step list the
//!   daemon performs at start, proven by an exhaustive crash test.
//!
//! - [`browser`]: the embedded browser host's messages (harness-browser): its socket's for the kernel, its Mach
//!   channel's for the app.
//!
//! Every module is sans-IO and on bstd: each type holds its text in the allocator it was built or read in, and
//! implements `blaze_data::ToValue` and `blaze_data::FromValue` in the wire shape serde's derive gave it before
//! (`wire`); a driver (the daemon, a client, the app) does the reading and writing of sockets and files.
//!
//! The kernel mirrors these types once, in `mcp/src/wire.ts`, and `mcp/src/wire.test.ts` round-trips this crate's
//! fixtures (`fixtures/`, checked by this crate's `fixtures_are_current` test) through it byte for byte.
#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::std_use)]

pub mod browser;
pub mod cbor;
pub mod event;
#[cfg(test)]
mod fixtures;
pub mod frame;
pub mod log;
pub mod migrate;
pub mod msg;
pub mod peek;
mod wire;

pub use wire::{opt_text, text, texts};

/// The schema's version: in every connection's hello and in every chat log's [`log::MAGIC`]. A change to any type here
/// that an older reader would decode differently bumps it (and the log magic with it, which makes the daemon convert old
/// logs at start, as [`migrate`] does for NDJSON).
pub const SCHEMA: u32 = 1;

use core::alloc::Allocator;
use core::slice::{Iter, IterMut, SliceIndex};
use blaze_data::{Cursor, FromValue, ShapeError, ToValue, Value};
use blaze_own::{AllocFailure, CloneIn, DefaultIn, DropWith, Erased, Refused, cap, replace_linear};

/// A protocol list that can outlive the decoding scope or cross a thread boundary.
/// Its grant travels with it. Only this owner can grow or free the underlying buffer.
pub struct OwnedVec<T, A: Allocator> {
    values: cap::Vec<T>,
    alloc: A,
}

impl<T, A: Allocator> Drop for OwnedVec<T, A> {
    #[blaze::consumes]
    fn drop(&mut self) {
        let storage = Erased::new(&self.alloc);
        replace_linear(&mut self.values, cap::Vec::new()).drop_with(storage.handle());
    }
}

impl<T, A: Allocator> OwnedVec<T, A> {
    pub fn new_in(alloc: A) -> Self {
        Self { values: cap::Vec::new(), alloc }
    }

    pub fn try_with_capacity_in(capacity: usize, alloc: A) -> Result<Self, AllocFailure> {
        let storage = Erased::new(&alloc);
        let values = with alloc = storage.handle() { cap::Vec::try_with_capacity(capacity) }?;
        Ok(Self { values, alloc })
    }

    pub fn with_capacity_in(capacity: usize, alloc: A) -> Self {
        let storage = Erased::new(&alloc);
        let values = with alloc = storage.handle() { cap::Vec::with_capacity(capacity) };
        Self { values, alloc }
    }

    pub fn allocator(&self) -> &A {
        &self.alloc
    }

    pub fn as_slice(&self) -> &[T] {
        self.values.as_slice()
    }

    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.values.as_mut_slice()
    }

    pub fn len(&self) -> usize {
        self.values.len()
    }

    pub fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    pub fn iter(&self) -> Iter<'_, T> {
        self.as_slice().iter()
    }

    pub fn iter_mut(&mut self) -> IterMut<'_, T> {
        self.as_mut_slice().iter_mut()
    }

    pub fn get<I: SliceIndex<[T]>>(&self, index: I) -> Option<&I::Output> {
        self.as_slice().get(index)
    }

    pub fn get_mut<I: SliceIndex<[T]>>(&mut self, index: I) -> Option<&mut I::Output> {
        self.as_mut_slice().get_mut(index)
    }

    pub fn first(&self) -> Option<&T> {
        self.as_slice().first()
    }

    pub fn last(&self) -> Option<&T> {
        self.as_slice().last()
    }

    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> {
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() { self.values.try_reserve(additional) }
    }

    pub fn remove_shift(&mut self, index: usize) -> Option<T> {
        (index < self.len()).then(|| self.values.remove_shift(index))
    }

    pub fn try_push(&mut self, value: T) -> Result<(), Refused<T>> {
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() { self.values.try_push(value) }
    }

    pub fn push(&mut self, value: T) {
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() { self.values.push(value) }
    }

    pub fn try_push_front(&mut self, value: T) -> Result<(), Refused<T>> {
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() { self.values.try_insert_shift(0, value) }
    }

    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.values.retain_mut(|value| keep(value));
    }

    pub fn truncate(&mut self, len: usize) {
        self.values.truncate(len);
    }

    pub fn clear(&mut self) {
        self.values.clear();
    }
}

impl<T: CloneIn<B>, A: Allocator, B: Allocator + Clone> CloneIn<B> for OwnedVec<T, A> {
    type In = OwnedVec<T::In, B>;

    fn try_clone_in(&self, alloc: B) -> Result<Self::In, AllocFailure> {
        let mut copy = OwnedVec::try_with_capacity_in(self.len(), alloc.clone())?;
        for item in self {
            let cloned = item.try_clone_in(alloc.clone())?;
            copy.try_push(cloned).map_err(|refused| refused.why)?;
        }
        Ok(copy)
    }
}

impl<T: Clone, A: Allocator> OwnedVec<T, A> {
    pub fn try_from_slice_in(values: &[T], alloc: A) -> Result<Self, AllocFailure> {
        let storage = Erased::new(&alloc);
        let values = with alloc = storage.handle() { cap::Vec::try_from_slice(values) }?;
        Ok(Self { values, alloc })
    }

    pub fn from_slice_in(values: &[T], alloc: A) -> Self {
        let storage = Erased::new(&alloc);
        let values = with alloc = storage.handle() { cap::Vec::from_slice(values) };
        Self { values, alloc }
    }

    pub fn try_extend_from_slice(&mut self, values: &[T]) -> Result<(), AllocFailure> {
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() { self.values.try_extend_from_slice(values) }
    }

    pub fn extend_from_slice(&mut self, values: &[T]) {
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() { self.values.extend_from_slice(values) }
    }
}

impl<T, A: Allocator> Extend<T> for OwnedVec<T, A> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, iter: I) {
        let storage = Erased::new(&self.alloc);
        with alloc = storage.handle() { self.values.extend_from_iter(iter) }
    }
}

impl<T, A: Allocator> AsRef<[T]> for OwnedVec<T, A> {
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T: Clone, A: Allocator + Clone> Clone for OwnedVec<T, A> {
    fn clone(&self) -> Self {
        Self::from_slice_in(self.as_slice(), self.alloc.clone())
    }
}

impl<T: core::fmt::Debug, A: Allocator> core::fmt::Debug for OwnedVec<T, A> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T: PartialEq, A: Allocator, R: AsRef<[T]> + ?Sized> PartialEq<R> for OwnedVec<T, A> {
    fn eq(&self, other: &R) -> bool {
        self.as_slice() == other.as_ref()
    }
}

impl<T: Eq, A: Allocator> Eq for OwnedVec<T, A> {}

impl<'a, T, A: Allocator> IntoIterator for &'a OwnedVec<T, A> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Keeps the allocation and any unconsumed elements alive until the iterator drops.
pub struct IntoItems<T, A: Allocator>(OwnedVec<T, A>);

impl<T, A: Allocator> Iterator for IntoItems<T, A> {
    type Item = T;
    fn next(&mut self) -> Option<T> {
        self.0.values.pop()
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.0.len(), Some(self.0.len()))
    }
}

impl<T, A: Allocator> IntoIterator for OwnedVec<T, A> {
    type Item = T;
    type IntoIter = IntoItems<T, A>;
    fn into_iter(mut self) -> Self::IntoIter {
        self.as_mut_slice().reverse();
        IntoItems(self)
    }
}

impl<T, A: Allocator> DefaultIn<A> for OwnedVec<T, A> {
    fn try_default_in(alloc: A) -> Result<Self, AllocFailure> {
        Ok(Self::new_in(alloc))
    }
}

impl<A: Allocator + Clone, B: Allocator, T: ToValue<A>> ToValue<A> for OwnedVec<T, B> {
    fn to_value(&self, alloc: A) -> Value<A> {
        self.as_slice().to_value(alloc)
    }
}

impl<A: Allocator + Clone, T: FromValue<A>> FromValue<A> for OwnedVec<T, A> {
    fn from_value(c: &Cursor<'_, '_, A>) -> Result<Self, ShapeError<A>> {
        let capacity = c.list()?.len().min(wire::INITIAL_ENTRIES);
        let mut out = Self::try_with_capacity_in(capacity, c.alloc().clone())
            .map_err(|error| c.invalid("protocol list", &error))?;
        c.each(|item| {
            out.try_push(item.get()?).map_err(|refused| item.invalid("protocol list entry", &refused.why))
        })?;
        Ok(out)
    }
}

#[cfg(test)]
mod owned_tests {
    use super::OwnedVec;
    use blaze_own::testing::{Counting, FailAt, TestHeap};
    use blaze_own::{CloneIn, String};
    use core::cell::Cell;

    #[test]
    fn partial_iteration_releases_only_unconsumed_values() {
        struct Item<'a>(usize, &'a Cell<usize>);
        impl Drop for Item<'_> {
            fn drop(&mut self) {
                self.1.set(self.1.get() + 1);
            }
        }
        let drops = Cell::new(0);
        let mut items = OwnedVec::new_in(TestHeap);
        items.extend((0..3).map(|index| Item(index, &drops)));
        let mut iter = items.into_iter();
        let first = iter.next();
        assert_eq!(first.as_ref().map(|item| item.0), Some(0));
        drop(iter);
        assert_eq!(drops.get(), 2);
        drop(first);
        assert_eq!(drops.get(), 3);
    }

    #[test]
    fn nested_clone_refusal_releases_the_prefix() -> Result<(), blaze_own::AllocFailure> {
        let source = OwnedVec::from_slice_in(
            &[String::from_str_in("first", TestHeap), String::from_str_in("second", TestHeap)],
            TestHeap,
        );
        let counting = Counting::new(TestHeap);
        // The list and its first string succeed. The second string is refused.
        let failing = FailAt::at(&counting, 2);
        assert!(source.try_clone_in(&failing).is_err());
        counting.assert_empty();
        let retry = source.try_clone_in(&failing)?;
        assert!(retry.iter().map(String::as_str).eq(["first", "second"]));
        drop(retry);
        counting.assert_empty();
        Ok(())
    }

    #[test]
    fn failed_reserve_preserves_wire_bytes() {
        let mut bytes = OwnedVec::from_slice_in(b"wire", TestHeap);
        assert!(bytes.try_reserve(usize::MAX).is_err());
        assert_eq!(bytes.as_slice(), b"wire");
    }
}
