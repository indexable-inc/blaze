//! The caller's buffers the core writes into: a list of [`Write`](crate::Write)s or
//! [`ObserveWrite`](crate::observe::ObserveWrite)s for the driver ([`Items`]), and bytes (a
//! message, a record, a placed body, an unwind entry, an image: [`Bytes`]), each in the
//! allocator the caller made it in.
//!
//! Pass a capability buffer together with its allocator for the duration of a write.
//! `alloc`'s `Vec` is accepted too, and only
//! while the drivers in blaze-launch-rt, blaze-cli, blaze-run, blaze-launcher and blaze-ladder
//! still pass one: its two impls below are the switch's old side (tools/switches.txt), deleted
//! when those callers hand a blaze-own `Vec` in an allocator they name.

use core::alloc::Allocator;

use blaze_own::{Alloc, cap::Vec as CapVec};

/// A list the core appends to.
pub trait Items<T> {
    fn push(&mut self, value: T);
}

/// Bytes the core appends to and patches in place: a growable `[u8]`.
pub trait Bytes {
    fn as_mut_slice(&mut self) -> &mut [u8];
    /// Reserves space for at least `additional` more bytes.
    fn reserve(&mut self, additional: usize);
    fn push(&mut self, byte: u8);
    fn extend_from_slice(&mut self, bytes: &[u8]);
    /// Shortens to `len` bytes; a longer `len` changes nothing.
    fn truncate(&mut self, len: usize);
    fn clear(&mut self);
    /// Makes it `len` bytes long, filling with `byte` where it grows.
    fn resize(&mut self, len: usize, byte: u8);
}

impl<T> Items<T> for (&mut CapVec<T>, Alloc<'_>) {
    fn push(&mut self, value: T) {
        with alloc = self.1 { self.0.push(value); }
    }
}

impl Bytes for (&mut CapVec<u8>, Alloc<'_>) {
    fn as_mut_slice(&mut self) -> &mut [u8] {
        self.0.as_mut_slice()
    }

    fn reserve(&mut self, additional: usize) {
        with alloc = self.1 { self.0.reserve(additional); }
    }

    fn push(&mut self, byte: u8) {
        with alloc = self.1 { self.0.push(byte); }
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) {
        with alloc = self.1 { self.0.extend_from_slice(bytes); }
    }

    fn truncate(&mut self, len: usize) {
        self.0.truncate(len);
    }

    fn clear(&mut self) {
        self.0.clear();
    }

    fn resize(&mut self, len: usize, byte: u8) {
        with alloc = self.1 { self.0.resize(len, byte); }
    }
}

impl<T, A: Allocator> Items<T> for blaze_own::Vec<T, A> {
    fn push(&mut self, value: T) {
        blaze_own::Vec::push(self, value);
    }
}

impl<A: Allocator> Bytes for blaze_own::Vec<u8, A> {
    fn reserve(&mut self, additional: usize) {
        blaze_own::Vec::reserve(self, additional);
    }

    fn as_mut_slice(&mut self) -> &mut [u8] {
        blaze_own::Vec::as_mut_slice(self)
    }

    fn push(&mut self, byte: u8) {
        blaze_own::Vec::push(self, byte);
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) {
        blaze_own::Vec::extend_from_slice(self, bytes);
    }

    fn truncate(&mut self, len: usize) {
        blaze_own::Vec::truncate(self, len);
    }

    fn clear(&mut self) {
        blaze_own::Vec::clear(self);
    }

    fn resize(&mut self, len: usize, byte: u8) {
        blaze_own::Vec::resize(self, len, byte);
    }
}

// The switch's old side: `alloc`'s vector, for the drivers not yet ported (module docs). Each
// call below names the vector's inherent method, which a type path takes before the trait's.
use alloc::vec::Vec as AllocVec;

impl<T, A: Allocator> Items<T> for AllocVec<T, A> {
    fn push(&mut self, value: T) {
        AllocVec::push(self, value);
    }
}

impl<A: Allocator> Bytes for AllocVec<u8, A> {
    fn reserve(&mut self, additional: usize) {
        AllocVec::reserve(self, additional);
    }

    fn as_mut_slice(&mut self) -> &mut [u8] {
        AllocVec::as_mut_slice(self)
    }

    fn push(&mut self, byte: u8) {
        AllocVec::push(self, byte);
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) {
        AllocVec::extend_from_slice(self, bytes);
    }

    fn truncate(&mut self, len: usize) {
        AllocVec::truncate(self, len);
    }

    fn clear(&mut self) {
        AllocVec::clear(self);
    }

    fn resize(&mut self, len: usize, byte: u8) {
        AllocVec::resize(self, len, byte);
    }
}
