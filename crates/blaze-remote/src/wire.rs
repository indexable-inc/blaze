//! Little-endian fields of the bucket's objects. Every decoder checks an object's whole length
//! before it reads a field, so these index without a further check.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::{alloc::Allocator, fmt, ops::Deref};

use blaze_ids::ContentId;
use blaze_own::Vec;

use crate::trust::Why;

pub(crate) fn u32_at(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("4 bytes"))
}

pub(crate) fn u64_at(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().expect("8 bytes"))
}

pub(crate) fn id_at(bytes: &[u8], at: usize) -> ContentId {
    ContentId(bytes[at..at + 32].try_into().expect("32 bytes"))
}

pub(crate) fn key_at(bytes: &[u8], at: usize) -> [u8; 32] {
    bytes[at..at + 32].try_into().expect("32 bytes")
}

pub(crate) fn sig_at(bytes: &[u8], at: usize) -> [u8; 64] {
    bytes[at..at + 64].try_into().expect("64 bytes")
}

pub(crate) fn put_u32<A: Allocator>(out: &mut Vec<u8, A>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

pub(crate) fn put_u64<A: Allocator>(out: &mut Vec<u8, A>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}

/// Bytes as lowercase hex, written straight into whatever formats it: no text is made.
#[derive(Clone, Copy)]
pub(crate) struct Hex<'b>(pub(crate) &'b [u8]);

impl fmt::Display for Hex<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

/// A digest's 64 hex digits, as a name or a message shows it.
pub(crate) fn hex(id: &ContentId) -> Hex<'_> {
    Hex(&id.0)
}

/// A list of at most `MOST` items in `A`: the one bound an encoder and its decoder share. A
/// value that a decoder would refuse cannot be built (rule 76, correct by construction), so every
/// value that exists round-trips. Read as a slice.
pub struct Bounded<T, const MOST: usize, A: Allocator>(Vec<T, A>);

impl<T, const MOST: usize, A: Allocator> Bounded<T, MOST, A> {
    /// `items`, or [`Why::TooMany`] when there are more than `MOST`.
    pub fn new(items: Vec<T, A>) -> Result<Bounded<T, MOST, A>, Why> {
        if items.len() > MOST {
            return Err(Why::TooMany { count: items.len() as u64, most: MOST as u64 });
        }
        Ok(Bounded(items))
    }

    /// No items, in `alloc`.
    pub fn empty(alloc: A) -> Bounded<T, MOST, A> {
        Bounded(Vec::new_in(alloc))
    }

    pub fn into_vec(self) -> Vec<T, A> {
        self.0
    }
}

// By hand, not derived: a derive would ask the allocator for `PartialEq` and `Debug`.
impl<T: Clone, const MOST: usize, A: Allocator + Clone> Clone for Bounded<T, MOST, A> {
    fn clone(&self) -> Bounded<T, MOST, A> {
        Bounded(self.0.clone())
    }
}

impl<T: PartialEq, const MOST: usize, A: Allocator> PartialEq for Bounded<T, MOST, A> {
    fn eq(&self, other: &Bounded<T, MOST, A>) -> bool {
        self.0.as_slice() == other.0.as_slice()
    }
}

impl<T: Eq, const MOST: usize, A: Allocator> Eq for Bounded<T, MOST, A> {}

impl<T: fmt::Debug, const MOST: usize, A: Allocator> fmt::Debug for Bounded<T, MOST, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.0.iter()).finish()
    }
}

impl<T, const MOST: usize, A: Allocator> Deref for Bounded<T, MOST, A> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.0
    }
}

impl<'a, T, const MOST: usize, A: Allocator> IntoIterator for &'a Bounded<T, MOST, A> {
    type Item = &'a T;
    type IntoIter = core::slice::Iter<'a, T>;

    fn into_iter(self) -> core::slice::Iter<'a, T> {
        self.0.iter()
    }
}
