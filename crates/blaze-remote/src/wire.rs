//! Little-endian fields of the bucket's objects. Missing or incomplete fields return `None`.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use core::{alloc::Allocator, fmt, ops::Deref};

use blaze_ids::ContentId;
use blaze_own::Vec;

use crate::trust::Why;

pub(crate) fn field<const N: usize>(bytes: &[u8], at: usize) -> Option<[u8; N]> {
    let source = bytes.get(at..)?.get(..N)?;
    let mut field = [0; N];
    field.copy_from_slice(source);
    Some(field)
}

pub(crate) fn u32_at(bytes: &[u8], at: usize) -> Option<u32> {
    field(bytes, at).map(u32::from_le_bytes)
}

pub(crate) fn u64_at(bytes: &[u8], at: usize) -> Option<u64> {
    field(bytes, at).map(u64::from_le_bytes)
}

pub(crate) fn id_at(bytes: &[u8], at: usize) -> Option<ContentId> {
    field(bytes, at).map(ContentId)
}

pub(crate) fn key_at(bytes: &[u8], at: usize) -> Option<[u8; 32]> {
    field(bytes, at)
}

pub(crate) fn sig_at(bytes: &[u8], at: usize) -> Option<[u8; 64]> {
    field(bytes, at)
}

#[cfg(feature = "sign")]
pub(crate) fn put_u32<A: Allocator>(out: &mut Vec<u8, A>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[cfg(feature = "sign")]
pub(crate) fn put_u64<A: Allocator>(out: &mut Vec<u8, A>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}

/// A digest's 64 hex digits, as a name or a message shows it: written straight into whatever
/// formats it, no text made.
pub(crate) fn hex(id: &ContentId) -> blaze_hex::Hex<'_> {
    blaze_hex::Hex(&id.0)
}

/// A list of at most `MOST` items in `A`: the one bound an encoder and its decoder share. A
/// value that a decoder would refuse cannot be built (rule 76, correct by construction), so every
/// value that exists round-trips. Read as a slice.
pub struct Bounded<T, const MOST: usize, A: Allocator>(Vec<T, A>);

impl<T, const MOST: usize, A: Allocator> Bounded<T, MOST, A> {
    /// `items`, or [`Why::TooMany`] when there are more than `MOST`.
    pub fn new(items: Vec<T, A>) -> Result<Bounded<T, MOST, A>, Why> {
        let count = crate::wide(items.len());
        Self::within_limit(items).ok_or(Why::TooMany { count, most: crate::wide(MOST) })
    }

    pub(crate) fn within_limit(items: Vec<T, A>) -> Option<Self> {
        if items.len() <= MOST { Some(Bounded(items)) } else { None }
    }

    /// No items, in `alloc`.
    pub fn empty(alloc: A) -> Bounded<T, MOST, A> {
        Bounded(Vec::new_in(alloc))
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
