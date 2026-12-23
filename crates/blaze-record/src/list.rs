//! A read-list's bytes. Every number is little-endian:
//!
//! ```text
//!  0  u64       the layout word, [`LAYOUT`]
//!  8  [u8; 32]  the base key the list is filed under
//! 40  u32       the note's length
//! 44  u32       how many reads
//! 48  the note, then each read: u32 length, its name
//! ```
//!
//! The **note** is bytes the filer keeps beside the reads (a goal's stable form): part of the
//! list's bytes, so of its answers' keys, and never read here. A read's **name** is its
//! filer's encoding of what was read; this crate compares and hashes it and no more.

#![blaze::sans_io]

use core::fmt;

use blaze_ids::ContentId;
use blaze_own::{Alloc, AllocFailure, cap::Vec};

/// The layout word of a read-list: `bzrecl`, then the layout's number in two digits. A change
/// to the bytes above takes the next number; [`ListRef::open`] refuses every other word.
pub const LAYOUT: u64 = u64::from_le_bytes(*b"bzrecl01");

const HEAD: usize = 8 + 32 + 4 + 4;

/// Why a read-list could not be appended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WriteError {
    Allocation(AllocFailure),
    NoteTooLong,
    NameTooLong,
    TooManyReads,
}

/// Append a read-list in iteration order. On error the original bytes are unchanged.
pub fn write_list<R: AsRef<[u8]>>(
    out: &mut Vec<u8>,
    base: &ContentId,
    note: &[u8],
    reads: impl IntoIterator<Item = R>,
) -> Result<(), WriteError> using alloc: Alloc<'_> {
    write_list_with(out, base, |append| append(note), reads)
}

/// Encode a note directly into the list. The callback can append chunks but
/// cannot overwrite the caller's prefix or the header. The first failed append
/// aborts the list even if the callback returns success.
pub fn write_list_with<R: AsRef<[u8]>>(
    out: &mut Vec<u8>,
    base: &ContentId,
    note: impl FnOnce(&mut dyn FnMut(&[u8]) -> Result<(), WriteError>) -> Result<(), WriteError>,
    reads: impl IntoIterator<Item = R>,
) -> Result<(), WriteError> using alloc: Alloc<'_> {
    let start = out.len();
    let result = (|| {
        out.try_extend_from_slice(&[0; HEAD]).map_err(WriteError::Allocation)?;
        let mut note_len = Ok(0_u32);
        let encoded = note(&mut |chunk| {
            note_len = note_len.and_then(|written| {
                let Ok(len) = u32::try_from(chunk.len()) else {
                    return Err(WriteError::NoteTooLong);
                };
                let next = written.checked_add(len).ok_or(WriteError::NoteTooLong)?;
                out.try_extend_from_slice(chunk).map_err(WriteError::Allocation)?;
                Ok(next)
            });
            note_len.map(|_| ())
        });
        let note_len = note_len?;
        encoded?;
        let mut count = 0_u32;
        for read in reads {
            let read = read.as_ref();
            count = count.checked_add(1).ok_or(WriteError::TooManyReads)?;
            let Ok(len) = u32::try_from(read.len()) else {
                return Err(WriteError::NameTooLong);
            };
            out.try_extend_from_slice(&len.to_le_bytes()).map_err(WriteError::Allocation)?;
            out.try_extend_from_slice(read).map_err(WriteError::Allocation)?;
        }
        // Only appends are possible after reserving the complete header.
        for (dst, byte) in out.iter_mut().skip(start).zip(header(base, note_len, count)) {
            *dst = byte;
        }
        Ok(())
    })();
    if result.is_err() {
        out.truncate(start);
    }
    result
}

fn header(base: &ContentId, note_len: u32, count: u32) -> [u8; HEAD] {
    let bytes = LAYOUT.to_le_bytes().into_iter()
        .chain(base.0)
        .chain(note_len.to_le_bytes())
        .chain(count.to_le_bytes());
    let mut out = [0; HEAD];
    for (dst, byte) in out.iter_mut().zip(bytes) {
        *dst = byte;
    }
    out
}

/// The read-list of `base` with no note and no reads, as [`write_list`] writes it.
pub fn empty_list(base: &ContentId) -> [u8; HEAD] {
    header(base, 0, 0)
}

/// Why bytes are not a read-list of the base asked for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListError {
    /// The layout word is this one, not [`LAYOUT`]: a previous or later layout, or bytes that
    /// are no read-list at all.
    Layout(u64),
    /// The bytes end inside the list.
    Short,
    /// A read-list filed under another base.
    OtherBase,
    /// Bytes past the last read.
    Trailing,
}

impl fmt::Display for ListError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            ListError::Layout(found) => {
                let [_, _, _, _, _, _, major, minor] = found.to_le_bytes();
                let [_, _, _, _, _, _, ours_major, ours_minor] = LAYOUT.to_le_bytes();
                match found.to_le_bytes().starts_with(b"bzrecl") && major.is_ascii_digit() && minor.is_ascii_digit()
                {
                    true => write!(
                        f,
                        "a read-list of layout {}{}, where this blaze reads layout {}{}",
                        char::from(major), char::from(minor), char::from(ours_major), char::from(ours_minor),
                    ),
                    false => write!(f, "not a read-list: its layout word is {found:#018x}"),
                }
            }
            ListError::Short => f.write_str("a read-list cut short"),
            ListError::OtherBase => f.write_str("the read-list of another base key"),
            ListError::Trailing => f.write_str("a read-list with bytes past its last read"),
        }
    }
}

fn take(bytes: &[u8], len: usize) -> Result<(&[u8], &[u8]), ListError> {
    if len > bytes.len() {
        return Err(ListError::Short);
    }
    Ok(bytes.split_at(len))
}

fn take_u32(bytes: &[u8]) -> Result<(u32, &[u8]), ListError> {
    let (word, rest) = take(bytes, 4)?;
    let Ok(word) = <[u8; 4]>::try_from(word) else { return Err(ListError::Short) };
    Ok((u32::from_le_bytes(word), rest))
}

fn take_name(bytes: &[u8]) -> Result<(&[u8], &[u8]), ListError> {
    let (len, after) = take_u32(bytes)?;
    let Ok(len) = usize::try_from(len) else { return Err(ListError::Short) };
    take(after, len)
}

/// A read-list, read in place.
#[derive(Clone, Copy, Debug)]
pub struct ListRef<'a> {
    note: &'a [u8],
    reads: &'a [u8],
    count: usize,
}

impl<'a> ListRef<'a> {
    /// The read-list in `bytes`, checked to be of this layout, of `base` and whole. Nothing
    /// is allocated.
    pub fn open(bytes: &'a [u8], base: &ContentId) -> Result<ListRef<'a>, ListError> {
        let (word, rest) = take(bytes, 8)?;
        let Ok(word) = <[u8; 8]>::try_from(word) else { return Err(ListError::Short) };
        let word = u64::from_le_bytes(word);
        if word != LAYOUT {
            return Err(ListError::Layout(word));
        }
        let (kept_base, rest) = take(rest, 32)?;
        if kept_base != base.0 {
            return Err(ListError::OtherBase);
        }
        let (note_len, rest) = take_u32(rest)?;
        let (count, rest) = take_u32(rest)?;
        let Ok(note_len) = usize::try_from(note_len) else { return Err(ListError::Short) };
        let (note, reads) = take(rest, note_len)?;
        let Ok(count) = usize::try_from(count) else { return Err(ListError::Short) };
        if count > reads.len() / 4 {
            return Err(ListError::Short);
        }
        let mut rest = reads;
        for _ in 0..count {
            (_, rest) = take_name(rest)?;
        }
        if !rest.is_empty() {
            return Err(ListError::Trailing);
        }
        Ok(ListRef { note, reads, count })
    }

    pub fn note(self) -> &'a [u8] {
        self.note
    }

    /// How many reads the list names.
    pub fn len(self) -> usize {
        self.count
    }

    pub fn is_empty(self) -> bool {
        self.count == 0
    }

    /// The name of each read, in the list's order.
    pub fn reads(self) -> Reads<'a> {
        Reads { rest: self.reads, left: self.count }
    }
}

/// The names of a list's reads.
#[derive(Clone, Debug)]
pub struct Reads<'a> {
    rest: &'a [u8],
    left: usize,
}

impl<'a> Iterator for Reads<'a> {
    type Item = &'a [u8];

    fn next(&mut self) -> Option<&'a [u8]> {
        if self.left == 0 {
            return None;
        }
        // ListRef::open already checked every length against these immutable bytes.
        let Ok((name, rest)) = take_name(self.rest) else { return None };
        self.left = self.left.checked_sub(1)?;
        self.rest = rest;
        Some(name)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, Some(self.left))
    }
}

impl ExactSizeIterator for Reads<'_> {}
