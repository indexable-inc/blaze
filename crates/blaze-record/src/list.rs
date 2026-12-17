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

use core::alloc::Allocator;
use core::fmt;

use blaze_ids::ContentId;
use blaze_own::Vec as OwnVec;

/// The layout word of a read-list: `bzrecl`, then the layout's number in two digits. A change
/// to the bytes above takes the next number; [`ListRef::open`] refuses every other word.
pub const LAYOUT: u64 = u64::from_le_bytes(*b"bzrecl01");

const HEAD: usize = 8 + 32 + 4 + 4;
const NOTE_LEN_AT: usize = 8 + 32;
const COUNT_AT: usize = 8 + 32 + 4;

/// Appends to `out` the read-list of `base` whose reads are named `reads`, in that order.
/// If a length or count exceeds u32 or allocation fails, the appended bytes are
/// shorter than a header, so [`ListRef::open`] refuses them with [`ListError::Short`].
pub fn write_list<A: Allocator, R: AsRef<[u8]>>(
    out: &mut OwnVec<u8, A>,
    base: &ContentId,
    note: &[u8],
    reads: impl IntoIterator<Item = R>,
) {
    append_list(out, base, |out| {
        u32::try_from(note.len()).is_ok() && out.try_extend_from_slice(note).is_ok()
    }, reads);
}

/// As [`write_list`], for a note that is not bytes yet: `note` appends it to `out` (and does
/// nothing else to `out`), so it is encoded once, in place.
/// The same failure convention as [`write_list`] applies if the note truncates the header.
pub fn write_list_with<A: Allocator, R: AsRef<[u8]>>(
    out: &mut OwnVec<u8, A>,
    base: &ContentId,
    note: impl FnOnce(&mut OwnVec<u8, A>),
    reads: impl IntoIterator<Item = R>,
) {
    append_list(out, base, |out| {
        note(out);
        true
    }, reads);
}

fn append_list<A: Allocator, R: AsRef<[u8]>>(
    out: &mut OwnVec<u8, A>,
    base: &ContentId,
    note: impl FnOnce(&mut OwnVec<u8, A>) -> bool,
    reads: impl IntoIterator<Item = R>,
) {
    let start = out.len();
    // Publish the layout word only after the last name fits. Leave a short
    // suffix on failure so a previous complete list cannot stand for this one.
    if out.try_extend_from_slice(&[0; HEAD]).is_err() {
        return;
    }
    let body = out.len();
    let short = start + 1; // the placeholder already occupies HEAD bytes
    if !note(out) {
        out.truncate(short);
        return;
    }
    let Some(len) = out.len().checked_sub(body) else {
        out.truncate(short);
        return;
    };
    let Ok(note_len) = u32::try_from(len) else {
        out.truncate(short);
        return;
    };
    let mut count = 0_u32;
    for read in reads {
        let read = read.as_ref();
        let (Some(next), Ok(len)) = (count.checked_add(1), u32::try_from(read.len())) else {
            out.truncate(short);
            return;
        };
        if out.try_extend_from_slice(&len.to_le_bytes()).is_err()
            || out.try_extend_from_slice(read).is_err()
        {
            out.truncate(short);
            return;
        }
        count = next;
    }
    let mut bytes = empty_list(base);
    let Some(length) = bytes.get_mut(NOTE_LEN_AT..COUNT_AT) else {
        out.truncate(short);
        return;
    };
    length.copy_from_slice(&note_len.to_le_bytes());
    let Some(read_count) = bytes.get_mut(COUNT_AT..) else {
        out.truncate(short);
        return;
    };
    read_count.copy_from_slice(&count.to_le_bytes());
    if let Some(header) = out.as_mut_slice().get_mut(start..body) {
        header.copy_from_slice(&bytes);
    } else {
        out.truncate(short);
    }
}

/// The read-list of `base` with no note and no reads, as [`write_list`] writes it. Its bytes
/// are known from the base alone, so a filer whose work reads nothing keys its answer by them
/// ([`crate::AnswerKey`]) without filing a list or allocating one: one probe, and the answer a
/// lookup of the same list filed would find.
pub fn empty_list(base: &ContentId) -> [u8; HEAD] {
    let mut out = [0; HEAD];
    out[..8].copy_from_slice(&LAYOUT.to_le_bytes());
    out[8..NOTE_LEN_AT].copy_from_slice(&base.0);
    out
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
                let word = found.to_le_bytes();
                let ours = LAYOUT.to_le_bytes();
                match word[..6] == ours[..6] && word[6].is_ascii_digit() && word[7].is_ascii_digit()
                {
                    true => write!(
                        f,
                        "a read-list of layout {}{}, where this blaze reads layout {}{}",
                        char::from(word[6]), char::from(word[7]), char::from(ours[6]), char::from(ours[7]),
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
    Ok((u32::from_le_bytes(word.try_into().map_err(|_| ListError::Short)?), rest))
}

fn take_name(bytes: &[u8]) -> Result<(&[u8], &[u8]), ListError> {
    let (len, after) = take_u32(bytes)?;
    take(after, usize::try_from(len).map_err(|_| ListError::Short)?)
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
        let word = u64::from_le_bytes(word.try_into().map_err(|_| ListError::Short)?);
        if word != LAYOUT {
            return Err(ListError::Layout(word));
        }
        let (kept_base, rest) = take(rest, 32)?;
        if kept_base != base.0 {
            return Err(ListError::OtherBase);
        }
        let (note_len, rest) = take_u32(rest)?;
        let (count, rest) = take_u32(rest)?;
        let (note, reads) = take(rest, usize::try_from(note_len).map_err(|_| ListError::Short)?)?;
        let count = usize::try_from(count).map_err(|_| ListError::Short)?;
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
        self.left -= 1;
        self.rest = rest;
        Some(name)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.left, Some(self.left))
    }
}

impl ExactSizeIterator for Reads<'_> {}
