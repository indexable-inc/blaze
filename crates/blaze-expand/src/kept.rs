//! One crate's expansions kept as ONE set: the set's form is [`crate::kept_set`] (one root,
//! entries as rows over shared columns, token texts once per set); this module holds what goes
//! into it: the read list that is not in the key ([`Asked`]) and one expansion made this solve
//! as an entry ([`write_entry`], opened by [`KeptEntry`]).
//!
//! A re-solve of a crate after an edit finds every call whose key ([`crate::call_key`]) is unchanged in the set
//! and expands only the calls the edit moved. One record a crate, never a file a call.
//!
//! An entry made this solve, little-endian:
//!
//! ```text
//! asked count (u32)  asked length (u32)  asked  column lengths (u32 x 14)
//! token record length (u32)  the columns  zeros to a multiple of 16  the token record
//! ```
//!
//! the columns being the expansion record's ([`Expansion::write_columns`]) without its root;
//! one asked cfg atom: `answer (u8)  has value (u8)  name length (u16)  value length (u16)
//! name  value`. The token record is the expansion's blaze-tokens record
//! ([`Expansion::token_record`], D122): its own blaze-format buffer, placed at a multiple of 16
//! bytes from the entry's start, so it opens where it is ([`KeptEntry::tokens`]) when the entry
//! itself starts 16-aligned (a store's buffer does). Equal values give equal bytes.

use core::fmt;

use blaze_own::{Alloc, Arena};
use blaze_own::cap::Vec as CapVec;
use crate::atoms::wide;
use crate::guarded::{Guarded, GuardedVec, guard};

use blaze_format::zero_copy::align_up;
use blaze_tokens::{OpenError, Tokens};

use crate::{
    expansion::Expansion,
    key::CallKey,
    record::{COLUMNS, RecordColumn, RecordError},
    token_record::{OriginMaps, TokenRecordError},
};

pub use crate::kept_set::{KeptSet, SetEntry, SetPlant, SetSource, write_set, write_set_planted};

/// What the store aligns a kept set to: blaze-format's own alignment. The set itself reads at
/// any alignment.
pub const ALIGN: usize = blaze_format::ALIGN;

const ENTRY_HEAD: usize = 8;
const ATOM_HEAD: usize = 6;

/// Why a set or an entry was refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeptError {
    /// Not a set of this layout.
    Magic,
    /// A set of an earlier layout ([`crate::kept_set::MAGIC_V1`]): detected, never misread;
    /// the caller rebuilds it.
    OldForm,
    /// A table or column of the set is not as written: `what`, at `index` of it.
    Table { what: &'static str, index: usize },
    /// Bytes past the set's last column.
    Trailing,
    /// The writer's allocator refused to grow.
    OutOfMemory(blaze_own::AllocFailure),
    /// A malformed integer in the entry's column.
    Leb { index: usize, column: RecordColumn, at: usize, error: blaze_leb128::LebError },
    /// A token's text is invalid at a byte offset relative to the entry's text column.
    TokenUtf8 { index: usize, at: usize, error: core::str::Utf8Error },
    /// Invalid text in an asked atom's name or value.
    AskedUtf8 { field: &'static str, error: core::str::Utf8Error },
    /// An entry exceeds a stream table limit.
    Stream { index: usize, error: crate::StreamError },
    /// One of two expansions under `key` did not read back for comparing.
    Unreadable { key: CallKey },
    /// The set's token atom table ([`crate::atoms`]) refused, or refused a token written to it.
    Atoms { error: crate::atoms::AtomsError },
    /// The buffer ends before `what` does.
    Short { what: &'static str },
    /// The keys are not ascending at `index`.
    KeyOrder { index: usize },
    /// Entry `index` ends before it starts or past the buffer.
    EntryEnd { index: usize },
    /// An entry's asked atoms are not as written: `what`.
    Asked { what: &'static str },
    /// A cfg atom's name or value is longer than an entry holds.
    AtomTooLong,
    /// Two entries under `key` with different bytes: the key misses an input (rule 21).
    TwoValues { key: CallKey },
    /// More entries or bytes than the layout counts.
    TooLarge,
    /// The expansion's tokens make no token record ([`Expansion::token_record`]).
    TokenRecord { error: TokenRecordError },
    /// The embedded token record cannot start at an aligned offset.
    TokenAlignment(blaze_format::zero_copy::ZeroCopyError),
    /// The bytes between an entry's columns and its token record are not the zeros written.
    TokenPad,
}

impl fmt::Display for KeptError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            KeptError::Magic => f.write_str("not a kept expansions set (its magic)"),
            KeptError::OldForm => f.write_str("a kept expansions set of an earlier layout (BZXSET1, BZXSET2, BZXSET3 or BZXSET4): rebuilt, never read"),
            KeptError::Atoms { error } => write!(f, "a kept expansions set whose token atoms are not as written: {error}"),
            KeptError::Table { what, index } => write!(f, "a kept expansions set with {what} (at {index})"),
            KeptError::Trailing => f.write_str("a kept expansions set with bytes past its last column"),
            KeptError::OutOfMemory(error) => write!(f, "allocating a kept expansions set: {error}"),
            KeptError::Leb { index, column, at, error } => write!(f, "kept entry {index}, {column:?} at byte {at}: {error}"),
            KeptError::TokenUtf8 { index, at, error } => write!(f, "kept entry {index}, token starting at text byte {at}: {error}"),
            KeptError::AskedUtf8 { field, error } => write!(f, "a kept cfg atom's {field}: {error}"),
            KeptError::Stream { index, error } => write!(f, "kept entry {index}: {error}"),
            KeptError::Unreadable { key } => write!(f, "an expansion under call key {:02x?} that did not read back to be compared", key.0.0.get(..8).ok_or(fmt::Error)?),
            KeptError::Short { what } => write!(f, "a kept expansions set cut short in {what}"),
            KeptError::KeyOrder { index } => write!(f, "a kept expansions set whose key {index} is not above the one before"),
            KeptError::EntryEnd { index } => write!(f, "a kept expansions set whose entry {index} ends outside it"),
            KeptError::Asked { what } => write!(f, "a kept expansion whose asked atoms are not as written: {what}"),
            KeptError::AtomTooLong => f.write_str("a cfg atom too long for a kept expansion (65535 bytes a name or a value)"),
            KeptError::TwoValues { key } => write!(f, "two expansions under one call key {:02x?} with different bytes (rule 21: the key misses an input)", key.0.0.get(..8).ok_or(fmt::Error)?),
            KeptError::TooLarge => f.write_str("a kept expansions set past what its layout counts"),
            KeptError::TokenRecord { error } => write!(f, "a kept expansion whose tokens make no token record: {error}"),
            KeptError::TokenAlignment(error) => write!(f, "aligning a kept token record: {error:?}"),
            KeptError::TokenPad => f.write_str("a kept expansion whose bytes before its token record are not the zeros written"),
        }
    }
}

impl core::error::Error for KeptError {}

pub(super) fn u32_at(bytes: &[u8], at: usize) -> Result<u32, KeptError> {
    let end = at.checked_add(4).ok_or(KeptError::TooLarge)?;
    let Some(&[a, b, c, d]) = bytes.get(at..end) else {
        return Err(KeptError::Short { what: "a 32-bit word" });
    };
    Ok(u32::from_le_bytes([a, b, c, d]))
}

pub(crate) fn narrow(value: usize) -> Result<u32, KeptError> {
    u32::try_from(value).map_err(|_| KeptError::TooLarge)
}

/// The cfg atoms an item walk asked ([`crate::ItemAttrs`]) with what each was answered, in the
/// order asked: the part of a kept expansion's read list its key does not hold. Checked again
/// on a hit ([`KeptEntry::asked`]).
pub struct Asked<'a> {
    bytes: Guarded<'a, CapVec<u8>>,
    count: u32,
}

impl core::fmt::Debug for Asked<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Asked").field("bytes", &self.bytes.0.as_slice()).field("count", &self.count).finish()
    }
}

impl<'a> Asked<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> Asked<'a> {
        Asked { bytes: guard(CapVec::new(), alloc), count: 0 }
    }

    /// The atom `name` (with `value`) was asked and answered `answer`.
    pub fn push(&mut self, name: &str, value: Option<&str>, answer: bool) -> Result<(), KeptError> {
        let name_len = u16::try_from(name.len()).map_err(|_| KeptError::AtomTooLong)?;
        let value_len = u16::try_from(value.map_or(0, str::len)).map_err(|_| KeptError::AtomTooLong)?;
        let count = self.count.checked_add(1).ok_or(KeptError::TooLarge)?;
        with alloc = self.bytes.1 {
            let bytes = &mut self.bytes.0;
            let additional = ATOM_HEAD + usize::from(name_len) + usize::from(value_len);
            narrow(bytes.len() + additional)?;
            bytes.try_reserve(additional).map_err(KeptError::OutOfMemory)?;
            bytes.extend_from_slice(&[u8::from(answer), u8::from(value.is_some())]);
            bytes.extend_from_slice(&name_len.to_le_bytes());
            bytes.extend_from_slice(&value_len.to_le_bytes());
            bytes.extend_from_slice(name.as_bytes());
            bytes.extend_from_slice(value.unwrap_or("").as_bytes());
        }
        self.count = count;
        Ok(())
    }

    pub fn len(&self) -> usize {
        wide(self.count)
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }
}

#[cfg(test)]
#[test]
fn asked_growth_failure_preserves_the_previous_atoms() {
    use blaze_own::{Erased, testing::{Counting, FailAt, heap}};

    let counting = Counting::new(heap().alloc());
    let fail = FailAt::never(&counting);
    let storage = Erased::new(&fail);
    {
        let mut asked = Asked::new_in(storage.handle());
        asked.push("a", None, true).expect("first atom");
        let before = asked.bytes.0.len();
        fail.fail_at(fail.seen());
        let name = "a longer name that forces a growth beyond the initial allocation";
        assert!(matches!(asked.push(name, Some("value"), false), Err(KeptError::OutOfMemory(_))));
        assert_eq!((asked.len(), asked.bytes.0.len()), (1, before));
        asked.push(name, Some("value"), false).expect("retry");
        assert!(AskedIter::checked(&asked.bytes.0, asked.len()).is_ok());
    }
    counting.assert_empty();
}

/// One asked atom read back.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AskedAtom<'e> {
    pub name: &'e str,
    pub value: Option<&'e str>,
    pub answer: bool,
}

/// An entry's asked atoms, in the order asked; checked when the entry was opened.
#[derive(Clone, Copy, Debug)]
pub struct AskedIter<'e> {
    bytes: &'e [u8],
    left: usize,
}

impl<'e> AskedIter<'e> {
    /// The `left` atoms `bytes` hold, every one checked once here (a kept set's entry,
    /// [`crate::kept_set`]).
    pub(crate) fn checked(bytes: &'e [u8], left: usize) -> Result<AskedIter<'e>, KeptError> {
        let asked = AskedIter { bytes, left };
        let mut walk = asked;
        while walk.step()?.is_some() {}
        Ok(asked)
    }

    /// The atoms' bytes as [`Asked`] wrote them, and how many: what a set copies as it is.
    pub(crate) fn raw(&self) -> (&'e [u8], usize) {
        (self.bytes, self.left)
    }

    fn step(&mut self) -> Result<Option<AskedAtom<'e>>, KeptError> {
        if self.left == 0 {
            return match self.bytes.is_empty() {
                true => Ok(None),
                false => Err(KeptError::Asked { what: "bytes after the last atom" }),
            };
        }
        let bytes = self.bytes;
        let &[answer, present, a, b, c, d, ..] = bytes else {
            return Err(KeptError::Asked { what: "an atom cut short" });
        };
        let name_len = usize::from(u16::from_le_bytes([a, b]));
        let value_len = usize::from(u16::from_le_bytes([c, d]));
        let end = ATOM_HEAD + name_len + value_len;
        let invalid = KeptError::Asked { what: "an atom's lengths or flags" };
        if answer > 1 || present > 1 || (present == 0 && value_len != 0) {
            return Err(invalid);
        }
        let text = |field, part: &'e [u8]| core::str::from_utf8(part).map_err(|error| KeptError::AskedUtf8 { field, error });
        let name = text("name", bytes.get(ATOM_HEAD..ATOM_HEAD + name_len).ok_or(invalid)?)?;
        let value = text("value", bytes.get(ATOM_HEAD + name_len..end).ok_or(invalid)?)?;
        self.bytes = bytes.get(end..).ok_or(invalid)?;
        self.left -= 1;
        Ok(Some(AskedAtom { name, value: (present == 1).then_some(value), answer: answer == 1 }))
    }
}

impl<'e> Iterator for AskedIter<'e> {
    type Item = AskedAtom<'e>;

    fn next(&mut self) -> Option<AskedAtom<'e>> {
        // Checked whole by `KeptEntry::open`: nothing is refused here.
        self.step().ok().flatten()
    }
}

/// One expansion made this solve: [`write_entry`]'s bytes, opened. What [`write_set`] takes
/// ([`SetSource::Entry`]); a kept one is read from the set ([`SetEntry`]).
#[derive(Clone, Copy, Debug)]
pub struct KeptEntry<'e> {
    asked: AskedIter<'e>,
    columns: [&'e [u8]; COLUMNS],
    /// The token record's bytes, at a multiple of 16 from the entry's start.
    tokens: &'e [u8],
}

/// Where an entry's token record is placed: its blaze-format buffer's alignment.
const TOKENS_ALIGN: usize = 16;

impl<'e> KeptEntry<'e> {
    /// The entry `bytes` hold, its asked atoms checked and its columns and token record cut by
    /// their lengths. The token record is not opened here ([`KeptEntry::tokens`]).
    pub fn open(bytes: &'e [u8]) -> Result<KeptEntry<'e>, KeptError> {
        if bytes.len() < ENTRY_HEAD {
            return Err(KeptError::Short { what: "an entry's head" });
        }
        let (count, len) = (wide(u32_at(bytes, 0)?), wide(u32_at(bytes, 4)?));
        let lens_at = ENTRY_HEAD.checked_add(len).ok_or(KeptError::TooLarge)?;
        let tokens_len_at = lens_at.checked_add(COLUMNS * 4).ok_or(KeptError::TooLarge)?;
        let mut at = tokens_len_at.checked_add(4).ok_or(KeptError::TooLarge)?;
        if bytes.len() < at {
            return Err(KeptError::Short { what: "an entry's asked atoms, column lengths or token record length" });
        }
        let asked = AskedIter::checked(bytes.get(ENTRY_HEAD..lens_at).ok_or(KeptError::Short { what: "an entry's asked atoms" })?, count)?;
        let mut columns: [&'e [u8]; COLUMNS] = [&[]; COLUMNS];
        for (column, place) in columns.iter_mut().enumerate() {
            let end = at.checked_add(wide(u32_at(bytes, lens_at + column * 4)?)).ok_or(KeptError::TooLarge)?;
            *place = bytes.get(at..end).ok_or(KeptError::Short { what: "an entry's columns" })?;
            at = end;
        }
        let tokens_at = align_up(at, TOKENS_ALIGN).map_err(KeptError::TokenAlignment)?;
        let tokens_end = tokens_at.checked_add(wide(u32_at(bytes, tokens_len_at)?)).ok_or(KeptError::TooLarge)?;
        let tokens = bytes.get(tokens_at..tokens_end).ok_or(KeptError::Short { what: "an entry's token record" })?;
        if bytes.get(at..tokens_at).ok_or(KeptError::TokenPad)?.iter().any(|&b| b != 0) {
            return Err(KeptError::TokenPad);
        }
        if tokens_end != bytes.len() {
            return Err(KeptError::Trailing);
        }
        Ok(KeptEntry { asked, columns, tokens })
    }

    /// The expansion's token record (D122), opened where it is and checked once by
    /// blaze-tokens. It opens in place when the entry's bytes start 16-aligned (a store's
    /// buffer, `blaze_format::Aligned`); blaze-format refuses it otherwise, by name.
    pub fn tokens(&self) -> Result<Tokens<'e>, OpenError> {
        Tokens::open(self.tokens)
    }

    /// The cfg atoms the item walk asked when this was expanded, with their answers then.
    pub fn asked(&self) -> AskedIter<'e> {
        self.asked
    }

    /// The expansion record's columns, in [`crate::RecordColumn`] order.
    pub(crate) fn columns(&self) -> [&'e [u8]; COLUMNS] {
        self.columns
    }

    /// The expansion, read back and checked once.
    pub fn expansion<'a>(&self, alloc: Alloc<'a>) -> Result<Expansion<'a>, RecordError> {
        // Entries in a byte slice need not start on a format boundary. Only
        // copy the embedded view when it cannot be opened in place.
        let aligned;
        let bytes = if self.tokens.as_ptr().align_offset(TOKENS_ALIGN) == 0 {
            self.tokens
        } else {
            aligned = blaze_format::AlignedIn::try_copy_from(self.tokens, alloc)
                .map_err(RecordError::AlignmentCopy)?;
            &*aligned
        };
        let record = Tokens::open(bytes).map_err(|error| RecordError::Tokens { error })?;
        Expansion::read_columns(self.columns, record, alloc)
    }
}

/// `expansion` with the atoms `asked` as one entry's bytes, in `arena` (every growth
/// fallible), its token record made with the origin maps `maps` of the call's sources
/// ([`crate::SourceIndexes::of`]`(def, call, alloc).maps()`). Equal values give equal bytes. No
/// record root is built: the set keeps columns.
pub fn write_entry<'b>(arena: Arena<'b>, asked: &Asked<'_>, expansion: &Expansion<'_>, maps: &OriginMaps<'_>) -> Result<GuardedVec<'b, u8>, KeptError> {
    let alloc = arena.alloc();
    let columns = with alloc = alloc {
        expansion.write_columns()
    };
    let tokens = expansion.token_record(arena, maps).map_err(|error| KeptError::TokenRecord { error })?;
    let asked_len = narrow(asked.bytes.0.len())?;
    let tokens_len = narrow(tokens.len())?;
    let mut end = ENTRY_HEAD + asked.bytes.0.len() + COLUMNS * 4 + 4;
    let mut lengths = [0u32; COLUMNS];
    for (column, len) in columns.iter().zip(&mut lengths) {
        *len = narrow(column.0.len())?;
        end = end.checked_add(column.0.len()).ok_or(KeptError::TooLarge)?;
    }
    let tokens_at = align_up(end, TOKENS_ALIGN).map_err(KeptError::TokenAlignment)?;
    let total = tokens_at.checked_add(tokens.len()).ok_or(KeptError::TooLarge)?;
    with alloc = alloc {
        let mut storage = guard(CapVec::<u8>::try_with_capacity(total).map_err(KeptError::OutOfMemory)?, alloc);
        let out = &mut storage.0;
        out.extend_from_slice(&asked.count.to_le_bytes());
        out.extend_from_slice(&asked_len.to_le_bytes());
        out.extend_from_slice(&asked.bytes.0);
        for len in lengths {
            out.extend_from_slice(&len.to_le_bytes());
        }
        out.extend_from_slice(&tokens_len.to_le_bytes());
        for column in &columns {
            out.extend_from_slice(&column.0);
        }
        out.resize(tokens_at, 0);
        out.extend_from_slice(tokens);
        Ok(GuardedVec::new(storage))
    }
}
