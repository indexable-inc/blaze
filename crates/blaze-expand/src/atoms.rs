//! The token row form: the ONE home of how a kept token stream is laid out in a record.
//!
//! Three records keep token streams and all three read this text: the kept expansions set
//! ([`crate::kept_set`]), a crate's proc-macro results table (blaze-proc-macro's
//! `record::table`) and ZIR's token outline.
//!
//! ```text
//! row    one u32, little-endian: an atom id. A stream of n tokens is 4n bytes, any alignment.
//!        Nothing else is per token in the row.
//! atom   12 bytes, each distinct atom once a table:
//!          word        u32  `token_word`: the kind (bits 0..3: ident 0, punct 1, literal 2,
//!                           open 3, close 4), the SPACING (bits 3..5), then an identifier's
//!                           `r#` (bit 5), a punct's character (bits 8..29), a literal's kind
//!                           (5..9) and its `#`s (9..17), a delimiter (5..7)
//!          text end    u32  where its text ends in the table's text section; it starts where
//!                           the atom before ends (the first at 0). The text is what
//!                           [`TokenKind`] says: a name without `r#`, a literal's inside then
//!                           its suffix, nothing for a punct or a delimiter
//!          suffix_len  u32  a literal's suffix length in bytes; 0 for every other kind
//! text   the atoms' texts, end to end, UTF-8, nothing after the last atom's
//! ```
//!
//! - **Spacing** is in the atom's word, never in the row: `a` alone and `a` joint are two atoms.
//! - **Hygiene and origins** are never in the row: a stream's contexts, and where each token of
//!   an expansion came from, are side columns of the record that holds the rows (a proc
//!   answer's tokens are all of one root context; its origins are runs).
//! - **A group's open and close** are ordinary tokens: atoms of kind 3 and 4 with the
//!   delimiter and no text. They carry nothing else: no index of the matching close (the
//!   outline scans a body; it asked for no skips column).
//! - **Order.** The atoms' order is any order that is a function of the table's content, so
//!   two writers of one content write equal bytes (rule 25): [`AtomsBuilder::finish`] sorts by
//!   (word, suffix_len, text), whatever order the atoms were interned in;
//!   [`AtomsBuilder::finish_first_use`] keeps the interning order, for a writer whose visiting
//!   order is itself a function of the content. A reader never relies on the order.
//! - **Proved once (rule 74).** [`Atoms::of`] checks the table whole; an [`Atoms`] is the proof
//!   and a read through it checks nothing of the table again. A stream's rows are checked
//!   where they are read ([`Atoms::extend_rows`]: each id inside the table).
//! - **A later step.** The outline's lane may add a fourth u32 to the atom, the parser's word
//!   (keyword resolved in the token's edition, `JOINT` from the spacing), so its words column
//!   is one gather a token. That is a new layout: [`ATOM`] changes and every record that holds
//!   an atom table steps its own layout word with it; nothing reads both widths.

use core::fmt;

use blaze_own::{Alloc, LinearGuard};
use blaze_own::cap::Vec as CapVec;
use crate::guarded::{Guarded, GuardedVec, guard};

use crate::{
    error::StreamError,
    tokens::{Ctx, TokenKind, TokenStream},
};

pub use crate::record::{token_of, token_word};

/// An atom's bytes: its word, its text's end, its suffix length.
pub const ATOM: usize = 12;
/// A row's bytes: an atom id.
pub const ROW: usize = 4;

/// The spacing's bits in an atom's word.
const SPACING_BITS: u32 = 0b11 << 3;

fn u32_at(bytes: &[u8], at: usize) -> Option<u32> {
    let &[a, b, c, d, ..] = bytes.get(at..)? else { return None };
    Some(u32::from_le_bytes([a, b, c, d]))
}

pub(crate) fn wide(value: u32) -> usize {
    usize::try_from(value).unwrap_or(usize::MAX)
}

/// Why bytes are no atom table, or rows no stream of one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AtomsError {
    /// The atom table is `len` bytes: not a whole number of atoms.
    CutAtom { len: usize },
    /// The atoms' text is not UTF-8.
    TextNotUtf8(core::str::Utf8Error),
    /// Atom `atom`'s text ends before the atom before it does, past the text, or inside a
    /// character.
    TextEnd { atom: usize },
    /// The last atom's text ends at `end` and the text is `len` bytes.
    TextLeft { end: usize, len: usize },
    /// Atom `atom`'s word is no token kind's.
    Word { atom: usize, word: u32 },
    /// The suffix cuts a scalar, exceeds the literal, or belongs to a nonliteral.
    Suffix { atom: usize },
    /// A stream's rows are `len` bytes: not a whole number of rows.
    CutRow { len: usize },
    /// Row `row` names atom `id`, past the table's atoms.
    NoSuchAtom { row: usize, id: u32 },
    /// An atom count or byte size overflowed, or storage for atoms, text or IDs could not be allocated.
    TooLarge,
    /// The stream the rows were read into refused a token.
    Stream(StreamError),
}

impl From<blaze_own::AllocFailure> for AtomsError {
    fn from(_: blaze_own::AllocFailure) -> Self {
        Self::TooLarge
    }
}

impl fmt::Display for AtomsError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            AtomsError::CutAtom { len } => write!(f, "an atom table of {len} bytes is not a whole number of {ATOM}-byte atoms"),
            AtomsError::TextNotUtf8(error) => write!(f, "an atom table's text is not UTF-8: {error}"),
            AtomsError::TextEnd { atom } => write!(f, "atom {atom}'s text ends before the atom before it, past the text, or inside a character"),
            AtomsError::TextLeft { end, len } => write!(f, "an atom table's last atom ends at byte {end} of a text of {len} bytes"),
            AtomsError::Word { atom, word } => write!(f, "atom {atom}'s word {word:#x} is no token kind's"),
            AtomsError::Suffix { atom } => write!(f, "atom {atom} has an invalid literal suffix boundary"),
            AtomsError::CutRow { len } => write!(f, "token rows of {len} bytes are not a whole number of {ROW}-byte rows"),
            AtomsError::NoSuchAtom { row, id } => write!(f, "token row {row} names atom {id}, past its table's atoms"),
            AtomsError::TooLarge => write!(f, "atom table size overflowed or memory allocation failed"),
            AtomsError::Stream(error) => write!(f, "{error}"),
        }
    }
}

impl core::error::Error for AtomsError {}

/// The kind an atom's word and suffix length are; `None` for a word [`token_word`] does not
/// write.
fn kind_of(word: u32, suffix_len: u32) -> Option<TokenKind> {
    Some(match token_of(word)? {
        TokenKind::Literal { kind, spacing, .. } => TokenKind::Literal { kind, suffix_len, spacing },
        other @ (TokenKind::Ident { .. } | TokenKind::Punct { .. }
            | TokenKind::Open(_) | TokenKind::Close(_)) => other,
    })
}

/// An atom's word and suffix length: the two fields of it that are not its text.
fn word_of(kind: TokenKind) -> (u32, u32) {
    let suffix_len = match kind {
        TokenKind::Literal { suffix_len, .. } => suffix_len,
        TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Open(_) | TokenKind::Close(_) => 0,
    };
    (token_word(kind), suffix_len)
}

fn validate_text(kind: TokenKind, text: &str, suffix: usize, atom: usize) -> Result<(), AtomsError> {
    if suffix != 0 && (!matches!(kind, TokenKind::Literal { .. }) || suffix > text.len()
        || !text.is_char_boundary(text.len() - suffix))
    {
        return Err(AtomsError::Suffix { atom });
    }
    kind.check_text(text, "").map_err(AtomsError::Stream)
}

/// An atom table read in place, proved: every atom's word is a kind's, every text a whole
/// `str` inside the text section, the section used to its end. Made only by [`Atoms::of`].
#[derive(Clone, Copy, Debug)]
pub struct Atoms<'t> {
    atoms: &'t [u8],
    /// The text section, proved a whole `str` by [`Atoms::of`] (or, through
    /// [`Checked::atoms`], by an earlier `Atoms::of` of the same bytes): held as one, so an
    /// atom's text is a `str` slice and its push needs no second check.
    text: &'t str,
}

impl<'t> Atoms<'t> {
    /// The table whose atoms are `atoms` ([`ATOM`] bytes each) over the text `text`, checked
    /// once: any alignment, nothing copied.
    pub fn of(atoms: &'t [u8], text: &'t [u8]) -> Result<Atoms<'t>, AtomsError> {
        if atoms.len() % ATOM != 0 {
            return Err(AtomsError::CutAtom { len: atoms.len() });
        }
        if u32::try_from(atoms.len() / ATOM).is_err() || u32::try_from(text.len()).is_err() {
            return Err(AtomsError::TooLarge);
        }
        let whole = core::str::from_utf8(text).map_err(AtomsError::TextNotUtf8)?;
        let mut start = 0usize;
        for (atom, row) in atoms.chunks_exact(ATOM).enumerate() {
            let cut = AtomsError::CutAtom { len: atoms.len() };
            let word = u32_at(row, 0).ok_or(cut)?;
            let end = wide(u32_at(row, 4).ok_or(cut)?);
            let part = whole.get(start..end).ok_or(AtomsError::TextEnd { atom })?;
            let kind = token_of(word).ok_or(AtomsError::Word { atom, word })?;
            validate_text(kind, part, wide(u32_at(row, 8).ok_or(cut)?), atom)?;
            start = end;
        }
        if start != text.len() {
            return Err(AtomsError::TextLeft { end: start, len: text.len() });
        }
        Ok(Atoms { atoms, text: whole })
    }

    /// How many atoms the table holds.
    pub fn len(&self) -> usize {
        self.atoms.len() / ATOM
    }

    pub fn is_empty(&self) -> bool {
        self.atoms.is_empty()
    }

    /// Atom `id`'s word, its text's start and end, its suffix length. `id` is below
    /// [`Atoms::len`].
    fn part(&self, id: usize) -> Option<(u32, usize, usize, u32)> {
        let at = id.checked_mul(ATOM)?;
        let row = self.atoms.get(at..)?;
        let start = if id == 0 { 0 } else { wide(u32_at(self.atoms, at - ATOM + 4)?) };
        Some((u32_at(row, 0)?, start, wide(u32_at(row, 4)?), u32_at(row, 8)?))
    }

    /// Atom `id`: its kind (a literal's with its suffix length) and its text; `None` past the
    /// table.
    pub fn atom(&self, id: u32) -> Option<(TokenKind, &'t str)> {
        let id = wide(id);
        if id >= self.len() {
            return None;
        }
        let (word, start, end, suffix_len) = self.part(id)?;
        Some((kind_of(word, suffix_len)?, self.text.get(start..end)?))
    }

    /// Appends the tokens `rows` name ([`ROW`] bytes each) to `out`, token `i` in the context
    /// `ctx_of(i)` (a context of `out`). Room is made once, for all of them; a row past the
    /// table is refused before any token is appended.
    pub fn extend_rows(&self, out: &mut TokenStream<'_>, rows: &[u8], mut ctx_of: impl FnMut(usize) -> Ctx) -> Result<(), AtomsError> {
        self.try_extend_rows(out, rows, |row| Ok(ctx_of(row)))
    }

    pub(crate) fn try_extend_rows(
        &self,
        out: &mut TokenStream<'_>,
        rows: &[u8],
        mut ctx_of: impl FnMut(usize) -> Result<Ctx, AtomsError>,
    ) -> Result<(), AtomsError> {
        if rows.len() % ROW != 0 {
            return Err(AtomsError::CutRow { len: rows.len() });
        }
        let count = rows.len() / ROW;
        out.check_growth(count, 0).map_err(AtomsError::Stream)?;
        let cut = AtomsError::CutRow { len: rows.len() };
        let mut text = 0usize;
        for (row, id) in rows.chunks_exact(ROW).enumerate() {
            let id = u32_at(id, 0).ok_or(cut)?;
            let (_, start, end, _) = self.part(wide(id)).ok_or(AtomsError::NoSuchAtom { row, id })?;
            text = text.checked_add(end - start).ok_or(AtomsError::TooLarge)?;
        }
        out.try_reserve(count, text).map_err(AtomsError::Stream)?;
        for (row, id) in rows.chunks_exact(ROW).enumerate() {
            let id = u32_at(id, 0).ok_or(cut)?;
            let (kind, text) = self.atom(id).ok_or(AtomsError::NoSuchAtom { row, id })?;
            out.push_whole(kind, crate::tokens::WholeText::of(text), ctx_of(row)?).map_err(AtomsError::Stream)?;
        }
        Ok(())
    }
}

/// That a table's two sections were proved by [`Atoms::of`]: what an owner of the bytes keeps
/// (it cannot hold the borrow beside them) to read them again as [`Atoms`] with no second
/// check. It holds the sections' lengths and nothing of their content: the owner gives back
/// the SAME bytes, unchanged since they were proved, and sections of other lengths are
/// refused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Checked {
    atoms: usize,
    text: usize,
}

impl Checked {
    /// The proof of the table with no atom and no text.
    pub const EMPTY: Checked = Checked { atoms: 0, text: 0 };

    /// The table these two sections were proved to be; `None` for sections of other lengths
    /// than the proved ones.
    ///
    /// # Safety
    ///
    /// `atoms` and `text` are the very bytes this proof was taken of ([`Atoms::checked`] of an
    /// [`Atoms::of`] that returned `Ok`), unchanged since. Only their lengths are checked here;
    /// the text is then read as a `str` with no UTF-8 check, and its atoms' ends as character
    /// boundaries. Other bytes of the same lengths could create an invalid `str`.
    pub unsafe fn atoms<'t>(&self, atoms: &'t [u8], text: &'t [u8]) -> Option<Atoms<'t>> {
        if atoms.len() != self.atoms || text.len() != self.text {
            return None;
        }
        // SAFETY: the caller guarantees the unchanged sections checked by Atoms::of,
        // including UTF-8 and every atom and suffix boundary. Checked::EMPTY admits
        // only empty slices, valid by construction. The shared str borrows the supplied
        // byte slice for 't with the same address, length and byte alignment.
        let text = unsafe { core::str::from_utf8_unchecked(text) };
        Some(Atoms { atoms, text })
    }
}

impl Atoms<'_> {
    /// The proof this table is, without its borrow: see [`Checked`].
    pub fn checked(&self) -> Checked {
        Checked { atoms: self.atoms.len(), text: self.text.len() }
    }
}

impl<'a> TokenStream<'a> {
    /// The stream `rows` name in `atoms`, every token in the context `ctx` (a root: the new
    /// stream has no context of its own), in `alloc`: its tables are sized once.
    pub fn from_rows(atoms: &Atoms<'_>, rows: &[u8], ctx: Ctx, alloc: Alloc<'a>) -> Result<TokenStream<'a>, AtomsError> {
        let mut out = TokenStream::new_in(alloc);
        atoms.extend_rows(&mut out, rows, |_| ctx)?;
        Ok(out)
    }
}

/// A bug planted in the writer, for the control of this form's test.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AtomPlant {
    None,
    /// The spacing's bits are left out of an atom's word: `a` joint is kept as `a` alone.
    SpacingDropped,
}

/// One interned atom while a table is written.
#[derive(Clone, Copy)]
struct Made {
    word: u32,
    suffix_len: u32,
    /// Its text in the builder's text, in interning order.
    start: u32,
    end: u32,
}

/// A table being written: each distinct (kind, text) interned once.
pub struct AtomsBuilder<'b> {
    made: Guarded<'b, CapVec<Made>>,
    text: Guarded<'b, CapVec<u8>>,
    /// Open addressing over `made`: an atom's index plus one, 0 for an empty slot; a power of
    /// two long, at most half full.
    slots: Guarded<'b, CapVec<u32>>,
    /// The hash's seed, from the caller (rule 75). No output depends on it: an id is the
    /// atom's interning order, and [`AtomsBuilder::finish`] sorts by content.
    seed: u64,
    plant: AtomPlant,
}

/// What a builder wrote.
pub struct Built<'b> {
    /// The atom table: [`ATOM`] bytes an atom.
    pub atoms: GuardedVec<'b, u8>,
    /// The atoms' texts.
    pub text: GuardedVec<'b, u8>,
    /// For each id [`AtomsBuilder::intern`] gave, the atom's id in `atoms`.
    pub ids: GuardedVec<'b, u32>,
}

impl Built<'_> {
    /// Appends to `out` the rows of a stream whose tokens were interned as `interned` (the
    /// ids [`AtomsBuilder::intern`] gave, in the stream's order).
    pub fn rows(&self, interned: &[u32], out: &mut CapVec<u8>) using alloc: Alloc<'_> {
        // An unknown id must produce a row that every table rejects.
        for &id in interned {
            let mapped = self.ids.get(wide(id)).copied().unwrap_or(u32::MAX);
            out.extend_from_slice(&mapped.to_le_bytes());
        }
    }
}

fn hash(seed: u64, word: u32, suffix_len: u32, text: &[u8]) -> u64 {
    hash_bytes(seed ^ (u64::from(word) | u64::from(suffix_len) << 32), text)
}

/// Select a probe sequence. Callers compare the full key on every hit.
pub(crate) fn hash_bytes(seed: u64, text: &[u8]) -> u64 {
    const K: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut h = seed.wrapping_mul(K);
    let mut chunks = text.chunks_exact(8);
    for chunk in &mut chunks {
        let mut word = [0u8; 8];
        word.copy_from_slice(chunk);
        h = (h.rotate_left(27) ^ u64::from_le_bytes(word)).wrapping_mul(K);
    }
    let rest = chunks.remainder();
    let mut last = [0u8; 8];
    for (byte, &source) in last.iter_mut().zip(rest) {
        *byte = source;
    }
    // Keep the low length byte beside the tail so a trailing zero matters.
    let length = u64::try_from(text.len()).unwrap_or(u64::MAX) << 56;
    h = (h.rotate_left(27) ^ u64::from_le_bytes(last) ^ length).wrapping_mul(K);
    h ^ h >> 32
}

impl<'b> AtomsBuilder<'b> {
    /// An empty table in `alloc`, its lookups hashed under `seed`.
    pub fn new_in(alloc: Alloc<'b>, seed: u64) -> AtomsBuilder<'b> {
        AtomsBuilder::planted(alloc, seed, AtomPlant::None)
    }

    /// [`AtomsBuilder::new_in`] with a planted bug: what the form's control runs.
    pub fn planted(alloc: Alloc<'b>, seed: u64, plant: AtomPlant) -> AtomsBuilder<'b> {
        AtomsBuilder {
            made: guard(CapVec::new(), alloc),
            text: guard(CapVec::new(), alloc),
            slots: guard(CapVec::new(), alloc),
            seed,
            plant,
        }
    }

    /// How many distinct atoms were interned.
    pub fn len(&self) -> usize {
        self.made.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.made.0.is_empty()
    }

    fn text_of(&self, made: Made) -> Option<&[u8]> {
        self.text.0.get(wide(made.start)..wide(made.end))
    }

    /// The slot `word`, `suffix_len` and `text` are in, or the empty one they go in.
    fn slot(&self, word: u32, suffix_len: u32, text: &[u8]) -> Option<usize> {
        let mask = self.slots.0.len().checked_sub(1)?;
        // The hash's low bits, cut to the table: a truncation is what is wanted.
        let mut at = usize::try_from(hash(self.seed, word, suffix_len, text) & u64::try_from(mask).unwrap_or(u64::MAX)).unwrap_or(0);
        loop {
            match *self.slots.0.get(at)? {
                0 => return Some(at),
                held => {
                    let made = *self.made.0.get(wide(held - 1))?;
                    if made.word == word && made.suffix_len == suffix_len && self.text_of(made)? == text {
                        return Some(at);
                    }
                }
            }
            at = (at + 1) & mask;
        }
    }

    /// Twice the slots (16 at first), every atom placed again.
    fn grow(&mut self) -> Result<(), AtomsError> using alloc: Alloc<'_> {
        let current = self.made.0.len().max(self.slots.0.len());
        let slots = current.checked_mul(2).and_then(usize::checked_next_power_of_two)
            .ok_or(AtomsError::TooLarge)?.max(16);
        let additional = slots - self.slots.0.len();
        self.slots.0.try_reserve(additional)?;
        self.slots.0.clear();
        self.slots.0.resize(slots, 0);
        for (index, &made) in self.made.0.iter().enumerate() {
            let text = self.text_of(made).ok_or(AtomsError::TextEnd { atom: index })?;
            let at = self.slot(made.word, made.suffix_len, text).ok_or(AtomsError::TooLarge)?;
            *self.slots.0.get_mut(at).ok_or(AtomsError::TooLarge)? =
                u32::try_from(index + 1).map_err(|_| AtomsError::TooLarge)?;
        }
        Ok(())
    }

    /// The id of the atom `kind` with `text` is, interned now when it is new: ids count from 0
    /// in interning order ([`Built::ids`] gives each its place in the table written).
    pub fn intern(&mut self, kind: TokenKind, text: &str) -> Result<u32, AtomsError> {
        validate_text(kind, text, wide(word_of(kind).1), self.len())?;
        self.intern_bytes(kind, text.as_bytes())
    }

    /// [`AtomsBuilder::intern`] of text given as bytes that are a whole `str` (a stream's own
    /// [`TokenStream::bytes_at`]).
    fn intern_bytes(&mut self, kind: TokenKind, text: &[u8]) -> Result<u32, AtomsError> {
        with alloc = self.made.1 {
            self.intern_bytes_in(kind, text)
        }
    }

    fn intern_bytes_in(&mut self, kind: TokenKind, text: &[u8]) -> Result<u32, AtomsError> using alloc: Alloc<'_> {
        let (word, suffix_len) = word_of(kind);
        let word = match self.plant {
            AtomPlant::None => word,
            AtomPlant::SpacingDropped => word & !SPACING_BITS,
        };
        if self.made.0.len() >= self.slots.0.len() / 2 {
            self.grow()?;
        }
        let at = self.slot(word, suffix_len, text).ok_or(AtomsError::TooLarge)?;
        let slot = self.slots.0.get_mut(at).ok_or(AtomsError::TooLarge)?;
        if let Some(index) = slot.checked_sub(1) {
            return Ok(index);
        }
        // The id plus one is a slot's value, so the last id is `u32::MAX - 1`.
        let id = u32::try_from(self.made.0.len()).ok().filter(|id| *id < u32::MAX).ok_or(AtomsError::TooLarge)?;
        let start = u32::try_from(self.text.0.len()).map_err(|_| AtomsError::TooLarge)?;
        let end = u32::try_from(text.len()).ok().and_then(|len| start.checked_add(len)).ok_or(AtomsError::TooLarge)?;
        self.made.0.try_reserve(1)?;
        self.text.0.try_reserve(text.len())?;
        self.text.0.extend_from_slice(text);
        self.made.0.push(Made { word, suffix_len, start, end });
        *slot = id + 1;
        Ok(id)
    }

    /// Interns every token of `stream`, appending each one's id to `interned` in order.
    pub fn intern_stream(&mut self, stream: &TokenStream<'_>, interned: &mut CapVec<u32>) -> Result<(), AtomsError> using alloc: Alloc<'_> {
        interned.try_reserve(stream.len())?;
        let old_ids = interned.len();
        let old_atoms = self.len();
        let old_text = self.text.0.len();
        let mut pending = LinearGuard::new((self, interned), |pair: (&mut Self, &mut CapVec<u32>)| {
            let (builder, ids) = pair;
            // Growth rehashes in insertion order. Removing new entries in reverse
            // therefore never breaks a probe chain leading to an older entry.
            for &made in builder.made.0.iter().skip(old_atoms).rev() {
                let at = builder.text_of(made).and_then(|text| builder.slot(made.word, made.suffix_len, text));
                if let Some(slot) = at.and_then(|at| builder.slots.0.get_mut(at)) {
                    *slot = 0;
                } else {
                    // Force a full rehash on the next insertion if the probe chain was lost.
                    builder.slots.0.clear();
                    break;
                }
            }
            builder.made.0.truncate(old_atoms);
            builder.text.0.truncate(old_text);
            ids.truncate(old_ids);
        });
        for (at, token) in stream.tokens().iter().enumerate() {
            let id = pending.0.intern_bytes(token.kind, stream.bytes_at(at))?;
            pending.1.push(id);
        }
        let _ = LinearGuard::dismiss(pending);
        Ok(())
    }

    /// The table, its atoms sorted by (word, suffix_len, text): the same bytes whatever order
    /// the atoms were interned in.
    pub fn finish(self) -> Built<'b> {
        let mut order = self.first_use_order();
        order.0.sort_unstable_by(|&a, &b| {
            let key = |index| {
                let made = *self.made.0.get(wide(index))?;
                Some((made.word, made.suffix_len, self.text_of(made)?))
            };
            key(a).cmp(&key(b))
        });
        self.built(&order.0)
    }

    fn first_use_order(&self) -> Guarded<'b, CapVec<u32>> {
        let alloc = self.made.1;
        with alloc = alloc {
            // One u32 per Made already allocated by intern, never a decoded count.
            let capacity = self.len().min(crate::limit::OUTPUT_BYTES / core::mem::size_of::<u32>());
            let mut order = guard(CapVec::<u32>::with_capacity(capacity), alloc);
            // Each successful intern stored the index plus one as a u32.
            for index in (0..u32::MAX).take(self.len()) {
                order.0.push(index);
            }
            order
        }
    }

    /// The table, its atoms in the order they were interned: equal bytes for two writers only
    /// when their interning order is itself a function of the content.
    pub fn finish_first_use(self) -> Built<'b> {
        self.built(&self.first_use_order().0)
    }

    /// The table with atom `order[i]` (an interning id) at place `i`.
    fn built(&self, order: &[u32]) -> Built<'b> {
        let alloc = self.made.1;
        with alloc = alloc {
            // The permutation has one entry per live Made (16 bytes vs ATOM's 12).
            let atom_bytes = order.len().min(crate::limit::OUTPUT_BYTES / ATOM) * ATOM;
            let text_bytes = self.text.0.len().min(crate::limit::OUTPUT_BYTES);
            let mut atoms = GuardedVec::new(guard(CapVec::<u8>::with_capacity(atom_bytes), alloc));
            let mut text = GuardedVec::new(guard(CapVec::<u8>::with_capacity(text_bytes), alloc));
            let mut ids = GuardedVec::new(guard(CapVec::<u32>::from_elem(u32::MAX, order.len()), alloc));
            for (place, &index) in (0..u32::MAX).zip(order) {
                let index = wide(index);
                let row = self.made.0.get(index).and_then(|&made| Some((made, self.text_of(made)?)));
                let (Some((made, bytes)), Some(id)) = (row, ids.get_mut(index)) else {
                    // A broken internal permutation must fail Atoms::of as a cut atom.
                    atoms.push(0);
                    break;
                };
                text.extend_from_slice(bytes);
                // The whole text is the builder's, which intern kept within 32 bits.
                let end = u32::try_from(text.len()).unwrap_or(u32::MAX);
                atoms.extend_from_slice(&made.word.to_le_bytes());
                atoms.extend_from_slice(&end.to_le_bytes());
                atoms.extend_from_slice(&made.suffix_len.to_le_bytes());
                *id = place;
            }
            Built { atoms, text, ids }
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_own::cap::Vec as CapVec;
    use blaze_sim::{Broke, Config, Tape};

    use super::{AtomPlant, Atoms, AtomsBuilder, AtomsError, Built};
    use crate::guarded::{Guarded, guard};
    use crate::tokens::{Ctx, Delim, Edition, LitKind, Raw, Spacing, TokenKind, TokenStream};

    const SPACINGS: [Spacing; 3] = [Spacing::Alone, Spacing::Joint, Spacing::JointHidden];
    const DELIMS: [Delim; 4] = [Delim::Paren, Delim::Brace, Delim::Bracket, Delim::Invisible];
    const LITS: [LitKind; 5] = [LitKind::Integer, LitKind::Str, LitKind::StrRaw(2), LitKind::Char, LitKind::Float];
    const NAMES: [&str; 5] = ["a", "self", "caf\u{e9}", "x1", "a_long_identifier_past_one_word"];
    /// A literal's text (its inside then its suffix) and its suffix's length: the same text
    /// with two suffix lengths is two atoms.
    const LIT_TEXTS: [(&str, u32); 6] = [("1", 0), ("1u8", 2), ("1u8", 0), ("h\u{e9}llof64", 3), ("", 0), ("0x1f", 0)];
    const PUNCTS: [char; 5] = ['+', ':', '#', '\'', '$'];

    fn harness(what: &str) -> Broke {
        Broke::Harness(what.into())
    }

    /// One random token: its kind and its text.
    fn token(tape: &Tape) -> Result<(TokenKind, &'static str), Broke> {
        let spacing = *tape.pick(&SPACINGS, "spacing").ok_or_else(|| harness("no spacing"))?;
        Ok(match tape.below(5, "kind") {
            0 => {
                let raw = if tape.below(2, "raw") == 1 { Raw::Yes } else { Raw::No };
                (TokenKind::Ident { raw, spacing }, *tape.pick(&NAMES, "name").ok_or_else(|| harness("no name"))?)
            }
            1 => (TokenKind::Punct { char: *tape.pick(&PUNCTS, "punct").ok_or_else(|| harness("no punct"))?, spacing }, ""),
            2 => {
                let kind = *tape.pick(&LITS, "literal kind").ok_or_else(|| harness("no literal kind"))?;
                let (text, suffix_len) = *tape.pick(&LIT_TEXTS, "literal text").ok_or_else(|| harness("no literal text"))?;
                (TokenKind::Literal { kind, suffix_len, spacing }, text)
            }
            3 => (TokenKind::Open(*tape.pick(&DELIMS, "open").ok_or_else(|| harness("no delimiter"))?), ""),
            _ => (TokenKind::Close(*tape.pick(&DELIMS, "close").ok_or_else(|| harness("no delimiter"))?), ""),
        })
    }

    /// The table and rows of `tokens`, interned from the last to the first when `backward`,
    /// the rows in the stream's own order.
    fn written(
        tokens: &[(TokenKind, &'static str)],
        backward: bool,
        seed: u64,
        plant: AtomPlant,
    ) -> Result<(Built<'static>, Guarded<'static, CapVec<u8>>), Broke> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = AtomsBuilder::planted(alloc, seed, plant);
        let mut interned = with alloc = alloc {
            guard(CapVec::from_elem(0, tokens.len()), alloc)
        };
        for step in 0..tokens.len() {
            let at = if backward { tokens.len() - 1 - step } else { step };
            let (kind, text) = tokens[at];
            interned.0[at] = builder.intern(kind, text).map_err(|_| harness("an atom was not interned"))?;
        }
        let built = builder.finish();
        let mut rows = guard(CapVec::<u8>::new(), alloc);
        with alloc = alloc {
            built.rows(&interned.0, &mut rows.0);
        }
        Ok((built, rows))
    }

    /// A random stream's rows read back are the stream, and its table's bytes do not depend on
    /// the order its atoms were interned in or on the hash's seed.
    fn rows_read_back(tape: &Tape, plant: AtomPlant) -> Result<(), Broke> {
        let alloc = blaze_own::testing::heap().alloc();
        let ctx = Ctx::root(Edition::E2021);
        let count = usize::try_from(tape.below(40, "tokens")).map_err(|_| harness("a count past the machine's word"))?;
        let mut tokens = with alloc = alloc {
            guard(CapVec::with_capacity(count), alloc)
        };
        let mut stream = TokenStream::new_in(alloc);
        for _ in 0..count {
            let (kind, text) = token(tape)?;
            stream.push(kind, text, ctx).map_err(|_| harness("a token was not pushed"))?;
            with alloc = alloc {
                tokens.0.push((kind, text));
            }
        }
        let (one, one_rows) = written(&tokens.0, false, 1, plant)?;
        let (two, two_rows) = written(&tokens.0, true, tape.below(u64::MAX, "seed"), plant)?;
        let atoms = Atoms::of(&one.atoms, &one.text).map_err(|_| Broke::Oracle("the written table is refused".into()))?;
        let back = TokenStream::from_rows(&atoms, &one_rows.0, ctx, alloc).map_err(|_| Broke::Oracle("the written rows are refused".into()))?;
        if back != stream {
            return Err(Broke::Oracle("a stream read back from its rows is not the stream".into()));
        }
        if one.atoms[..] != two.atoms[..] || one.text[..] != two.text[..] || one_rows.0[..] != two_rows.0[..] {
            return Err(Broke::Oracle("two interning orders of one stream wrote unequal bytes".into()));
        }
        Ok(())
    }

    /// Expected line: `test atoms::tests::rows_read_back_are_the_stream_whatever_the_interning_order ... ok`.
    #[test]
    fn rows_read_back_are_the_stream_whatever_the_interning_order() {
        blaze_sim::check(Config::cases(256), |tape: &Tape| rows_read_back(tape, AtomPlant::None));
    }

    /// The control: with the spacing's bits left out of the word the round trip is caught.
    #[test]
    fn control_a_dropped_spacing_is_caught() {
        blaze_sim::control(Config::cases(256), AtomPlant::None, AtomPlant::SpacingDropped, "a stream read back from its rows is not the stream", rows_read_back);
    }

    #[test]
    fn atom_validation_precedes_any_use_of_its_text() {
        let mut builder = AtomsBuilder::new_in(blaze_own::testing::heap().alloc(), 7);
        let name = TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone };
        assert!(builder.intern(name, "k#fn").is_err());
        let mut row = [0u8; super::ATOM];
        row[..4].copy_from_slice(&super::token_word(name).to_le_bytes());
        row[4] = 4;
        assert!(Atoms::of(&row, b"k#fn").is_err());
        let mut stream = TokenStream::new_in(blaze_own::testing::heap().alloc());
        for kind in [
            TokenKind::Open(Delim::Paren),
            TokenKind::Close(Delim::Paren),
            TokenKind::Punct { char: '+', spacing: Spacing::Alone },
        ] {
            row[..4].copy_from_slice(&super::token_word(kind).to_le_bytes());
            assert!(Atoms::of(&row, b"text").is_err());
            assert!(builder.intern(kind, "text").is_err());
            assert!(stream.push(kind, "text", Ctx::root(Edition::E2021)).is_err());
        }
        assert!(stream.is_empty());
        assert!(builder.is_empty());
        for suffix_len in [1u32, 5] {
            let lit = TokenKind::Literal { kind: LitKind::Integer, suffix_len, spacing: Spacing::Alone };
            assert_eq!(builder.intern(lit, "12é"), Err(AtomsError::Suffix { atom: 0 }));
            row[..4].copy_from_slice(&super::token_word(lit).to_le_bytes());
            row[8..].copy_from_slice(&suffix_len.to_le_bytes());
            assert_eq!(Atoms::of(&row, "12é".as_bytes()).err(), Some(AtomsError::Suffix { atom: 0 }));
        }
    }

    /// A table cut, or changed in one field, is refused by name; a row past the table too.
    #[test]
    fn a_wrong_table_is_refused_by_name() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut builder = AtomsBuilder::new_in(alloc, 7);
        let a = builder.intern(TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone }, "caf\u{e9}").expect("interned");
        let b = builder.intern(TokenKind::Punct { char: '+', spacing: Spacing::Joint }, "").expect("interned");
        assert_eq!(builder.intern(TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone }, "caf\u{e9}"), Ok(a));
        let built = builder.finish();
        let mut rows = guard(CapVec::<u8>::new(), alloc);
        with alloc = alloc {
            built.rows(&[a, b, a], &mut rows.0);
        }
        let atoms = Atoms::of(&built.atoms, &built.text).expect("the table is one");
        assert_eq!(atoms.len(), 2);
        assert_eq!(atoms.atom(built.ids[0]), Some((TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone }, "caf\u{e9}")));
        assert_eq!(atoms.atom(2), None);
        assert_eq!(Atoms::of(&built.atoms[..built.atoms.len() - 1], &built.text).err(), Some(AtomsError::CutAtom { len: 23 }));
        let cut = &built.text[..built.text.len() - 1];
        assert!(matches!(Atoms::of(&built.atoms, cut), Err(AtomsError::TextNotUtf8(error)) if error.error_len().is_none()));
        let copy = |bytes: &[u8]| with alloc = alloc { guard(CapVec::from_slice(bytes), alloc) };
        let mut longer = copy(&built.text);
        with alloc = alloc {
            longer.0.push(b'x');
        }
        assert_eq!(Atoms::of(&built.atoms, &longer.0).err(), Some(AtomsError::TextLeft { end: 5, len: 6 }));
        let ident = usize::try_from(built.ids[0]).expect("an id fits") * super::ATOM;
        let mut word = copy(&built.atoms);
        word.0[ident] = 7;
        assert!(matches!(Atoms::of(&word.0, &built.text).err(), Some(AtomsError::Word { .. })));
        let mut suffix = copy(&built.atoms);
        suffix.0[ident + 8] = 1;
        assert!(matches!(Atoms::of(&suffix.0, &built.text).err(), Some(AtomsError::Suffix { .. })));
        let mut inside = copy(&built.atoms);
        inside.0[ident + 4] = 4;
        assert!(matches!(Atoms::of(&inside.0, &built.text).err(), Some(AtomsError::TextEnd { .. })));
        let ctx = Ctx::root(Edition::E2021);
        assert_eq!(TokenStream::from_rows(&atoms, &rows.0[..5], ctx, alloc).err(), Some(AtomsError::CutRow { len: 5 }));
        assert_eq!(TokenStream::from_rows(&atoms, &[2, 0, 0, 0], ctx, alloc).err(), Some(AtomsError::NoSuchAtom { row: 0, id: 2 }));
        assert_eq!(TokenStream::from_rows(&atoms, &rows.0, ctx, alloc).map(|stream| stream.len()), Ok(3));
    }
}
