//! One crate's kept expansions as ONE set with ONE root: the entries are rows over columns the
//! whole set shares, and every token text is stored once per set.
//!
//! The form it replaces ([`MAGIC_V1`]) held each entry as a whole self-describing expansion
//! record (a blaze-format header and a 14-column root, about 400 of an entry's 2,500 bytes on
//! tempo), each token's text again in every entry, and each context's 32-byte keys again in
//! every entry. Here a set is, little-endian, every field fixed-width:
//!
//! ```text
//! head      magic (8)  count (u32)  atoms (u32)  atom text length (u32)  ids (u32)
//!           each column's byte length (u32 x COLS)
//! keys      count x 32: the call keys, ascending, no two equal
//! rows      count x COLS x u32: where entry i ends in each column (it starts where i-1 ends)
//! atoms     the token atom table of [`crate::atoms`] (the one home of the token row form):
//!           atoms x ATOM bytes (word, text end, suffix length), each distinct token once, in
//!           first-use order over the entries in key order
//! text      the atoms' texts
//! ids       ids x 32: the contexts' keys, each distinct one once, in first-use order
//! columns   COLS columns, each the entries' parts in key order
//! ```
//!
//! The columns ([`SetColumn`]): `Asked` (per entry its atom count, u32, then the atoms as
//! [`crate::kept::Asked`] writes them), `Tokens` (a token row of [`crate::atoms`], a u32 atom
//! id, per token), `Contexts` (per node its parent LEB128, its flags byte, then its keys as
//! LEB128 ids), and the expansion record's own columns kept byte for byte (each token's
//! context, the origins, nested calls, holes, reads, their text, diagnostics, notes and the
//! arm): those name tokens, notes and texts by index inside their entry, so a range of them is
//! a whole value. A literal's suffix length is in its atom, so a row alone is a whole token.
//!
//! An entry costs 32 bytes of key and `4 x COLS` of row beside its tokens' 4-byte atom ids:
//! no root, no padding, no text. [`KeptSet::open`] checks the head, every section's length
//! (a set cut anywhere is [`KeptError::Short`]), the key order and every row and atom range
//! once; an entry's bytes are decoded only when it is asked for, and a byte this crate does not
//! write is a typed [`RecordError`] naming the column, never a panic. The bytes are a function
//! of the entries (rule 25): sorted by key, the atom and id tables in first-use order over the
//! sorted entries, whatever order the entries were made in; two entries of one key with
//! different values are [`KeptError::TwoValues`] (rule 21).

use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;
use crate::atoms::wide;
use crate::guarded::{Guarded, GuardedVec, guard};

use crate::{
    atoms::{ATOM, Atoms, AtomsBuilder, AtomsError},
    error::Table,
    expansion::Expansion,
    kept::{AskedIter, KeptEntry, KeptError, narrow, KeptError::OutOfMemory as oom, u32_at},
    key::CallKey,
    limit::check_table,
    record::{COLUMNS, RecordColumn, RecordError, ctx_of, edition_of, token_of},
    tokens::{CtxNode, DefSite, Mark, MarkOf, Token, TokenKind, TokenStream, Transparency, index},
};

/// This form's magic: the set's version. A step of the layout steps it.
pub const MAGIC: [u8; 8] = *b"BZXSET5\0";
/// The first form: one whole expansion record per entry. Detected and rebuilt
/// ([`KeptError::OldForm`]), never misread.
pub const MAGIC_V1: [u8; 8] = *b"BZXSET1\0";
/// The second form: this one with 8-byte atoms and a per-entry suffix column. Detected and
/// rebuilt, never misread.
pub const MAGIC_V2: [u8; 8] = *b"BZXSET2\0";
/// The third form: before `Mark::local_inner` (bit 6 of Contexts flags). Detected and rebuilt,
/// never misread.
pub const MAGIC_V3: [u8; 8] = *b"BZXSET3\0";
/// The fourth form: before doc-comment provenance (`LitKind::DocStrRaw`, tag 11). Detected and
/// rebuilt, never misread.
pub const MAGIC_V4: [u8; 8] = *b"BZXSET4\0";

/// The atom builder's hash seed. It only spreads the builder's lookups: no byte of a set
/// depends on it ([`AtomsBuilder`]), so it is a constant, not an input.
const ATOM_SEED: u64 = 0x6b65_7074_2073_6574;

/// The set's columns, in the head's and each row's order.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SetColumn {
    Asked,
    Tokens,
    Ctxs,
    Contexts,
    Origins,
    Nested,
    Holes,
    Reads,
    ReadText,
    Diagnostics,
    Notes,
    Arm,
}

impl SetColumn {
    fn idx(self) -> usize {
        match self {
            Self::Asked => 0,
            Self::Tokens => 1,
            Self::Ctxs => 2,
            Self::Contexts => 3,
            Self::Origins => 4,
            Self::Nested => 5,
            Self::Holes => 6,
            Self::Reads => 7,
            Self::ReadText => 8,
            Self::Diagnostics => 9,
            Self::Notes => 10,
            Self::Arm => 11,
        }
    }
}

const COLS: usize = 12;
const KEY: usize = 32;
const ID: usize = 32;
const HEAD: usize = 8 + 4 * 4 + COLS * 4;

/// The columns kept byte for byte from an expansion record: the set's column and the record's.
const VERBATIM: [(SetColumn, RecordColumn); 9] = [
    (SetColumn::Ctxs, RecordColumn::Ctxs),
    (SetColumn::Origins, RecordColumn::Origins),
    (SetColumn::Nested, RecordColumn::Nested),
    (SetColumn::Holes, RecordColumn::Holes),
    (SetColumn::Reads, RecordColumn::Reads),
    (SetColumn::ReadText, RecordColumn::ReadText),
    (SetColumn::Diagnostics, RecordColumn::Diagnostics),
    (SetColumn::Notes, RecordColumn::Notes),
    (SetColumn::Arm, RecordColumn::Arm),
];

/// How many 32-byte keys a context node with `flags` holds: its outer mark's (bit 0), its
/// crate's, its module's (bit 5), as the expansion record writes them.
fn keys_of(flags: u8) -> usize {
    usize::from(flags & 1) + 1 + usize::from(flags >> 5 & 1)
}

/// A set read in place: its sections checked once by [`KeptSet::open`]; nothing is decoded
/// until an entry is asked for.
#[derive(Clone, Copy, Debug)]
pub struct KeptSet<'k> {
    count: usize,
    keys: &'k [u8],
    rows: &'k [u8],
    /// The token atoms, proved once by [`Atoms::of`] in `open`.
    atoms: Atoms<'k>,
    ids: &'k [u8],
    columns: [&'k [u8]; COLS],
}

impl<'k> KeptSet<'k> {
    /// The set `bytes` hold ([`write_set`]'s). Checked once: the magic (an earlier form is
    /// [`KeptError::OldForm`]), every section's length against the buffer (exactly: a cut set
    /// is [`KeptError::Short`], bytes past the last column [`KeptError::Trailing`]), the keys'
    /// order, every row's ranges and every atom's text range. Any alignment.
    pub fn open(bytes: &'k [u8]) -> Result<KeptSet<'k>, KeptError> {
        let magic = bytes.get(..8).ok_or(KeptError::Short { what: "its magic" })?;
        if magic == MAGIC_V1 || magic == MAGIC_V2 || magic == MAGIC_V3 || magic == MAGIC_V4 {
            return Err(KeptError::OldForm);
        }
        if magic != MAGIC {
            return Err(KeptError::Magic);
        }
        if bytes.len() < HEAD {
            return Err(KeptError::Short { what: "its head" });
        }
        let count = wide(u32_at(bytes, 8)?);
        let atoms = wide(u32_at(bytes, 12)?);
        let text_len = wide(u32_at(bytes, 16)?);
        let ids = wide(u32_at(bytes, 20)?);
        let mut lens = [0usize; COLS];
        for (column, len) in lens.iter_mut().enumerate() {
            *len = wide(u32_at(bytes, 24 + column * 4)?);
        }
        let mut at = HEAD;
        let mut take = |len: Option<usize>, what: &'static str| -> Result<&'k [u8], KeptError> {
            let end = len.and_then(|len| at.checked_add(len)).ok_or(KeptError::TooLarge)?;
            let part = bytes.get(at..end).ok_or(KeptError::Short { what })?;
            at = end;
            Ok(part)
        };
        let keys = take(count.checked_mul(KEY), "its keys")?;
        let rows = take(count.checked_mul(COLS * 4), "its rows")?;
        let atom_table = take(atoms.checked_mul(ATOM), "its atom table")?;
        let text = take(Some(text_len), "its atom texts")?;
        let id_table = take(ids.checked_mul(ID), "its context keys")?;
        let mut columns: [&'k [u8]; COLS] = [&[]; COLS];
        for (column, len) in columns.iter_mut().zip(lens) {
            *column = take(Some(len), "its columns")?;
        }
        if at != bytes.len() {
            return Err(KeptError::Trailing);
        }
        for (i, (prev, next)) in keys.chunks_exact(KEY).zip(keys.chunks_exact(KEY).skip(1)).enumerate() {
            if prev >= next {
                return Err(KeptError::KeyOrder { index: i + 1 });
            }
        }
        for (column, len) in lens.iter().enumerate() {
            let mut before = 0usize;
            for index in 0..count {
                let end = wide(u32_at(rows, (index * COLS + column) * 4)?);
                if end < before || end > *len {
                    return Err(KeptError::EntryEnd { index });
                }
                before = end;
            }
            if before != *len {
                return Err(KeptError::Table { what: "a column's bytes past its last entry", index: column });
            }
        }
        let atoms = Atoms::of(atom_table, text).map_err(|error| KeptError::Atoms { error })?;
        Ok(KeptSet { count, keys, rows, atoms, ids: id_table, columns })
    }

    /// How many expansions the set holds.
    pub fn len(&self) -> usize {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// The key at `index`, in ascending order, or the zero key outside the set.
    pub fn key(&self, index: usize) -> CallKey {
        let mut key = [0; KEY];
        if let Some(chunk) = self.keys.chunks_exact(KEY).nth(index) {
            key.copy_from_slice(chunk);
        }
        CallKey(ContentId(key))
    }

    /// Where `key` is in the key table: a binary search over the fixed-width keys.
    pub fn position(&self, key: &CallKey) -> Option<usize> {
        let (mut low, mut high) = (0usize, self.count);
        while low < high {
            let mid = low + (high - low) / 2;
            match self.keys.chunks_exact(KEY).nth(mid)?.cmp(key.0.0.as_slice()) {
                core::cmp::Ordering::Less => low = mid + 1,
                core::cmp::Ordering::Greater => high = mid,
                core::cmp::Ordering::Equal => return Some(mid),
            }
        }
        None
    }

    /// Entry `index`'s part of `column`. `index` is below [`KeptSet::len`]; its ranges were
    /// checked by `open`.
    fn range(&self, column: SetColumn, index: usize) -> Result<&'k [u8], KeptError> {
        let invalid = KeptError::EntryEnd { index };
        if index >= self.count {
            return Err(invalid);
        }
        let end = |at: usize| u32_at(self.rows, (at * COLS + column.idx()) * 4).map(wide);
        let start = if index == 0 { 0 } else { end(index - 1)? };
        let bytes = *self.columns.get(column.idx()).ok_or(invalid)?;
        bytes.get(start..end(index)?).ok_or(invalid)
    }

    /// Context key `id`; `None` past the table.
    fn id(&self, id: u64) -> Option<ContentId> {
        let at = usize::try_from(id).ok()?.checked_mul(ID)?;
        let bytes = self.ids.get(at..at.checked_add(ID)?)?;
        let mut key = [0u8; ID];
        key.copy_from_slice(bytes);
        Some(ContentId(key))
    }

    /// Entry `index` (below [`KeptSet::len`]), its asked atoms checked; its expansion is read
    /// only when asked ([`SetEntry::expansion`]).
    pub fn entry(&self, index: usize) -> Result<SetEntry<'k>, KeptError> {
        if index >= self.count {
            return Err(KeptError::EntryEnd { index });
        }
        let asked = self.range(SetColumn::Asked, index)?;
        let payload = asked.get(4..).ok_or(KeptError::Short { what: "an entry's asked count" })?;
        let asked = AskedIter::checked(payload, wide(u32_at(asked, 0)?))?;
        Ok(SetEntry { set: *self, index, asked })
    }

    /// The entry kept under `key`.
    pub fn find(&self, key: &CallKey) -> Result<Option<SetEntry<'k>>, KeptError> {
        match self.position(key) {
            Some(index) => self.entry(index).map(Some),
            None => Ok(None),
        }
    }
}

/// One entry of a set, its asked atoms checked: what a hit reads.
#[derive(Clone, Copy, Debug)]
pub struct SetEntry<'k> {
    set: KeptSet<'k>,
    index: usize,
    asked: AskedIter<'k>,
}

/// A column's bad byte, as the expansion record names one.
fn bad(column: RecordColumn, at: usize, what: &'static str) -> RecordError {
    RecordError::Invalid { column, at, what }
}

fn leb_in(bytes: &[u8], at: &mut usize, column: RecordColumn) -> Result<u64, RecordError> {
    let start = *at;
    blaze_leb128::read_u64(bytes, at).map_err(|error| RecordError::Leb { column, at: start, error })
}

impl<'k> SetEntry<'k> {
    /// Its index in the set.
    pub fn index(&self) -> usize {
        self.index
    }

    /// The cfg atoms the item walk asked when this was expanded, with their answers then.
    pub fn asked(&self) -> AskedIter<'k> {
        self.asked
    }

    /// The expansion, decoded once from the set's columns into `alloc`: equal to the one that
    /// was kept. A byte this crate does not write is a [`RecordError`] naming the column.
    pub fn expansion<'a>(&self, alloc: Alloc<'a>) -> Result<Expansion<'a>, RecordError> {
        with alloc = alloc {
            self.expansion_in()
        }
    }

    fn expansion_in<'a>(&self) -> Result<Expansion<'a>, RecordError> using alloc: Alloc<'a> {
        let set = &self.set;
        let range = |column, record| set.range(column, self.index)
            .map_err(|error| RecordError::Kept { column: record, index: self.index, error });
        let rows = range(SetColumn::Tokens, RecordColumn::Tokens)?;
        if rows.len() % 4 != 0 {
            return Err(bad(RecordColumn::Tokens, rows.len(), "a token row cut off by the column's end"));
        }
        let count = rows.len() / 4;
        let ctxs = range(SetColumn::Ctxs, RecordColumn::Ctxs)?;
        if ctxs.len() < count || range(SetColumn::Origins, RecordColumn::Origins)?.len() < count {
            return Err(bad(RecordColumn::Tokens, rows.len(), "more tokens than contexts or origins"));
        }
        let mut stream = TokenStream::new_in(alloc);
        stream.check_growth(count, 0).map_err(|error| RecordError::Stream { column: RecordColumn::Tokens, error })?;
        let mut nodes = guard(CapVec::new(), alloc);
        let contexts = range(SetColumn::Contexts, RecordColumn::Contexts)?;
        let column = RecordColumn::Contexts;
        let mut at = 0usize;
        while at < contexts.len() {
            let start = at;
            let parent = leb_in(contexts, &mut at, column)?;
            let parent = ctx_of(parent, &nodes.0).ok_or_else(|| bad(column, start, "a parent context not before it"))?;
            let flags = *contexts.get(at).ok_or_else(|| bad(column, at, "cut off by its end"))?;
            at += 1;
            let transparency =
                Transparency::from_byte(flags >> 1 & 0b11).ok_or_else(|| bad(column, start, "a mark of no transparency"))?;
            let edition = edition_of(u64::from(flags >> 3 & 0b11)).ok_or_else(|| bad(column, start, "a mark of no edition"))?;
            if flags >> 7 != 0 {
                return Err(bad(column, start, "a mark's flags with bits set no field uses"));
            }
            let local_inner = (flags >> 6 & 1) != 0;
            let mut key = || -> Result<ContentId, RecordError> {
                let id_at = at;
                let id = leb_in(contexts, &mut at, column)?;
                set.id(id).ok_or_else(|| bad(column, id_at, "a context key id past the set's keys"))
            };
            let of = match flags & 1 {
                0 => MarkOf::This,
                _ => MarkOf::Outer(key()?),
            };
            let krate = CrateItemKey(key()?);
            let module = match flags >> 5 & 1 {
                0 => None,
                _ => Some(ItemKey(key()?)),
            };
            let mark = Mark { of, transparency, edition, site: DefSite { krate, module }, local_inner };
            let ctx = stream.context(CtxNode { parent, mark }).map_err(|error| RecordError::Stream { column, error })?;
            if ctx.node() != Some(index(nodes.0.len())) {
                return Err(bad(column, start, "a context the table already holds"));
            }
            nodes.0.try_push(ctx).map_err(|failure| RecordError::Allocation { column, at: start, error: failure.why })?;
        }
        // Each token's context first (a LEB128 column), then the rows in one pass through the
        // atom table: room made once ([`Atoms::extend_rows`]), nothing pushed one by one.
        let mut token_ctxs = guard(CapVec::new(), alloc);
        let mut ctx_at = 0usize;
        for _ in 0..count {
            let ctx_start = ctx_at;
            let raw_ctx = leb_in(ctxs, &mut ctx_at, RecordColumn::Ctxs)?;
            let ctx = ctx_of(raw_ctx, &nodes.0).ok_or_else(|| bad(RecordColumn::Ctxs, ctx_start, "a token's context its table does not have"))?;
            token_ctxs.0.try_push(ctx).map_err(|failure| RecordError::Allocation {
                column: RecordColumn::Ctxs, at: ctx_start, error: failure.why,
            })?;
        }
        if ctx_at != ctxs.len() {
            return Err(bad(RecordColumn::Ctxs, ctx_at, "a context count that is not the token count"));
        }
        set.atoms.try_extend_rows(&mut stream, rows, |token| {
            token_ctxs.0.get(token).copied().ok_or(AtomsError::Stream(
                crate::error::StreamError::TooLarge { table: Table::Contexts },
            ))
        }).map_err(|error| match error {
            AtomsError::Stream(error) => RecordError::Stream { column: RecordColumn::Tokens, error },
            AtomsError::NoSuchAtom { row, .. } => bad(RecordColumn::Tokens, row * 4, "an atom id past the set's atoms"),
            AtomsError::CutRow { len } => bad(RecordColumn::Tokens, len, "token rows cut off by the column's end"),
            AtomsError::TooLarge => bad(RecordColumn::Tokens, rows.len(), "token rows exceed stream limits"),
            AtomsError::CutAtom { .. } | AtomsError::TextNotUtf8(_) | AtomsError::TextEnd { .. }
            | AtomsError::TextLeft { .. } | AtomsError::Word { .. } | AtomsError::Suffix { .. } =>
                bad(RecordColumn::Tokens, 0, "invalid token atom table"),
        })?;
        let mut rest: [&[u8]; COLUMNS] = [&[]; COLUMNS];
        for (set_column, record_column) in VERBATIM {
            if set_column != SetColumn::Ctxs {
                *record_column.select(&mut rest) = range(set_column, record_column)?;
            }
        }
        Expansion::read_after_tokens(rest, stream, alloc)
    }
}

/// One expansion handed to [`write_set`]: made this solve (its [`crate::kept::write_entry`]
/// bytes) or found again in the earlier set.
#[derive(Clone, Copy, Debug)]
pub enum SetSource<'s> {
    Entry(&'s [u8]),
    Kept(SetEntry<'s>),
}

/// The planted bug of the tests ([`write_set_planted`]): nothing else writes one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SetPlant {
    None,
    /// The first entry's `Tokens` row ends one token late: its expansion takes the second
    /// entry's first token.
    RowOffByOne,
}

/// One entry's parts while the set is written: what is copied as it is, and how many of the
/// gathered uses are its.
#[derive(Clone, Copy)]
struct Shape<'s> {
    asked: &'s [u8],
    asked_count: u32,
    tokens: usize,
    nodes: usize,
    verbatim: [&'s [u8]; VERBATIM.len()],
}

/// The uses gathered over the entries in key order: each token interned in the one atom table
/// (its id, in interning order), each context node's (parent, flags), each context key.
struct Uses<'b> {
    atoms: AtomsBuilder<'b>,
    tokens: Guarded<'b, CapVec<u32>>,
    nodes: Guarded<'b, CapVec<(u64, u8)>>,
    ids: Guarded<'b, CapVec<[u8; ID]>>,
}

/// Entry `index`'s parts from `source`, its tokens interned and its other uses pushed onto
/// `uses`. A made entry's columns are the record's (a literal's suffix length from the record's
/// suffix column, into its atom); a kept one's are the earlier set's, its atoms and key ids
/// looked up there.
fn gather<'s>(source: SetSource<'s>, index: usize, uses: &mut Uses<'_>) -> Result<Shape<'s>, KeptError> using alloc: Alloc<'_> {
    let bad = |what: &'static str| KeptError::Table { what, index };
    let atoms_error = |error| KeptError::Atoms { error };
    let stream_error = |error| KeptError::Stream { index, error };
    let leb = |bytes: &[u8], at: &mut usize, column| {
        let start = *at;
        blaze_leb128::read_u64(bytes, at).map_err(|error| KeptError::Leb { index, column, at: start, error })
    };
    let (tokens_before, nodes_before) = (uses.tokens.0.len(), uses.nodes.0.len());
    let mut verbatim: [&'s [u8]; VERBATIM.len()] = [&[]; VERBATIM.len()];
    // The set's token column counts bytes, including rows from earlier entries.
    let token_room = (wide(u32::MAX) / 4).checked_sub(tokens_before).ok_or(KeptError::TooLarge)?;
    let (asked, asked_count) = match source {
        SetSource::Entry(bytes) => {
            let entry = KeptEntry::open(bytes)?;
            let mut columns = entry.columns();
            let mut column = |col: RecordColumn| *col.select(&mut columns);
            let words = column(RecordColumn::Tokens);
            let (lens, text) = (column(RecordColumn::TextLens), column(RecordColumn::Text));
            let suffixes = column(RecordColumn::Suffixes);
            if words.len() % 4 != 0 {
                return Err(bad("an entry's token entries cut off"));
            }
            if words.len() / 4 > token_room {
                return Err(KeptError::TooLarge);
            }
            check_table::<Token>(0, words.len() / 4, Table::Tokens).map_err(stream_error)?;
            check_table::<u8>(0, text.len(), Table::Text).map_err(stream_error)?;
            let (mut len_at, mut text_at, mut suffix_at) = (0usize, 0usize, 0usize);
            for word in words.chunks_exact(4) {
                let word = u32_at(word, 0)?;
                let len = leb(lens, &mut len_at, RecordColumn::TextLens)?;
                let len = usize::try_from(len).map_err(|_| bad("an entry's token texts"))?;
                let end = text_at.checked_add(len).ok_or_else(|| bad("an entry's token texts"))?;
                let part = text.get(text_at..end).ok_or_else(|| bad("an entry's token texts"))?;
                let token_text = core::str::from_utf8(part).map_err(|error| KeptError::TokenUtf8 { index, at: text_at, error })?;
                let mut kind = token_of(word).ok_or_else(|| bad("an entry's token word"))?;
                if let TokenKind::Literal { kind: lit, spacing, .. } = kind {
                    let suffix_len = leb(suffixes, &mut suffix_at, RecordColumn::Suffixes)?;
                    let suffix_len = u32::try_from(suffix_len).map_err(|_| bad("an entry's literal suffixes"))?;
                    kind = TokenKind::Literal { kind: lit, suffix_len, spacing };
                }
                let id = uses.atoms.intern(kind, token_text).map_err(atoms_error)?;
                uses.tokens.0.try_push(id).map_err(|failure| oom(failure.why))?;
                text_at = end;
            }
            if len_at != lens.len() || text_at != text.len() || suffix_at != suffixes.len() {
                return Err(bad("an entry's token texts or suffixes past its tokens"));
            }
            let contexts = column(RecordColumn::Contexts);
            let mut at = 0usize;
            while at < contexts.len() {
                check_table::<CtxNode>(uses.nodes.0.len() - nodes_before, 1, Table::Contexts)
                    .map_err(stream_error)?;
                let parent = leb(contexts, &mut at, RecordColumn::Contexts)?;
                let flags = *contexts.get(at).ok_or_else(|| bad("an entry's contexts cut off"))?;
                at += 1;
                uses.nodes.0.try_push((parent, flags)).map_err(|failure| oom(failure.why))?;
                for _ in 0..keys_of(flags) {
                    let key = contexts.get(at..at + ID).ok_or_else(|| bad("an entry's context keys cut off"))?;
                    let mut id = [0u8; ID];
                    id.copy_from_slice(key);
                    uses.ids.0.try_push(id).map_err(|failure| oom(failure.why))?;
                    at += ID;
                }
            }
            for (place, (_, record_column)) in verbatim.iter_mut().zip(VERBATIM) {
                *place = column(record_column);
            }
            let (asked, count) = entry.asked().raw();
            (asked, narrow(count)?)
        }
        SetSource::Kept(entry) => {
            let set = &entry.set;
            let atoms = set.range(SetColumn::Tokens, entry.index)?;
            if atoms.len() % 4 != 0 {
                return Err(bad("a kept entry's atom ids cut off"));
            }
            if atoms.len() / 4 > token_room {
                return Err(KeptError::TooLarge);
            }
            check_table::<Token>(0, atoms.len() / 4, Table::Tokens).map_err(stream_error)?;
            let mut text_len = 0;
            for id in atoms.chunks_exact(4) {
                let atom = set.atoms.atom(u32_at(id, 0)?);
                let (kind, text) = atom.ok_or_else(|| bad("a kept entry's atom id"))?;
                check_table::<u8>(text_len, text.len(), Table::Text).map_err(stream_error)?;
                text_len += text.len();
                let id = uses.atoms.intern(kind, text).map_err(atoms_error)?;
                uses.tokens.0.try_push(id).map_err(|failure| oom(failure.why))?;
            }
            let contexts = set.range(SetColumn::Contexts, entry.index)?;
            let mut at = 0usize;
            while at < contexts.len() {
                check_table::<CtxNode>(uses.nodes.0.len() - nodes_before, 1, Table::Contexts)
                    .map_err(stream_error)?;
                let parent = leb(contexts, &mut at, RecordColumn::Contexts)?;
                let flags = *contexts.get(at).ok_or_else(|| bad("a kept entry's contexts cut off"))?;
                at += 1;
                uses.nodes.0.try_push((parent, flags)).map_err(|failure| oom(failure.why))?;
                for _ in 0..keys_of(flags) {
                    let id = leb(contexts, &mut at, RecordColumn::Contexts)?;
                    let key = set.id(id).ok_or_else(|| bad("a kept entry's context key id"))?;
                    uses.ids.0.try_push(key.0).map_err(|failure| oom(failure.why))?;
                }
            }
            for (place, (set_column, _)) in verbatim.iter_mut().zip(VERBATIM) {
                *place = set.range(set_column, entry.index)?;
            }
            let (asked, count) = entry.asked.raw();
            (asked, narrow(count)?)
        }
    };
    Ok(Shape {
        asked,
        asked_count,
        tokens: uses.tokens.0.len() - tokens_before,
        nodes: uses.nodes.0.len() - nodes_before,
        verbatim,
    })
}

/// Whether two expansions under one key are one value: equal entry bytes, one kept entry, or
/// (a made one beside a kept one) equal asked atoms and equal expansions, decoded in `alloc`.
fn same(key: CallKey, a: SetSource<'_>, b: SetSource<'_>, alloc: Alloc<'_>) -> Result<bool, KeptError> {
    match (a, b) {
        (SetSource::Entry(x), SetSource::Entry(y)) => return Ok(x == y),
        (SetSource::Kept(x), SetSource::Kept(y)) => {
            if x.index == y.index && core::ptr::eq(x.set.keys, y.set.keys) {
                return Ok(true);
            }
        }
        (SetSource::Kept(_), SetSource::Entry(_)) | (SetSource::Entry(_), SetSource::Kept(_)) => {}
    }
    let unreadable = |_| KeptError::Unreadable { key };
    let (asked_a, expansion_a) = match a {
        SetSource::Entry(bytes) => {
            let entry = KeptEntry::open(bytes)?;
            (entry.asked(), entry.expansion(alloc).map_err(unreadable)?)
        }
        SetSource::Kept(entry) => (entry.asked(), entry.expansion(alloc).map_err(unreadable)?),
    };
    let (asked_b, expansion_b) = match b {
        SetSource::Entry(bytes) => {
            let entry = KeptEntry::open(bytes)?;
            (entry.asked(), entry.expansion(alloc).map_err(unreadable)?)
        }
        SetSource::Kept(entry) => (entry.asked(), entry.expansion(alloc).map_err(unreadable)?),
    };
    Ok(Iterator::eq(asked_a, asked_b) && expansion_a == expansion_b)
}

/// For each of `uses`, its id; and for each id, its first use. Equal uses share an id; ids
/// count up in the order of each value's first use, so the table is a function of the uses'
/// sequence alone (rule 25). No hashing: one sort of the use indices.
fn intern<'b, T: Ord>(
    uses: &[T],
) -> Result<(Guarded<'b, CapVec<u32>>, Guarded<'b, CapVec<u32>>), KeptError> using alloc: Alloc<'b> {
    let n = uses.len();
    let n32 = narrow(n)?;
    let mut order_storage = guard(CapVec::<u32>::try_with_capacity(n).map_err(oom)?, alloc);
    let order = &mut order_storage.0;
    for use_at in 0..n32 {
        order.try_push(use_at).map_err(|failure| oom(failure.why))?;
    }
    order.sort_unstable_by(|&a, &b| uses.get(wide(a)).cmp(&uses.get(wide(b))).then(a.cmp(&b)));
    // Group equal values in sorted order, then assign ids in original use order.
    let mut group_storage = guard(CapVec::<u32>::try_with_capacity(n).map_err(oom)?, alloc);
    let group = &mut group_storage.0;
    for _ in 0..n {
        group.try_push(0).map_err(|failure| oom(failure.why))?;
    }
    let mut previous = None;
    let mut groups = 0usize;
    for &use_at in order.iter() {
        let index = wide(use_at);
        let invalid = KeptError::Table { what: "an invalid use index", index };
        let value = uses.get(index).ok_or(invalid)?;
        if previous != Some(value) {
            groups += 1;
            previous = Some(value);
        }
        *group.get_mut(index).ok_or(invalid)? = narrow(groups - 1)?;
    }
    // Reuse the sort scratch. The largest valid id is at most n - 1.
    order.fill(u32::MAX);
    let mut first_of_storage = guard(CapVec::<u32>::try_with_capacity(groups).map_err(oom)?, alloc);
    let first_of = &mut first_of_storage.0;
    for (index, place) in group.iter_mut().enumerate() {
        let id = order.get_mut(wide(*place)).ok_or(KeptError::Table { what: "an invalid use group", index })?;
        if *id == u32::MAX {
            *id = narrow(first_of.len())?;
            first_of.try_push(narrow(index)?).map_err(|failure| oom(failure.why))?;
        }
        *place = *id;
    }
    Ok((group_storage, first_of_storage))
}

fn put_leb(out: &mut CapVec<u8>, value: u64) -> Result<(), KeptError> using alloc: Alloc<'_> {
    let (bytes, len) = blaze_leb128::encode_u64(value);
    out.try_extend_from_slice(bytes.get(..len).ok_or(KeptError::TooLarge)?).map_err(oom)
}

/// The set of `entries`, in `alloc` (the caller's frame; every growth fallible,
/// [`KeptError::OutOfMemory`]): sorted here by key, so the bytes do not depend on the order the
/// entries were made in. Two entries of one key with one value are one; with different values,
/// [`KeptError::TwoValues`].
pub fn write_set<'b>(entries: &mut [(CallKey, SetSource<'_>)], alloc: Alloc<'b>) -> Result<GuardedVec<'b, u8>, KeptError> {
    with alloc = alloc {
        write_set_planted(entries, SetPlant::None)
    }
}

/// [`write_set`] with a planted bug, for the test that must catch it.
pub fn write_set_planted<'b>(
    entries: &mut [(CallKey, SetSource<'_>)],
    plant: SetPlant,
) -> Result<GuardedVec<'b, u8>, KeptError> using alloc: Alloc<'b> {
    narrow(entries.len())?;
    entries.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    let mut key_storage = guard(CapVec::<CallKey>::try_with_capacity(entries.len()).map_err(oom)?, alloc);
    let keys = &mut key_storage.0;
    let mut shape_storage = guard(CapVec::<Shape<'_>>::try_with_capacity(entries.len()).map_err(oom)?, alloc);
    let shapes = &mut shape_storage.0;
    let mut uses = Uses {
        atoms: AtomsBuilder::new_in(alloc, ATOM_SEED),
        tokens: guard(CapVec::new(), alloc),
        nodes: guard(CapVec::new(), alloc),
        ids: guard(CapVec::new(), alloc),
    };
    let mut at = 0usize;
    while let Some(&(key, first)) = entries.get(at) {
        let mut next = at + 1;
        while let Some(&(next_key, source)) = entries.get(next) {
            if next_key != key {
                break;
            }
            if !same(key, first, source, alloc)? {
                return Err(KeptError::TwoValues { key });
            }
            next += 1;
        }
        shapes.try_push(gather(first, keys.len(), &mut uses)?).map_err(|failure| oom(failure.why))?;
        keys.try_push(key).map_err(|failure| oom(failure.why))?;
        at = next;
    }
    // The atoms were interned over the entries in key order: their first-use order is a
    // function of the entries (rule 25).
    let Uses { atoms, tokens: interned, nodes: node_uses, ids: id_uses } = uses;
    let built = atoms.finish_first_use();
    let (key_ids, key_first) = intern(&id_uses.0)?;
    let (key_ids, key_first) = (&key_ids.0, &key_first.0);
    // Pre-size every output column in one exact pass to prevent 12-way interleaved bump-arena doubling.
    let mut col_caps = [0u32; COLS];
    let mut add = |column: SetColumn, bytes: usize| -> Result<(), KeptError> {
        let cap = col_caps.get_mut(column.idx()).ok_or(KeptError::TooLarge)?;
        *cap = cap.checked_add(narrow(bytes)?).ok_or(KeptError::TooLarge)?;
        Ok(())
    };
    add(SetColumn::Tokens, interned.0.len() * 4)?;
    for shape in shapes.iter() {
        add(SetColumn::Asked, 4 + shape.asked.len())?;
        for (bytes, (set_column, _)) in shape.verbatim.iter().zip(VERBATIM) {
            add(set_column, bytes.len())?;
        }
    }
    let mut key_use_scan = key_ids.iter();
    for &(parent, flags) in node_uses.0.iter() {
        add(SetColumn::Contexts, blaze_leb128::encode_u64(parent).1 + 1)?;
        for _ in 0..keys_of(flags) {
            let id = *key_use_scan.next().ok_or(KeptError::Short { what: "context key ids" })?;
            add(SetColumn::Contexts, blaze_leb128::encode_u64(u64::from(id)).1)?;
        }
    }
    let (atom_table, text) = (&built.atoms, &built.text);
    let row_bytes = shapes.len().checked_mul(COLS * 4).ok_or(KeptError::TooLarge)?;
    let key_bytes = keys.len().checked_mul(KEY).ok_or(KeptError::TooLarge)?;
    let id_bytes = key_first.len().checked_mul(ID).ok_or(KeptError::TooLarge)?;
    let mut total = HEAD;
    for size in [key_bytes, row_bytes, atom_table.len(), text.len(), id_bytes] {
        total = total.checked_add(size).ok_or(KeptError::TooLarge)?;
    }
    for cap in col_caps {
        total = total.checked_add(wide(cap)).ok_or(KeptError::TooLarge)?;
    }
    if isize::try_from(total).is_err() {
        return Err(KeptError::TooLarge);
    }
    let mut columns: [Guarded<'b, CapVec<u8>>; COLS] = core::array::from_fn(|_| guard(CapVec::new(), alloc));
    for (col, cap) in columns.iter_mut().zip(col_caps) {
        if cap > 0 {
            col.0.try_reserve_exact(wide(cap)).map_err(oom)?;
        }
    }
    let mut rows = guard(CapVec::<u8>::try_with_capacity(row_bytes).map_err(oom)?, alloc);
    let mut token_ids = interned.0.iter();
    let mut nodes = node_uses.0.iter();
    let mut context_ids = key_ids.iter();
    for (index, shape) in shapes.iter().enumerate() {
        let asked = &mut columns.get_mut(SetColumn::Asked.idx()).ok_or(KeptError::TooLarge)?.0;
        asked.try_extend_from_slice(&shape.asked_count.to_le_bytes()).map_err(oom)?;
        asked.try_extend_from_slice(shape.asked).map_err(oom)?;
        let tokens = &mut columns.get_mut(SetColumn::Tokens.idx()).ok_or(KeptError::TooLarge)?.0;
        for _ in 0..shape.tokens {
            let id = *token_ids.next().ok_or(KeptError::Short { what: "token ids" })?;
            let atom = built.ids.get(wide(id)).ok_or(KeptError::Table { what: "an invalid token id", index })?;
            tokens.try_extend_from_slice(&atom.to_le_bytes()).map_err(oom)?;
        }
        let contexts = &mut columns.get_mut(SetColumn::Contexts.idx()).ok_or(KeptError::TooLarge)?.0;
        for _ in 0..shape.nodes {
            let &(parent, flags) = nodes.next().ok_or(KeptError::Short { what: "context nodes" })?;
            put_leb(contexts, parent)?;
            contexts.try_push(flags).map_err(|failure| oom(failure.why))?;
            for _ in 0..keys_of(flags) {
                let id = *context_ids.next().ok_or(KeptError::Short { what: "context key ids" })?;
                put_leb(contexts, u64::from(id))?;
            }
        }
        for (bytes, (set_column, _)) in shape.verbatim.iter().zip(VERBATIM) {
            columns.get_mut(set_column.idx()).ok_or(KeptError::TooLarge)?.0.try_extend_from_slice(bytes).map_err(oom)?;
        }
        for (column, bytes) in columns.iter().enumerate() {
            let mut end = bytes.0.len();
            if plant == SetPlant::RowOffByOne && index == 0 && column == SetColumn::Tokens.idx() {
                end += 4;
            }
            rows.0.try_extend_from_slice(&narrow(end)?.to_le_bytes()).map_err(oom)?;
        }
    }
    let mut storage = guard(CapVec::<u8>::try_with_capacity(total).map_err(oom)?, alloc);
    let out = &mut storage.0;
    out.try_extend_from_slice(&MAGIC).map_err(oom)?;
    for count in [keys.len(), atom_table.len() / ATOM, text.len(), key_first.len()] {
        out.try_extend_from_slice(&narrow(count)?.to_le_bytes()).map_err(oom)?;
    }
    for column in &columns {
        out.try_extend_from_slice(&narrow(column.0.len())?.to_le_bytes()).map_err(oom)?;
    }
    for key in keys.iter() {
        out.try_extend_from_slice(&key.0.0).map_err(oom)?;
    }
    out.try_extend_from_slice(&rows.0).map_err(oom)?;
    out.try_extend_from_slice(atom_table).map_err(oom)?;
    out.try_extend_from_slice(text).map_err(oom)?;
    for &first in key_first.iter() {
        let key = id_uses.0.get(wide(first)).ok_or(KeptError::Table { what: "an invalid first use", index: wide(first) })?;
        out.try_extend_from_slice(key).map_err(oom)?;
    }
    for column in &columns {
        out.try_extend_from_slice(&column.0).map_err(oom)?;
    }
    Ok(GuardedVec::new(storage))
}
