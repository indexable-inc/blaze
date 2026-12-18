//! The origin column of an expansion's TEXT (drive.md, "A finding inside an expansion is
//! reported where its tokens came from", ruled 20:57).
//!
//! An expansion's rendered text keeps, for each token it wrote, the byte range the token has in
//! that text and where the token came from: the n-th token of the call's text as written, a
//! token of the macro's definition, or made by the macro ([`TextOrigin`]). Input tokens are kept
//! by INDEX, never by a position in the calling text (rule 71): the reader lexes the call's
//! input as it is today ([`input_places`]) and maps an index to its bytes there, so a call whose
//! input moved, or whose whitespace changed under one key, maps right (rule 21: no position of
//! the calling text is held under the call's key).
//!
//! The task that MAKES a finding in expanded text maps its range with [`map_range`] before
//! filing it: when every token of the range is an input token, the finding is filed at those
//! tokens' bytes in the user's text; otherwise at the call, naming the macro as written. A nested
//! expansion maps through each level in turn (the driver is the caller's loop: front2
//! expansion_origin.rs).
//!
//! The same column carries each token's MARK (drive.md, "A token keeps its mark", ruled 21:27:
//! one column for both): the innermost mark of the token's context ([`TextMark`]), `None` for a
//! token as written at the call. The const-intrinsics piece resolves a path by its first
//! segment's mark through it.
//!
//! Form (little-endian, read in place, checked once by [`OriginsRef::open`]): a row count u32, a
//! mark count u32, then the marks ([`MARK`] bytes each, sorted by their bytes and each once: the
//! output is a function of the marks, not of their order), then the rows ([`ROW`] bytes each,
//! sorted by start and not overlapping): the token's start and end in the expansion's text (u32
//! each), its origin's tag (u32) and value (u32), and its mark's index in the table (u32,
//! [`NO_MARK`] for none). Tags: 0 input, 1 attribute argument, 2 definition, 3 a
//! `macro m(params)`'s parameter, 4 made, 5 an input token that is not as written (an item the
//! attribute walk rewrote, `cfg_attr`). A mark: the definition's crate key (32), a module flag
//! u32 (0 none, 1 one) and the module's key (32, zero for none), the transparency's byte plus
//! `LOCAL_INNER_BIT` as a u32, the edition's byte as a u32, and the local hygiene hash as a u64.
//! Sans-IO, no recursion; everything allocated is in the caller's `alloc`.

use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::{Alloc, LinearGuard};
use blaze_own::cap::Vec;
use crate::atoms::wide;
use crate::guarded::{Guarded, GuardedVec, guard};

use crate::error::LexError;
use crate::{DefSite, Edition, TokenOrigin, TokenStream, Transparency};

/// One row's bytes.
pub const ROW: usize = 20;
/// One mark's bytes.
pub const MARK: usize = 32 + 4 + 32 + 4 + 4 + 8;
/// A row's mark index for a token with no mark.
pub const NO_MARK: u32 = u32::MAX;
/// The column's head: its row count and mark count.
const HEAD: usize = 8;

/// Flag bit packed into the 4-byte transparency word (`bytes[68..72]`) for
/// `#[macro_export(local_inner_macros)]` token hygiene.
const LOCAL_INNER_BIT: u32 = 1 << 8;

/// A token's mark as the column keeps it: the innermost mark of its context (blaze-expand
/// `TokenStream::hygiene`): where the macro is defined, how it resolves names, the edition
/// the token is read in, whether it came from a `#[macro_export(local_inner_macros)]` body,
/// and the content-addressed local hygiene hash of its non-transparent expansion chain
/// ([`crate::local_hygiene`], `0` when transparent or absent).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct TextMark {
    pub site: DefSite,
    pub transparency: Transparency,
    pub edition: Edition,
    pub local_inner: bool,
    pub hygiene: u64,
}

impl TextMark {
    /// The column's form of an expansion's mark (without a local-hygiene chain: `hygiene: 0`).
    pub fn of(mark: crate::tokens::Mark) -> TextMark {
        TextMark {
            site: mark.site,
            transparency: mark.transparency,
            edition: mark.edition,
            local_inner: mark.local_inner,
            hygiene: 0,
        }
    }

    /// The stream mark a token of a text keeps when the text is lexed again
    /// ([`crate::tokens::lex_marked`]): this mark's site, transparency, edition and
    /// `local_inner` flag, of an earlier expansion ([`crate::MarkOf::Outer`], never `This`: a
    /// call's input holds no mark of the call's own, `ExpandError::Unsealed`), named by a key
    /// hashed from the mark's hygiene identity (`site`, `transparency`, `hygiene`).
    ///
    /// Keeping `self.transparency` and folding `self.hygiene` pairs with [`Self::local_hygiene`]
    /// in `blaze-zir` (`Machine::hygiene_at`): both the item's own tokens and any token
    /// re-lexed into an inner macro call compute the exact same [`crate::local_hygiene`], so an
    /// item-level macro's own bindings match across inner calls (`proptest!`), call-site
    /// parameters stay hygienically separate from def-site template identifiers (`cold!` in
    /// `blaze-sys`), and tokens from distinct invocations of the same recursive `macro_rules!`
    /// (e.g. `prost::encoding::varint!` Arm 1 vs Arm 2) stay hygienically distinct.
    pub fn as_outer_mark(self) -> crate::tokens::Mark {
        // Hash only hygiene identity (`site` + `transparency` + `hygiene`), not `edition`: when a
        // `Transparent` proc-macro of one edition is invoked inside a `SemiOpaque`/`Opaque`
        // macro of another edition, its tokens carry the enclosing macro's `site`/`transparency`
        // and `hygiene` with the proc-macro's `edition` and must still share `local_hygiene` with
        // the enclosing macro's own tokens.
        let mut hasher = blaze_ids::Hasher::new("blaze v2 text mark expansion 1");
        hasher.part(&self.site.krate.0.0);
        match self.site.module {
            Some(module) => {
                hasher.part(&1u32.to_le_bytes());
                hasher.part(&module.0.0);
            }
            None => {
                hasher.part(&0u32.to_le_bytes());
                hasher.part(&[0u8; 32]);
            }
        }
        hasher.part(&u32::from(self.transparency.byte()).to_le_bytes());
        hasher.part(&self.hygiene.to_le_bytes());
        crate::tokens::Mark {
            of: crate::tokens::MarkOf::Outer(hasher.finish()),
            transparency: self.transparency,
            edition: self.edition,
            site: self.site,
            local_inner: self.local_inner,
        }
    }

    /// The local hygiene of a word carrying this mark in an item's own text, matching
    /// [`crate::local_hygiene`] for a single `CtxNode` of [`Self::as_outer_mark`]: 0 when
    /// transparent, otherwise the same non-zero hash.
    pub fn local_hygiene(self) -> u64 {
        if self.transparency == Transparency::Transparent {
            return 0;
        }
        let mark = self.as_outer_mark();
        let crate::tokens::MarkOf::Outer(key) = mark.of else {
            return 0;
        };
        let mut h = blaze_ids::Hasher::new(crate::body::LOCAL_HYGIENE_DOMAIN);
        h.id(&key);
        h.part(&[u8::from(mark.transparency == Transparency::Opaque)]);
        let id = h.finish();
        let [a, b, c, d, e, f, g, h, ..] = id.0;
        u64::from_le_bytes([a, b, c, d, e, f, g, h]) | 1
    }

    /// The mark's [`MARK`] bytes, little-endian: the crate key (32), the module flag u32 (0 none,
    /// 1 some), the module key (32, zero for none), the transparency byte plus `LOCAL_INNER_BIT`
    /// as u32, the edition byte as u32, and the local hygiene hash as u64. One mark has one form:
    /// the column's table and the lowered body's marks (blaze-zir) both keep these bytes.
    pub fn to_bytes(self) -> [u8; MARK] {
        let mut out = [0u8; MARK];
        let (present, module) = match self.site.module {
            Some(key) => (1u32, key.0.0),
            None => (0u32, [0u8; 32]),
        };
        let flags = u32::from(self.transparency.byte()) | if self.local_inner { LOCAL_INNER_BIT } else { 0 };
        let bytes = self.site.krate.0.0.into_iter()
            .chain(present.to_le_bytes())
            .chain(module)
            .chain(flags.to_le_bytes())
            .chain(u32::from(self.edition.byte()).to_le_bytes())
            .chain(self.hygiene.to_le_bytes());
        for (slot, byte) in out.iter_mut().zip(bytes) {
            *slot = byte;
        }
        out
    }

    /// The mark [`to_bytes`](TextMark::to_bytes) wrote, or `None` for bytes no mark writes: a
    /// length other than [`MARK`], a flag other than 0 or 1, a nonzero module key under flag 0,
    /// unknown flag bits, a transparency or edition no byte names, a non-zero `hygiene` under
    /// [`Transparency::Transparent`], or a non-zero even `hygiene` (every [`crate::local_hygiene`]
    /// hash has bit 0 set).
    pub fn from_bytes(bytes: &[u8]) -> Option<TextMark> {
        if bytes.len() != MARK {
            return None;
        }
        let krate = CrateItemKey(ContentId(bytes.get(..32)?.try_into().ok()?));
        let key = ContentId(bytes.get(36..68)?.try_into().ok()?);
        let module = match u32_at(bytes, 32)? {
            0 if key.0 == [0; 32] => None,
            1 => Some(ItemKey(key)),
            _ => return None,
        };
        let flags = u32_at(bytes, 68)?;
        if (flags & !(0xff | LOCAL_INNER_BIT)) != 0 {
            return None;
        }
        let transparency = Transparency::from_byte(u8::try_from(flags & 0xff).ok()?)?;
        let local_inner = (flags & LOCAL_INNER_BIT) != 0;
        let edition = Edition::from_byte(u8::try_from(u32_at(bytes, 72)?).ok()?)?;
        let hygiene = u64::from_le_bytes(bytes.get(76..84)?.try_into().ok()?);
        if transparency == Transparency::Transparent && hygiene != 0 {
            return None;
        }
        if hygiene != 0 && (hygiene & 1) == 0 {
            return None;
        }
        Some(TextMark { site: DefSite { krate, module }, transparency, edition, local_inner, hygiene })
    }
}

/// Where a token of an expansion's text came from, in the call's text as written.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TextOrigin {
    /// The token at this index of the call's input as written, lexed by [`input_places`] in the
    /// call's [`InputShape`].
    Input(u32),
    /// Of the attribute's arguments.
    AttrArgs(u32),
    /// Of the macro's definition.
    Def(u32),
    /// Of a `macro m(params)` definition's parameters.
    Params(u32),
    /// Made by the macro.
    Made,
    /// A token of the macro's input that is not a token of the call as written: the attribute
    /// walk rewrote it (a `cfg_attr` applied, an attribute taken off).
    InputRewritten,
}

impl TextOrigin {
    fn tag(self) -> (u32, u32) {
        match self {
            TextOrigin::Input(at) => (0, at),
            TextOrigin::AttrArgs(at) => (1, at),
            TextOrigin::Def(at) => (2, at),
            TextOrigin::Params(at) => (3, at),
            TextOrigin::Made => (4, 0),
            TextOrigin::InputRewritten => (5, 0),
        }
    }

    fn of_tag(tag: u32, value: u32) -> Option<TextOrigin> {
        Some(match tag {
            0 => TextOrigin::Input(value),
            1 => TextOrigin::AttrArgs(value),
            2 => TextOrigin::Def(value),
            3 => TextOrigin::Params(value),
            4 if value == 0 => TextOrigin::Made,
            5 if value == 0 => TextOrigin::InputRewritten,
            _ => return None,
        })
    }
}

/// How the macro's input indexes relate to the call's text as written.
#[derive(Clone, Copy, Debug)]
pub enum InputIndex<'m> {
    /// The macro's input IS the call's input as written (a function-like call:
    /// [`crate::lex_inside`] of the text between its delimiters).
    AsWritten,
    /// The macro's input is the item the attribute walk made of the call's text: entry `i` is
    /// the index, in the call's text as written, of the macro's input token `i` ([`align_suffix`]),
    /// `None` for one the walk rewrote.
    Aligned(&'m [Option<u32>]),
}

/// A token's origin as the column keeps it: the expander's [`TokenOrigin`] with an input index
/// carried into the call's text as written.
pub fn text_origin(origin: TokenOrigin, input: InputIndex<'_>) -> TextOrigin {
    match origin {
        TokenOrigin::Input(at) => match input {
            InputIndex::AsWritten => TextOrigin::Input(at),
            InputIndex::Aligned(map) => match map.get(wide(at)).copied().flatten() {
                Some(written) => TextOrigin::Input(written),
                None => TextOrigin::InputRewritten,
            },
        },
        TokenOrigin::AttrArgs(at) => TextOrigin::AttrArgs(at),
        TokenOrigin::Def(at) => TextOrigin::Def(at),
        TokenOrigin::Params(at) => TextOrigin::Params(at),
        TokenOrigin::Made(_) => TextOrigin::Made,
    }
}

/// The macro's input tokens matched to the call's text as written, from the END: an attribute
/// walk only takes off or rewrites outer attributes, which stand before the item, so the
/// item's tokens from its last one back are the written text's until the first that differs
/// (kind and text). Entry `i` is `Some(j)`: the macro's input token `i` is the written token
/// `j`; `None`: rewritten. A loop, no recursion.
pub fn align_suffix<'a>(item: &TokenStream<'_>, written: &TokenStream<'_>, alloc: Alloc<'a>) -> GuardedVec<'a, Option<u32>> {
    let (a, b) = (item.tokens(), written.tokens());
    let mut out = with alloc = alloc {
        GuardedVec::new(guard(Vec::<Option<u32>>::from_elem(None, a.len()), alloc))
    };
    for ((slot, x), (j, y)) in out.iter_mut().zip(a).rev().zip(b.iter().enumerate().rev()) {
        if x.kind != y.kind || item.text_of(x) != written.text_of(y) {
            break;
        }
        // Fits: a stream's length is a u32 (its tables are u32-indexed, `StreamError::TooLarge`).
        *slot = Some(crate::tokens::index(j));
    }
    out
}

/// One row of the column.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OriginRow {
    /// The token's bytes in the expansion's text.
    pub start: u32,
    pub end: u32,
    pub origin: TextOrigin,
    /// The innermost mark of the token's context; `None`: as written at the call.
    pub mark: Option<TextMark>,
}

/// Why a column could not be made or read (rule: blaze-expand origin_column.rs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ColumnError {
    /// Row `row` (`start..end`) starts before row `row - 1` (`previous_start..previous_end`)
    /// ends, or ends before it starts: the writer's bug, named at the write (and at
    /// [`OriginsRef::open`] for bytes no builder made). Tokens that share one place of a text
    /// as written are one row ([`OriginColumn::input_identity`]).
    Unsorted { row: u32, start: u32, end: u32, previous_start: u32, previous_end: u32 },
    /// A place past what a u32 holds.
    TooLarge { at: usize },
    /// The bytes are shorter than the count says.
    Short { len: usize, want: usize },
    /// A row's tag is no origin.
    Tag { row: u32, tag: u32 },
    /// A mark of the table does not read (a module flag, transparency or edition of no value),
    /// or the table is not sorted and each once.
    Mark { mark: u32 },
    /// A row names a mark past the table.
    MarkIndex { row: u32, index: u32 },
    /// A mark collected from a row is missing from the sorted mark table.
    MissingMark { row: usize, insertion: usize },
}

impl core::fmt::Display for ColumnError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ColumnError::Unsorted { row, start, end, previous_start, previous_end } => write!(
                f,
                "an expansion's origin row {row} ({start}..{end}) is out of order after row {} ({previous_start}..{previous_end}): rows are sorted, apart and each place once (rule: blaze-expand origin_column.rs)",
                row.saturating_sub(1)
            ),
            ColumnError::TooLarge { at } => write!(f, "an expansion's text place {at} does not fit a u32 (rule: blaze-expand origin_column.rs)"),
            ColumnError::Short { len, want } => {
                write!(f, "an expansion's origin column of {len} bytes is shorter than the {want} its count says (rule: blaze-expand origin_column.rs)")
            }
            ColumnError::Tag { row, tag } => write!(f, "an expansion's origin row {row} has tag {tag}, no origin (rule: blaze-expand origin_column.rs)"),
            ColumnError::Mark { mark } => write!(f, "an expansion's mark {mark} does not read, or the marks are not sorted each once (rule: blaze-expand origin_column.rs)"),
            ColumnError::MarkIndex { row, index } => write!(f, "an expansion's origin row {row} names mark {index}, past the table (rule: blaze-expand origin_column.rs)"),
            ColumnError::MissingMark { row, insertion } => write!(f, "origin row {row}'s mark is missing at sorted position {insertion}"),
        }
    }
}

fn place32(at: usize) -> Result<u32, ColumnError> {
    u32::try_from(at).map_err(|_| ColumnError::TooLarge { at })
}

/// The column, as its writer builds it.
pub struct OriginColumn<'a> {
    rows: Guarded<'a, Vec<OriginRow>>,
}

impl Clone for OriginColumn<'_> {
    fn clone(&self) -> Self {
        let alloc = self.rows.1;
        with alloc = alloc {
            Self { rows: guard(Vec::from_slice(self.rows()), alloc) }
        }
    }
}

impl core::fmt::Debug for OriginColumn<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("OriginColumn").field("rows", &self.rows()).finish()
    }
}

impl<'a> OriginColumn<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> OriginColumn<'a> {
        OriginColumn { rows: guard(Vec::new(), alloc) }
    }

    /// Adds the next token's row: `start..end` in the text, at or after the last row's end (so
    /// a nonempty place is never kept twice).
    pub fn push(&mut self, start: usize, end: usize, origin: TextOrigin, mark: Option<TextMark>) -> Result<(), ColumnError> {
        place32(self.rows().len() + 1)?;
        let (start, end) = (place32(start)?, place32(end)?);
        let (previous_start, previous_end) = self.rows().last().map_or((0, 0), |r| (r.start, r.end));
        if start < previous_end || end < start {
            return Err(ColumnError::Unsorted { row: place32(self.rows().len())?, start, end, previous_start, previous_end });
        }
        with alloc = self.rows.1 {
            self.rows.0.push(OriginRow { start, end, origin, mark });
        }
        Ok(())
    }

    /// The identity column of a text that IS a call's input as written: `places` are its tokens'
    /// bytes ([`input_places`], token `i` at entry `i`), every row `TextOrigin::Input` of its
    /// token with the mark `mark_at(start)` returns (for a kept item written by a parent macro
    /// expansion, the parent column's mark at that token's offset; `|_| None` for a file-written
    /// item). The lexer gives several tokens ONE place (blaze-expand tokens.rs
    /// `place_new`): a doc comment's `# [ doc = ".." ]` stand at the comment's bytes, a
    /// lifetime's `'` and name at the lifetime's, the groups one closer closes at that closer,
    /// the groups a text leaves open at its end. Such a run is one row, the run's FIRST token's
    /// (a range mapped through it, [`map_range`], names that token, whose place is the run's:
    /// the same bytes). So the column is sorted and each place once by construction, for any
    /// text the lexer reads (tempo census g051231: 70 rows "row 1 (0..39) is out of order after
    /// one ending at 39", a kept item `/// doc` + `#[derive(..)] #[serde(..)] enum CallKind`).
    pub fn input_identity(
        places: &[(u32, u32)],
        mut mark_at: impl FnMut(u32) -> Option<TextMark>,
        alloc: Alloc<'a>,
    ) -> Result<OriginColumn<'a>, ColumnError> {
        let mut column = OriginColumn::new_in(alloc);
        let mut previous: Option<(u32, u32)> = None;
        for (i, &(start, end)) in places.iter().enumerate() {
            if previous == Some((start, end)) {
                continue;
            }
            previous = Some((start, end));
            column.push(wide(start), wide(end), TextOrigin::Input(place32(i)?), mark_at(start))?;
        }
        Ok(column)
    }

    pub fn rows(&self) -> &[OriginRow] {
        &self.rows.0
    }

    /// The column's bytes ([`OriginsRef::open`] reads them), appended to `out`. The mark table is
    /// built in this column's allocator, sorted by bytes, each once.
    pub fn write(&self, out: &mut Vec<u8>) -> Result<(), ColumnError> using alloc: Alloc<'_> {
        let start = out.len();
        let mut pending = LinearGuard::new(out, |bytes: &mut Vec<u8>| bytes.truncate(start));
        let output = alloc;
        with alloc = self.rows.1 {
            self.write_in(|bytes| with alloc = output { pending.extend_from_slice(bytes) })?;
        }
        let _ = LinearGuard::dismiss(pending);
        Ok(())
    }

    pub(crate) fn write_in(&self, mut put: impl FnMut(&[u8])) -> Result<(), ColumnError> using alloc: Alloc<'_> {
        let mut storage = guard(Vec::<[u8; MARK]>::new(), alloc);
        let marks = &mut storage.0;
        // Collapse runs before materializing the 84-byte keys. Unmarked rows need no key.
        let mut previous = None;
        for mark in self.rows().iter().filter_map(|row| row.mark.as_ref()) {
            if previous != Some(mark) {
                marks.push(mark.to_bytes());
                previous = Some(mark);
            }
        }
        marks.sort_unstable();
        marks.dedup();
        put(&place32(self.rows().len())?.to_le_bytes());
        put(&place32(marks.len())?.to_le_bytes());
        for mark in marks.iter() {
            put(mark);
        }
        let mut cached = None;
        for (position, row) in self.rows().iter().enumerate() {
            let (tag, value) = row.origin.tag();
            let index = match row.mark.as_ref() {
                // Every row's mark was put in the table above: a miss is this writer's bug, named.
                Some(mark) => match cached {
                    Some((last, index)) if last == mark => index,
                    Some(_) | None => {
                        let index = place32(marks.binary_search(&mark.to_bytes())
                            .map_err(|insertion| ColumnError::MissingMark { row: position, insertion })?)?;
                        cached = Some((mark, index));
                        index
                    }
                },
                None => NO_MARK,
            };
            for word in [row.start, row.end, tag, value, index] {
                put(&word.to_le_bytes());
            }
        }
        Ok(())
    }
}

fn u32_at(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(bytes.get(at..at.checked_add(4)?)?.try_into().ok()?))
}

/// A column read in place, its length checked once.
#[derive(Clone, Copy, Debug)]
pub struct OriginsRef<'s> {
    marks: &'s [u8],
    rows: &'s [u8],
}

impl<'s> OriginsRef<'s> {
    /// The column at the start of `bytes`, and the bytes after it.
    pub fn open(bytes: &'s [u8]) -> Result<(OriginsRef<'s>, &'s [u8]), ColumnError> {
        let header = ColumnError::Short { len: bytes.len(), want: HEAD };
        let count = wide(u32_at(bytes, 0).ok_or(header)?);
        let mark_count = wide(u32_at(bytes, 4).ok_or(header)?);
        let short = ColumnError::Short { len: bytes.len(), want: usize::MAX };
        let marks_end = mark_count.checked_mul(MARK).and_then(|n| n.checked_add(HEAD)).ok_or(short)?;
        let want = count.checked_mul(ROW).and_then(|n| n.checked_add(marks_end)).ok_or(short)?;
        let short = ColumnError::Short { len: bytes.len(), want };
        let column = OriginsRef {
            marks: bytes.get(HEAD..marks_end).ok_or(short)?,
            rows: bytes.get(marks_end..want).ok_or(short)?,
        };
        // Every mark read once here, and the table sorted, each once (rule 25).
        let mut previous = None;
        for (m, mark) in column.marks.chunks_exact(MARK).enumerate() {
            if matches!(previous, Some(prev) if prev >= mark) || TextMark::from_bytes(mark).is_none() {
                return Err(ColumnError::Mark { mark: place32(m)? });
            }
            previous = Some(mark);
        }
        // Every tag and mark index read once here, so `row` never meets a bad one; and the rows
        // sorted and apart, as [`OriginColumn::push`] made them ([`map_range`] and
        // `crate_roots::remap` search them by place).
        let (mut previous_start, mut previous_end) = (0u32, 0u32);
        for (i, row) in column.rows.chunks_exact(ROW).enumerate() {
            let (start, end) = (u32_at(row, 0).ok_or(short)?, u32_at(row, 4).ok_or(short)?);
            if start < previous_end || end < start {
                return Err(ColumnError::Unsorted { row: place32(i)?, start, end, previous_start, previous_end });
            }
            (previous_start, previous_end) = (start, end);
            let tag = u32_at(row, 8).ok_or(short)?;
            if TextOrigin::of_tag(tag, u32_at(row, 12).ok_or(short)?).is_none() {
                return Err(ColumnError::Tag { row: place32(i)?, tag });
            }
            let index = u32_at(row, 16).ok_or(short)?;
            if index != NO_MARK && wide(index) >= mark_count {
                return Err(ColumnError::MarkIndex { row: place32(i)?, index });
            }
        }
        Ok((column, bytes.get(want..).ok_or(short)?))
    }

    /// A column with no row: what a text with no origins kept maps through (every range to the
    /// call): the control of the origin tests.
    pub const EMPTY: OriginsRef<'static> = OriginsRef { marks: &[], rows: &[] };

    pub fn len(&self) -> usize {
        self.rows.len() / ROW
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// An out-of-range index has no source location and maps to the call site.
    pub fn row(&self, i: usize) -> OriginRow {
        let read = || {
            let row = self.rows.get(i.checked_mul(ROW)?..)?;
            let origin = TextOrigin::of_tag(u32_at(row, 8)?, u32_at(row, 12)?)?;
            Some(OriginRow { start: u32_at(row, 0)?, end: u32_at(row, 4)?, origin, mark: self.mark(i) })
        };
        read().unwrap_or(OriginRow { start: 0, end: 0, origin: TextOrigin::Made, mark: None })
    }

    /// Row `i`'s mark: what a path whose first segment is this token resolves by (drive.md, "A
    /// token keeps its mark"). `None`: as written at the call.
    pub fn mark(&self, i: usize) -> Option<TextMark> {
        if i >= self.len() {
            return None;
        }
        let index = u32_at(self.rows, i * ROW + 16)?;
        if index == NO_MARK {
            return None;
        }
        // Checked by `open`: the index is in the table and its mark reads.
        let at = wide(index).checked_mul(MARK)?;
        TextMark::from_bytes(self.marks.get(at..at.checked_add(MARK)?)?)
    }
}

/// What a range of an expansion's text maps to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mapped {
    /// Every token of the range is an input token: the lowest and highest of their indexes in
    /// the call's text as written.
    Input { first: u32, last: u32 },
    /// Not wholly input tokens: filed at the call. Says the first token that is not one.
    Call(NotInput),
}

/// Why a range maps to the call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NotInput {
    /// The range holds no token of the column (only spaces, or the column was not kept).
    NoToken,
    AttrArgs,
    Def,
    Params,
    Made,
    InputRewritten,
}

/// Maps `start..end` of the expansion's text (an empty range: the token holding `start`)
/// through `column`. A binary search for the first token, then a walk over the range's.
pub fn map_range(column: OriginsRef<'_>, start: u32, end: u32) -> Mapped {
    let n = column.len();
    let (mut low, mut high) = (0usize, n);
    while low < high {
        let mid = low + (high - low) / 2;
        if column.row(mid).end <= start {
            low = mid + 1;
        } else {
            high = mid;
        }
    }
    let mut span: Option<(u32, u32)> = None;
    let mut i = low;
    while i < n {
        let row = column.row(i);
        let inside = if start == end { row.start <= start && start < row.end } else { row.start < end };
        if !inside {
            break;
        }
        let at = match row.origin {
            TextOrigin::Input(at) => at,
            TextOrigin::AttrArgs(_) => return Mapped::Call(NotInput::AttrArgs),
            TextOrigin::Def(_) => return Mapped::Call(NotInput::Def),
            TextOrigin::Params(_) => return Mapped::Call(NotInput::Params),
            TextOrigin::Made => return Mapped::Call(NotInput::Made),
            TextOrigin::InputRewritten => return Mapped::Call(NotInput::InputRewritten),
        };
        span = Some(match span {
            None => (at, at),
            Some((a, b)) => (a.min(at), b.max(at)),
        });
        if start == end {
            break;
        }
        i += 1;
    }
    match span {
        Some((first, last)) => Mapped::Input { first, last },
        None => Mapped::Call(NotInput::NoToken),
    }
}

/// How a call's input is cut from its text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InputShape {
    /// The text between a function-like call's delimiters ([`crate::lex_inside`]).
    Inside,
    /// The whole item an attribute or derive call takes ([`crate::lex`]).
    Whole,
}

impl InputShape {
    pub fn word(self) -> u32 {
        match self {
            InputShape::Inside => 0,
            InputShape::Whole => 1,
        }
    }

    pub fn of_word(word: u32) -> Option<InputShape> {
        match word {
            0 => Some(InputShape::Inside),
            1 => Some(InputShape::Whole),
            _ => None,
        }
    }
}

/// Each token's bytes in `input` (the call's input as it is today), in the index space the
/// column's [`TextOrigin::Input`] counts in: lexed exactly as the expander lexed it, so the n-th
/// place is the n-th token's.
pub fn input_places<'a>(input: &str, shape: InputShape, edition: Edition, alloc: Alloc<'a>) -> Result<GuardedVec<'a, (u32, u32)>, LexError> {
    with alloc = alloc {
        let mut places = guard(Vec::<(u32, u32)>::new(), alloc);
        crate::tokens::lex_placed(input, shape, edition, alloc, Some(|n, place| places.0.resize(n, place)))?;
        Ok(GuardedVec::new(places))
    }
}
