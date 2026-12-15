//! The portable token form: a flat list of tokens, their text in one table, and their syntax
//! contexts in another. It holds no span, no offset, no interned symbol and no arena index, so
//! two equal token sequences are equal values with equal bytes ([`TokenStream::encode`])
//! whatever file and position they were read at.
//!
//! A stream is built by appending: each token's text goes to the end of the text table, and a
//! context is pushed once (an equal one is found and reused), so a stream is canonical by
//! construction.

use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_own::cap::{String as CapString, Vec as CapVec};
use crate::atoms::wide;
use crate::guarded::{Guarded, guard};
use crate::literal::Buf;
use crate::limit::{check_table, reserve_table};
use crate::origin_column::InputShape;

use blaze_id::{ContentId, CrateItemKey, ItemKey, Portable};

use crate::error::{LexError, StreamError, Table};

/// The edition a token is read in: the schema's one `Edition`.
pub use blaze_surface::Edition;

/// `edition` as the parser's, for the lexer and the fragment parser.
pub(crate) fn parser_edition(edition: Edition) -> parser::Edition {
    match edition {
        Edition::E2015 => parser::Edition::Edition2015,
        Edition::E2018 => parser::Edition::Edition2018,
        Edition::E2021 => parser::Edition::Edition2021,
        Edition::E2024 => parser::Edition::Edition2024,
    }
}

/// How an expansion's mark resolves names, and where a macro is defined: the schema's own.
pub use blaze_surface::{DefSite, Transparency};

/// A group's delimiter.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Delim {
    Paren,
    Brace,
    Bracket,
    /// A group no text writes: what a `macro_rules!` fragment is passed on in.
    Invisible,
}

impl Delim {
    /// The delimiter tag shared by expansion records and the proc-macro bridge.
    pub fn byte(self) -> u8 {
        match self {
            Delim::Paren => 0,
            Delim::Brace => 1,
            Delim::Bracket => 2,
            Delim::Invisible => 3,
        }
    }

    pub fn from_byte(byte: u8) -> Option<Self> {
        [Self::Paren, Self::Brace, Self::Bracket, Self::Invisible].get(usize::from(byte)).copied()
    }
}

/// Whether a token is written right against the next one (rustc's `Spacing`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Spacing {
    /// Followed by a space, a comment, or nothing.
    Alone,
    /// A punctuation followed right away by a punctuation: the two may glue.
    Joint,
    /// Followed right away by a token that does not glue to it.
    JointHidden,
}

impl Spacing {
    /// The spacing tag shared by expansion records and the proc-macro bridge.
    pub fn byte(self) -> u8 {
        match self {
            Spacing::Alone => 0,
            Spacing::Joint => 1,
            Spacing::JointHidden => 2,
        }
    }

    pub fn from_byte(byte: u8) -> Option<Self> {
        [Self::Alone, Self::Joint, Self::JointHidden].get(usize::from(byte)).copied()
    }
}

/// A literal's kind; a raw one with its count of `#`s.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LitKind {
    Byte,
    Char,
    Integer,
    Float,
    Str,
    StrRaw(u8),
    ByteStr,
    ByteStrRaw(u8),
    CStr,
    CStrRaw(u8),
    /// A literal the lexer refused, kept so its error is reported where it is used.
    Err,
    /// A doc comment (`///`, `//!`, `/** */`, `/*! */`) desugared to `#[doc = r"..."]` with
    /// minimal `#` count (saturated at `u8::MAX`, matching `rustc_ast/src/tokenstream.rs`):
    /// matches `LitKind::StrRaw(n)` in declarative `macro_rules!`, skips as a comment when
    /// written directly in a `macro_rules!` matcher, and escapes to cooked `LitKind::Str` at the
    /// proc-macro server boundary (matching `rustc_expand`'s `proc_macro_server.rs`).
    DocStrRaw(u8),
}

impl LitKind {
    /// The literal kind as declarative macros and source rendering see it:
    /// `DocStrRaw(n)` is `StrRaw(n)`.
    pub const fn without_doc_provenance(self) -> LitKind {
        match self {
            LitKind::DocStrRaw(hashes) => LitKind::StrRaw(hashes),
            LitKind::Byte | LitKind::Char | LitKind::Integer | LitKind::Float
            | LitKind::Str | LitKind::StrRaw(_) | LitKind::ByteStr | LitKind::ByteStrRaw(_)
            | LitKind::CStr | LitKind::CStrRaw(_) | LitKind::Err => self,
        }
    }

    fn bytes(self) -> [u8; 2] {
        match self {
            LitKind::Byte => [0, 0],
            LitKind::Char => [1, 0],
            LitKind::Integer => [2, 0],
            LitKind::Float => [3, 0],
            LitKind::Str => [4, 0],
            LitKind::StrRaw(hashes) => [5, hashes],
            LitKind::ByteStr => [6, 0],
            LitKind::ByteStrRaw(hashes) => [7, hashes],
            LitKind::CStr => [8, 0],
            LitKind::CStrRaw(hashes) => [9, hashes],
            LitKind::Err => [10, 0],
            LitKind::DocStrRaw(hashes) => [11, hashes],
        }
    }
}

/// Whether an identifier is written `r#name`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Raw {
    No,
    Yes,
}

/// A token's text: a range of its stream's text table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Text {
    pub at: u32,
    pub len: u32,
}

impl Text {
    pub const EMPTY: Text = Text { at: 0, len: 0 };

    /// The text in `table`, a table this range is of: one that holds only UTF-8 pushed as
    /// `&str` and cut at the ends of what was pushed. Invalid ranges yield
    /// empty text. Use [`Self::get`] to distinguish them from valid empty strings.
    pub fn of(self, table: &[u8]) -> &str {
        self.get(table).unwrap_or_default()
    }

    /// The text in `table` when this range is a whole `str` of it; `None` past its end or off
    /// a character's boundary. For a table from outside (a proc macro's), never trusted.
    pub fn get(self, table: &[u8]) -> Option<&str> {
        let at = wide(self.at);
        let bytes = table.get(at..at.checked_add(wide(self.len))?)?;
        core::str::from_utf8(bytes).ok()
    }
}

/// Appends `text` to `table`, giving its range.
pub(crate) fn push_text(
    table: &mut CapVec<u8>,
    text: &str,
    which: Table,
) -> Result<Text, StreamError> using alloc: Alloc<'_> {
    check_table::<u8>(table.len(), text.len(), which)?;
    let range = text_range(table.len(), text.len(), which)?;
    table.try_extend_from_slice(text.as_bytes()).map_err(|_| StreamError::TooLarge { table: which })?;
    Ok(range)
}

pub(crate) fn text_range(start: usize, len: usize, which: Table) -> Result<Text, StreamError> {
    let too_large = StreamError::TooLarge { table: which };
    let at = which.index(start)?;
    let len = which.index(len)?;
    at.checked_add(len).ok_or(too_large)?;
    Ok(Text { at, len })
}

/// What a token is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TokenKind {
    /// An identifier or keyword, `$crate` included; its text is the name without `r#`.
    Ident { raw: Raw, spacing: Spacing },
    /// One punctuation character; its text is empty.
    Punct { char: char, spacing: Spacing },
    /// A literal; its text is the inside of the quotes then the suffix, and
    /// `suffix_len` the suffix's length in bytes.
    Literal { kind: LitKind, suffix_len: u32, spacing: Spacing },
    /// A group's opening delimiter; its text is empty.
    Open(Delim),
    /// A group's closing delimiter; its text is empty.
    Close(Delim),
}

impl TokenKind {
    /// Punctuation and delimiters carry their entire spelling in the kind.
    pub(crate) fn check_text(self, head: &str, tail: &str) -> Result<(), StreamError> {
        match self {
            TokenKind::Ident { .. } => Ident::check(head),
            TokenKind::Literal { .. } => Ok(()),
            TokenKind::Punct { .. } | TokenKind::Open(_) | TokenKind::Close(_) => {
                if head.is_empty() && tail.is_empty() {
                    Ok(())
                } else {
                    Err(StreamError::TooLarge { table: Table::Text })
                }
            }
        }
    }

    /// The spacing of a leaf; a delimiter is `Alone`.
    pub fn spacing(self) -> Spacing {
        match self {
            TokenKind::Ident { spacing, .. }
            | TokenKind::Punct { spacing, .. }
            | TokenKind::Literal { spacing, .. } => spacing,
            TokenKind::Open(_) | TokenKind::Close(_) => Spacing::Alone,
        }
    }

    /// The same token with `spacing`, where it has one.
    pub(crate) fn with_spacing(self, spacing: Spacing) -> TokenKind {
        match self {
            TokenKind::Ident { raw, .. } => TokenKind::Ident { raw, spacing },
            TokenKind::Punct { char, .. } => TokenKind::Punct { char, spacing },
            TokenKind::Literal { kind, suffix_len, .. } => {
                TokenKind::Literal { kind, suffix_len, spacing }
            }
            TokenKind::Open(_) | TokenKind::Close(_) => self,
        }
    }

    fn encode<S: Sink>(self, out: &mut S) {
        match self {
            TokenKind::Ident { raw, spacing } => {
                out.put(&[0, u8::from(raw == Raw::Yes), spacing.byte()]);
            }
            TokenKind::Punct { char, spacing } => {
                out.put(&[1]);
                out.put(&u32::from(char).to_be_bytes());
                out.put(&[spacing.byte()]);
            }
            TokenKind::Literal { kind, suffix_len, spacing } => {
                out.put(&[2]);
                out.put(&kind.bytes());
                out.put(&suffix_len.to_be_bytes());
                out.put(&[spacing.byte()]);
            }
            TokenKind::Open(delim) => out.put(&[3, delim.byte()]),
            TokenKind::Close(delim) => out.put(&[4, delim.byte()]),
        }
    }
}

/// A syntax context of a stream: a root of an edition, or a context of the stream's table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Ctx(u32);

impl Ctx {
    /// The values below this are the roots, one per edition.
    const ROOTS: u32 = 4;

    /// The root context of `edition`: a token no expansion made.
    pub const fn root(edition: Edition) -> Ctx {
        Ctx(u32::from_le_bytes([edition.byte(), 0, 0, 0]))
    }

    /// The edition of a root context.
    pub fn root_edition(self) -> Option<Edition> {
        Edition::ALL.get(wide(self.0)).copied()
    }

    /// The index in its stream's context table, for a context that is not a root.
    pub fn node(self) -> Option<u32> {
        self.0.checked_sub(Ctx::ROOTS)
    }

    fn of_node(index: u32) -> Result<Ctx, StreamError> {
        index
            .checked_add(Ctx::ROOTS)
            .map(Ctx)
            .ok_or(StreamError::TooLarge { table: Table::Contexts })
    }

    /// The context as it is encoded.
    pub fn raw(self) -> u32 {
        self.0
    }
}

/// Which expansion a mark is of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MarkOf {
    /// The expansion the stream is the output of: wherever the record is placed.
    This,
    /// An earlier expansion, by its record's key ([`crate::ExpansionKey`]).
    Outer(ContentId),
}

/// One expansion's mark on a context.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Mark {
    pub of: MarkOf,
    pub transparency: Transparency,
    /// The edition of the definition: the edition the token is read in.
    pub edition: Edition,
    pub site: DefSite,
    /// Whether this mark came from a `#[macro_export(local_inner_macros)]` macro definition: a
    /// single-segment bare function-like macro call whose first token carries this mark resolves
    /// in `site.krate` (as `$crate::name!`).
    pub local_inner: bool,
}

/// A context of a stream's table: a mark over a parent context.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CtxNode {
    pub parent: Ctx,
    pub mark: Mark,
}

impl CtxNode {
    /// Persist this context in a table whose preceding rows have the stream's numbering.
    pub fn record(self, index: usize) -> Option<blaze_tokens::NodeRow> {
        let parent = blaze_tokens::Ctx::checked(self.parent.raw(), index)?;
        Some(blaze_tokens::NodeRow::of(blaze_tokens::CtxNode {
            parent,
            mark: crate::token_record::record_mark(self.mark),
        }))
    }

    fn encode<S: Sink>(self, out: &mut S) {
        out.put(&self.parent.0.to_be_bytes());
        self.mark.encode(out);
    }
}

impl Mark {
    fn encode<S: Sink>(self, out: &mut S) {
        let Mark { of, transparency, edition, site, local_inner } = self;
        match of {
            MarkOf::This => out.put(&[0]),
            MarkOf::Outer(key) => {
                out.put(&[1]);
                out.put(&key.0);
            }
        }
        out.put(&[transparency.byte(), edition.byte(), u8::from(local_inner)]);
        out.put(&site.krate.0.0);
        match site.module {
            None => out.put(&[0]),
            Some(module) => {
                out.put(&[1]);
                out.put(&module.0.0);
            }
        }
    }
}

pub(crate) use crate::atoms::hash_bytes;

/// Borrow a name for semantic use. The stream retains the original spelling for
/// rendering, source positions and record keys. Rawness is a separate token bit.
#[derive(Clone, Copy, Eq)]
pub(crate) struct Ident<'a>(pub(crate) &'a str);

impl PartialEq for Ident<'_> {
    fn eq(&self, other: &Self) -> bool {
        blaze_unicode::eq_canonical(self.0, other.0)
    }
}

impl<'a> Ident<'a> {
    /// Materialize the symbol seen by a macro, without rewriting its source token.
    pub(crate) fn nfc<'s>(self, scratch: &'s mut Buf<'_>) -> Result<&'s str, StreamError> where 'a: 's {
        if self.0.is_ascii() {
            return Ok(self.0);
        }
        let arena = scratch.allocator();
        let mut parts = guard(CapVec::<char>::new(), arena);
        with alloc = arena {
            for c in blaze_unicode::nfd_chars(self.0) {
                reserve_table(&mut parts.0, 1, Table::Text)?;
                parts.0.push(c);
            }
        }
        scratch.clear();
        let composed = blaze_unicode::compose_nfd(parts.0.as_mut_slice());
        // Composition only contracts the char table. Its byte budget also
        // bounds the UTF-8 encoding, even for four-byte scalars.
        scratch.check_output(composed.iter().map(|c| c.len_utf8()).sum())?;
        for &c in composed.iter() {
            scratch.push_char(c);
        }
        Ok(scratch.as_str())
    }

    pub(crate) fn check(text: &str) -> Result<(), StreamError> {
        if text.starts_with("k#") {
            return Err(StreamError::ForcedKeyword);
        }
        Ok(())
    }

    /// Fold the same scalar values for ASCII and non-ASCII spellings (e.g. K and K).
    pub(crate) fn hash(self, seed: u64) -> u64 {
        let step = |h: u64, c: u64| (h ^ c).wrapping_mul(0x100_0000_01b3);
        if self.0.is_ascii() {
            self.0.bytes().map(u64::from).fold(seed, step)
        } else {
            blaze_unicode::nfd_chars(self.0).map(|c| u64::from(u32::from(c))).fold(seed, step)
        }
    }

    /// Only a literal's suffix is an identifier. The stream validates its boundary.
    pub(crate) fn literal(text: &'a str, suffix_len: u32) -> (&'a str, Self) {
        let Some(at) = text.len().checked_sub(wide(suffix_len)) else { return (text, Self("")) };
        match (text.get(..at), text.get(at..)) {
            (Some(body), Some(suffix)) => (body, Self(suffix)),
            (None, _) | (_, None) => (text, Self("")),
        }
    }
}

struct ContextHash(u64);

impl Sink for ContextHash {
    fn put(&mut self, bytes: &[u8]) {
        self.0 = hash_bytes(self.0, bytes);
    }
}

fn hash_node(node: CtxNode) -> u64 {
    let mut hash = ContextHash(0);
    node.encode(&mut hash);
    hash.0
}

pub(crate) fn hash_mark(mark: Mark) -> u64 {
    let mut hash = ContextHash(0);
    mark.encode(&mut hash);
    hash.0
}

/// A nonempty power-of-two table stores row + 1, with zero for a vacancy.
/// Probe in insertion order, including after rebuilding an index with equal keys.
pub(crate) fn row_slot(slots: &[u32], hash: u64, equal: impl Fn(usize) -> bool) -> usize {
    let Some(mask) = slots.len().checked_sub(1) else { return 0 };
    let Ok(bits) = u64::try_from(mask) else { return slots.len() };
    let Ok(mut slot) = usize::try_from(hash & bits) else { return slots.len() };
    for _ in 0..slots.len() {
        let Some(row) = slots.get(slot).and_then(|v| v.checked_sub(1)) else { return slot };
        if equal(wide(row)) {
            return slot;
        }
        slot = (slot + 1) & mask;
    }
    slots.len()
}

/// Find the matching row or the vacancy for one more. An empty index is built lazily
/// from the canonical rows, e.g. after copying a stream or sealing its marks.
/// Returns the out-of-bounds slot `slots.len()` if the table cannot grow.
pub(crate) fn probe_row(
    slots: &mut CapVec<u32>,
    len: usize,
    hash: u64,
    row_hash: impl Fn(usize) -> u64,
    equal: impl Fn(usize) -> bool,
    alloc: Alloc<'_>,
) -> usize {
    if len >= slots.len() / 2 {
        let mut size = 8usize;
        while len >= size / 2 {
            let Some(next) = size.checked_mul(2) else { return slots.len() };
            size = next;
        }
        with alloc = alloc {
            if slots.try_reserve(size.saturating_sub(slots.len())).is_err() {
                return slots.len();
            }
            slots.clear();
            slots.resize(size, 0);
        }
        for row in 0..len {
            let slot = row_slot(slots, row_hash(row), |_| false);
            let Some(place) = slots.get_mut(slot) else { return slots.len() };
            *place = index(row + 1);
        }
    }
    row_slot(slots, hash, equal)
}

/// What resolves one token's names: its context's innermost non-transparent mark, and its edition.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TokenHygiene {
    /// The innermost non-transparent mark: `None` for a token no non-transparent expansion made
    /// (written source, `include!`, or call-site proc-macro tokens), which resolves where the
    /// reader places the stream.
    pub mark: Option<Mark>,
    pub edition: Edition,
}

/// One token: what it is, its text and its context.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Token {
    pub kind: TokenKind,
    pub text: Text,
    pub ctx: Ctx,
}

/// Where canonical bytes go: a hasher for a key, a buffer for a record.
pub trait Sink {
    fn put(&mut self, bytes: &[u8]);
}

impl Sink for blaze_ids::Hasher {
    fn put(&mut self, bytes: &[u8]) {
        self.update(bytes);
    }
}

impl Sink for (CapVec<u8>, Alloc<'_>) {
    fn put(&mut self, bytes: &[u8]) {
        with alloc = self.1 { self.0.extend_from_slice(bytes) }
    }
}

/// The bytes a [`Buffered`] holds before it feeds its hasher: four BLAKE3 chunks.
const BUFFERED: usize = 4 * blaze_ids::b3::CHUNK_LEN;

/// A [`Sink`] that feeds a [`blaze_ids::Hasher`] in runs of up to [`BUFFERED`] bytes. A
/// stream's canonical bytes ([`TokenStream::encode`]) are four or five tiny puts a token, and
/// each `Hasher::update` pays the meter's two thread-local adds (blaze-ids `hashed`, D169) and
/// the hasher's own buffering; here a put is a copy onto the stack. The held bytes are fed when
/// the buffer is dropped, which the borrow of the hasher makes happen before the hasher can be
/// used again, so none is ever left out of its digest. The digest is the one the hasher fed the
/// puts itself gives: BLAKE3 hashes a stream by its bytes, not by how its updates cut it
/// (`buffered_encode_is_encode`). What key.rs and def.rs hash a stream's bytes through.
pub(crate) struct Buffered<'h> {
    hasher: &'h mut blaze_ids::Hasher,
    /// `held[..len]` wait to be fed.
    held: [u8; BUFFERED],
    len: usize,
}

impl<'h> Buffered<'h> {
    /// A buffer in front of `hasher`, fed when dropped.
    pub(crate) fn new(hasher: &'h mut blaze_ids::Hasher) -> Buffered<'h> {
        Buffered { hasher, held: [0; BUFFERED], len: 0 }
    }

    fn feed(&mut self) {
        if self.len > 0 {
            if let Some(held) = self.held.get(..self.len) {
                self.hasher.update(held);
            }
            self.len = 0;
        }
    }
}

impl Sink for Buffered<'_> {
    #[inline]
    fn put(&mut self, bytes: &[u8]) {
        if let Some(dst) = self.held.get_mut(self.len..) {
            if let Some(place) = dst.get_mut(..bytes.len()) {
                place.copy_from_slice(bytes);
                self.len += bytes.len();
                return;
            }
        }
        self.feed();
        if let Some(place) = self.held.get_mut(..bytes.len()) {
            place.copy_from_slice(bytes);
            self.len = bytes.len();
        } else {
            self.hasher.update(bytes);
        }
    }
}

impl Drop for Buffered<'_> {
    fn drop(&mut self) {
        self.feed();
    }
}

/// A text that is one whole `str`: what a stream's text table is made of. Made only from a
/// `&str` ([`WholeText::of`], and so [`TokenStream::whole_at`]), so holding one is the proof;
/// [`TokenStream::push_whole`] takes it when copying a token. So the
/// whole table is one `str` and a token's text reads back with no second UTF-8 check
/// ([`TokenStream::text_of`], rule 74).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct WholeText<'t>(&'t str);

impl<'t> WholeText<'t> {
    pub(crate) fn of(text: &'t str) -> WholeText<'t> {
        WholeText(text)
    }
}

/// A flat token stream: tokens, their text and their contexts, in the allocator it was made in.
pub struct TokenStream<'a> {
    tables: Guarded<'a, TokenTables>,
}

#[blaze::linear]
struct TokenTables {
    tokens: CapVec<Token>,
    text: CapString,
    // Upper bound including prefixes, quotes, raw hashes and inter-token spaces.
    spelled: usize,
    contexts: CapVec<CtxNode>,
    context_slots: CapVec<u32>,
}

impl<'a> DropWith<Alloc<'a>> for TokenTables {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { tokens, text, spelled: _, contexts, context_slots } = self;
        let _context_slots = guard(context_slots, alloc);
        let _contexts = guard(contexts, alloc);
        let _text = guard(text, alloc);
        let _tokens = guard(tokens, alloc);
    }
}

impl Clone for TokenStream<'_> {
    fn clone(&self) -> Self {
        self.clone_in(self.allocator())
    }
}

impl core::fmt::Debug for TokenStream<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("TokenStream")
            .field("tokens", &self.tokens())
            .field("text", &self.text_table())
            .field("contexts", &self.contexts())
            .finish()
    }
}

impl<'b> PartialEq<TokenStream<'b>> for TokenStream<'_> {
    /// Equal tokens, text and contexts, wherever each stream is allocated.
    fn eq(&self, other: &TokenStream<'b>) -> bool {
        self.tokens() == other.tokens()
            && self.text_table() == other.text_table()
            && self.contexts() == other.contexts()
    }
}

impl Eq for TokenStream<'_> {}

impl<'a> TokenStream<'a> {
    pub fn tokens(&self) -> &[Token] {
        &self.tables.0.tokens
    }

    pub fn len(&self) -> usize {
        self.tables.0.tokens.len()
    }

    pub fn is_empty(&self) -> bool {
        self.tables.0.tokens.is_empty()
    }

    /// The text table every token's [`Text`] is a range of.
    pub fn text_table(&self) -> &[u8] {
        self.tables.0.text.as_bytes()
    }

    /// A token's text: the table read as the one `str` it is, with no UTF-8 check, and cut at
    /// the token's range. Out-of-bounds or misaligned ranges yield empty text.
    pub fn text_of(&self, token: &Token) -> &str {
        let table = self.tables.0.text.as_str();
        let (at, len) = (wide(token.text.at), wide(token.text.len));
        at.checked_add(len).and_then(|end| table.get(at..end))
            .unwrap_or_default()
    }

    /// The text of the token at `at`, empty if the index is out of bounds.
    pub fn text_at(&self, at: usize) -> &str {
        self.tokens().get(at).map_or("", |token| self.text_of(token))
    }

    /// The number of stream tokens forming a `$crate` root at `at`.
    /// A transcribed root is one identifier. A written root is a dollar and a plain `crate`.
    pub fn dollar_crate_len(&self, at: usize) -> Option<usize> {
        let token = self.tokens().get(at)?;
        match token.kind {
            TokenKind::Ident { raw: Raw::No, .. } if self.text_of(token) == "$crate" => Some(1),
            TokenKind::Punct { char: '$', .. } => {
                let next = self.tokens().get(at + 1)?;
                (matches!(next.kind, TokenKind::Ident { raw: Raw::No, .. })
                    && self.text_of(next) == "crate").then_some(2)
            }
            TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Literal { .. }
            | TokenKind::Open(_) | TokenKind::Close(_) => None,
        }
    }

    pub fn contexts(&self) -> &[CtxNode] {
        &self.tables.0.contexts
    }

    /// The node of a context that is not a root.
    pub fn node(&self, ctx: Ctx) -> Option<CtxNode> {
        ctx.node().and_then(|at| self.contexts().get(wide(at))).copied()
    }

    /// The edition a token of `ctx` is read in: its innermost mark's edition (including
    /// [`Transparency::Transparent`] proc-macro marks), or its root's edition when `ctx` carries
    /// no mark (`include!` strips leading transparent marks in `builtin::included_tokens`, so
    /// included files still inherit the caller's edition). Unknown contexts
    /// use the original Rust edition, with no newer edition features.
    pub fn edition_of(&self, ctx: Ctx) -> Edition {
        match (ctx.root_edition(), self.node(ctx)) {
            (Some(edition), _) => edition,
            (None, Some(node)) => node.mark.edition,
            (None, None) => Edition::E2015,
        }
    }

    /// What resolves the names of a token of `ctx`: its innermost non-transparent mark (`None`
    /// when every mark on `ctx` is [`Transparency::Transparent`] — call-site — or `ctx` is a
    /// root) and its edition ([`TokenStream::edition_of`]).
    pub fn hygiene(&self, ctx: Ctx) -> TokenHygiene {
        TokenHygiene { mark: self.non_transparent_mark(ctx), edition: self.edition_of(ctx) }
    }

    /// The innermost mark of `ctx` that is not [`Transparency::Transparent`], walking parent
    /// contexts until a [`Transparency::SemiOpaque`] or [`Transparency::Opaque`] mark is reached
    /// (`None` at the root). Transparent (`Span::call_site()`) marks do not attribute `$crate` or
    /// def-site hygiene to the macro that emitted them.
    pub fn non_transparent_mark(&self, mut ctx: Ctx) -> Option<Mark> {
        while let Some(node) = self.node(ctx) {
            if node.mark.transparency != Transparency::Transparent {
                return Some(node.mark);
            }
            ctx = node.parent;
        }
        None
    }

    /// The [`crate::origin_column::TextMark`] projected onto rendered text or body words for a
    /// token of `ctx` in an expansion keyed by `this`: hygiene (`site` and `transparency`) comes
    /// from the innermost non-transparent mark when one exists (preserving `$crate`, def-site,
    /// and local hygiene), or else from the innermost [`Transparency::Transparent`] mark (which
    /// hygiene consumers treat identically to unmarked); `edition` always comes from the
    /// innermost mark node so a `Transparent` (`Span::call_site()`) proc-macro invoked inside a
    /// `SemiOpaque`/`Opaque` macro preserves its own defining edition (and vice versa); and
    /// `hygiene` carries [`crate::local_hygiene`] across the full non-transparent context chain
    /// (so tokens from distinct recursive invocations of the same macro stay hygienically
    /// distinct). Returns `None` at a root context (tokens written in a file or included via
    /// `include!`).
    pub fn text_mark_of(&self, ctx: Ctx, this: ContentId) -> Option<crate::origin_column::TextMark> {
        let innermost = self.node(ctx)?.mark;
        let hygiene_mark = self.non_transparent_mark(ctx).unwrap_or(innermost);
        Some(crate::origin_column::TextMark {
            site: hygiene_mark.site,
            transparency: hygiene_mark.transparency,
            edition: innermost.edition,
            local_inner: hygiene_mark.local_inner,
            hygiene: crate::body::local_hygiene(self, ctx, this),
        })
    }

    /// Strip only invisible groups enclosing the entire range. A leading
    /// opener is a wrapper iff it stays open until the final run of closes.
    /// A malformed group never acts as a wrapper.
    pub(crate) fn peel_invisible(&self, range: core::ops::Range<usize>) -> core::ops::Range<usize> {
        if range.len() < 2 {
            return range;
        }
        let Some(tokens) = self.tokens().get(range.clone()) else { return range };
        let mut wrappers = tokens.iter().take_while(|t| t.kind == TokenKind::Open(Delim::Invisible)).count();
        if wrappers == 0 || self.unbalanced_range(range.clone()).is_some() {
            return range;
        }
        let mut depth = wrappers;
        for token in tokens.iter().skip(wrappers) {
            if depth == 0 {
                return range;
            }
            if matches!(token.kind, TokenKind::Close(_)) {
                depth -= 1;
            } else {
                wrappers = wrappers.min(depth);
                if matches!(token.kind, TokenKind::Open(_)) {
                    depth += 1;
                }
            }
        }
        if depth == 0 { range.start + wrappers..range.end - wrappers } else { range }
    }

    /// The index of the delimiter that closes the group opened at `open`.
    pub fn close_of(&self, open: usize) -> Option<usize> {
        let TokenKind::Open(first) = self.tokens().get(open)?.kind else { return None };
        // Keep ordinary lookups allocation-free. For deeper groups use the full
        // pair checker once the candidate end is known.
        let mut stack = [first; 32];
        let mut depth = 1usize;
        let mut deep = false;
        for (at, token) in self.tokens().iter().enumerate().skip(open + 1) {
            match token.kind {
                TokenKind::Open(delim) => {
                    if let Some(slot) = stack.get_mut(depth) {
                        *slot = delim;
                    } else {
                        deep = true;
                    }
                    depth += 1;
                }
                TokenKind::Close(delim) => {
                    depth -= 1;
                    if matches!(stack.get(depth), Some(&expected) if expected != delim) {
                        return None;
                    }
                    if depth == 0 {
                        if deep && self.unbalanced_range(open..at + 1).is_some() {
                            return None;
                        }
                        return Some(at);
                    }
                }
                TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Literal { .. } => {}
            }
        }
        None
    }

    /// The first token at which the delimiters do not pair up, if any.
    pub(crate) fn unbalanced(&self) -> Option<u32> {
        self.check_groups(|_, _| {})
    }

    /// Also report each matched pair, so a reader can index groups during validation.
    pub(crate) fn check_groups(&self, pair: impl FnMut(u32, u32)) -> Option<u32> {
        with alloc = self.allocator() {
            self.unbalanced_in(0..self.len(), pair)
        }
    }

    pub(crate) fn unbalanced_range(&self, range: core::ops::Range<usize>) -> Option<u32> {
        with alloc = self.allocator() {
            self.unbalanced_in(range, |_, _| {})
        }
    }

    fn unbalanced_in(&self, range: core::ops::Range<usize>, mut pair: impl FnMut(u32, u32)) -> Option<u32> using alloc: Alloc<'_> {
        let mut open = guard(CapVec::<u32>::new(), alloc);
        let end = range.end;
        for at in range {
            let Some(token) = self.tokens().get(at) else { return Some(index(at)) };
            match token.kind {
                TokenKind::Open(_) => open.0.push(index(at)),
                TokenKind::Close(delim) => {
                    let Some(start) = open.0.pop() else { return Some(index(at)) };
                    if self.tokens().get(wide(start)).map(|t| t.kind) != Some(TokenKind::Open(delim)) {
                        return Some(index(at));
                    }
                    pair(start, index(at));
                }
                TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Literal { .. } => {}
            }
        }
        (!open.0.is_empty()).then(|| index(end))
    }

    /// Whether a context of the table is this stream's own expansion's ([`MarkOf::This`]).
    pub fn has_own_marks(&self) -> bool {
        self.contexts().iter().any(|node| node.mark.of == MarkOf::This)
    }

    /// The stream's canonical bytes: equal streams, and only they, give equal bytes.
    pub fn encode<S: Sink>(&self, out: &mut S) {
        out.put(&index(self.len()).to_be_bytes());
        for token in self.tokens() {
            token.kind.encode(out);
            out.put(&token.text.len.to_be_bytes());
            out.put(self.text_of(token).as_bytes());
            out.put(&token.ctx.0.to_be_bytes());
        }
        out.put(&index(self.contexts().len()).to_be_bytes());
        for node in self.contexts() {
            node.encode(out);
        }
    }
}

impl<'a> TokenStream<'a> {
    pub fn new_in(alloc: Alloc<'a>) -> TokenStream<'a> {
        TokenStream {
            tables: guard(TokenTables {
                spelled: 0,
                tokens: CapVec::new(),
                text: CapString::new(),
                contexts: CapVec::new(),
                context_slots: CapVec::new(),
            }, alloc),
        }
    }

    /// The allocator the stream's tables are in.
    pub fn allocator(&self) -> Alloc<'a> {
        self.tables.1
    }

    // Guard the empty stream before any reserve so a later allocation failure
    // releases the earlier tables. Both clone and refill keep all contexts.
    fn prepared<'b>(&self) -> TokenStream<'b> using alloc: Alloc<'b> {
        let mut out = TokenStream::new_in(alloc);
        out.tables.0.tokens.reserve_exact(self.len());
        out.tables.0.text.reserve(self.text_table().len());
        out.tables.0.contexts.reserve_exact(self.contexts().len());
        out.tables.0.contexts.extend_from_slice(self.contexts());
        out
    }

    /// The same stream in `alloc`, each table sized once to its length (no growth, so nothing
    /// is left behind in a bump allocator): how a stream made in a call's scratch is kept
    /// (blaze-scope resolve.rs `expand_decls`). Equal to `self` ([`PartialEq`]).
    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> TokenStream<'b> {
        with alloc = alloc {
            let mut out = self.prepared();
            out.tables.0.tokens.extend_from_slice(self.tokens());
            out.tables.0.text.push_str(self.tables.0.text.as_str());
            out.tables.0.spelled = self.tables.0.spelled;
            out
        }
    }

    /// Appends a token of `kind`, `text` and `ctx`, a context of this stream.
    pub fn push(&mut self, kind: TokenKind, text: &str, ctx: Ctx) -> Result<(), StreamError> {
        self.push_whole(kind, WholeText::of(text), ctx)
    }

    /// [`TokenStream::push`] of a text proved a whole `str` ([`WholeText`]): a copy of a token
    /// reads and writes its text so, with no UTF-8 scan.
    pub(crate) fn push_whole(&mut self, kind: TokenKind, text: WholeText<'_>, ctx: Ctx) -> Result<(), StreamError> {
        self.push_joined(kind, text.0, "", ctx)
    }

    /// The text of the token at `at` as bytes, for a copy or a comparison.
    pub(crate) fn bytes_at(&self, at: usize) -> &[u8] {
        self.text_at(at).as_bytes()
    }

    /// The text of the token at `at` as a [`WholeText`], for a copy ([`TokenStream::push_whole`]).
    pub(crate) fn whole_at(&self, at: usize) -> WholeText<'_> {
        WholeText::of(self.text_at(at))
    }

    pub(crate) fn check_growth(&self, tokens: usize, text: usize) -> Result<(), StreamError> {
        check_table::<Token>(self.len(), tokens, Table::Tokens)?;
        check_table::<u8>(self.text_table().len(), text, Table::Text)
    }

    /// Bound both tables before allocating either, even for compressed atom rows.
    pub(crate) fn try_reserve(&mut self, tokens: usize, text: usize) -> Result<(), StreamError> {
        self.check_growth(tokens, text)?;
        with alloc = self.allocator() {
            self.tables.0.tokens.try_reserve(tokens).map_err(|_| StreamError::TooLarge { table: Table::Tokens })?;
            self.tables.0.text.try_reserve(text).map_err(|_| StreamError::TooLarge { table: Table::Text })?;
        }
        Ok(())
    }

    /// [`TokenStream::push`] of a token whose text is `head` then `tail`: a literal's inside
    /// and its suffix, apart in the source by the closing quote.
    fn push_joined(
        &mut self,
        kind: TokenKind,
        head: &str,
        tail: &str,
        ctx: Ctx,
    ) -> Result<(), StreamError> {
        kind.check_text(head, tail)?;
        if matches!(ctx.node(), Some(at) if wide(at) >= self.contexts().len()) {
            return Err(StreamError::NoSuchContext { ctx: ctx.0 });
        }
        let len = head.len().checked_add(tail.len()).ok_or(StreamError::TooLarge { table: Table::Text })?;
        let text = text_range(self.text_table().len(), len, Table::Text)?;
        // Renderers and matchers split at this byte offset. Validate the whole
        // token before extending either table, including for atom and proc-macro input.
        if let TokenKind::Literal { suffix_len, .. } = kind {
            let invalid = StreamError::TooLarge { table: Table::Text };
            let start = len.checked_sub(wide(suffix_len)).ok_or(invalid)?;
            let boundary = if start <= head.len() {
                head.is_char_boundary(start)
            } else {
                tail.is_char_boundary(start - head.len())
            };
            if !boundary {
                return Err(invalid);
            }
        }
        self.try_reserve(1, len)?;
        with alloc = self.allocator() {
            let tables = &mut self.tables.0;
            if !head.is_empty() {
                tables.text.push_str(head);
            }
            if !tail.is_empty() {
                tables.text.push_str(tail);
            }
        }
        // A raw literal with an empty payload can still print hundreds of
        // bytes. Charge its actual spelling before publishing this row. A
        // later spacing edit may unglue any pair, so reserve every separator.
        let token = Token { kind, text, ctx };
        let mut charge = usize::from(!self.is_empty());
        crate::body::spell_token(self, &token, &mut |piece| charge = charge.saturating_add(piece.len()));
        if let Err(error) = check_table::<u8>(self.tables.0.spelled, charge, Table::Text) {
            self.tables.0.text.truncate(wide(text.at));
            return Err(error);
        }
        self.tables.0.spelled += charge;
        with alloc = self.allocator() {
            self.tables.0.tokens.push(token);
        }
        Ok(())
    }

    /// An identifier; `r#name` is pushed as `name`, raw.
    pub fn ident(&mut self, name: &str, ctx: Ctx) -> Result<(), StreamError> {
        let (raw, name) = match name.strip_prefix("r#") {
            Some(name) => (Raw::Yes, name),
            None => (Raw::No, name),
        };
        self.push(TokenKind::Ident { raw, spacing: Spacing::Alone }, name, ctx)
    }

    pub fn punct(&mut self, char: char, spacing: Spacing, ctx: Ctx) -> Result<(), StreamError> {
        self.push(TokenKind::Punct { char, spacing }, "", ctx)
    }

    /// A literal of `kind`: `text` is the inside of its quotes and then its suffix, of
    /// `suffix_len` bytes. The suffix must start at a UTF-8 character boundary in `text`.
    pub fn literal(
        &mut self,
        kind: LitKind,
        text: &str,
        suffix_len: u32,
        ctx: Ctx,
    ) -> Result<(), StreamError> {
        self.push(TokenKind::Literal { kind, suffix_len, spacing: Spacing::Alone }, text, ctx)
    }

    pub fn open(&mut self, delim: Delim, ctx: Ctx) -> Result<(), StreamError> {
        self.push(TokenKind::Open(delim), "", ctx)
    }

    pub fn close(&mut self, delim: Delim, ctx: Ctx) -> Result<(), StreamError> {
        self.push(TokenKind::Close(delim), "", ctx)
    }

    /// The context `node`: an equal one of the table, or a new one.
    pub fn context(&mut self, node: CtxNode) -> Result<Ctx, StreamError> {
        if matches!(node.parent.node(), Some(at) if wide(at) >= self.contexts().len()) {
            return Err(StreamError::NoSuchContext { ctx: node.parent.0 });
        }
        let alloc = self.allocator();
        let tables = &mut self.tables.0;
        let rows = &tables.contexts;
        // Streams with a single context need no index allocation.
        if rows.is_empty() {
            with alloc = alloc {
                reserve_table(&mut tables.contexts, 1, Table::Contexts)?;
                tables.context_slots.clear();
                tables.contexts.push(node);
            }
            return Ctx::of_node(0);
        }
        if rows.first() == Some(&node) {
            return Ctx::of_node(0);
        }
        let slot = probe_row(
            &mut tables.context_slots, rows.len(), hash_node(node),
            |at| rows.get(at).copied().map_or(0, hash_node), |at| rows.get(at) == Some(&node), alloc,
        );
        let place = tables.context_slots.get_mut(slot).ok_or(StreamError::TooLarge { table: Table::Contexts })?;
        if let Some(at) = place.checked_sub(1) {
            return Ctx::of_node(at);
        }
        let ctx = Ctx::of_node(Table::Contexts.index(rows.len())?)?;
        with alloc = alloc {
            reserve_table(&mut tables.contexts, 1, Table::Contexts)?;
            tables.contexts.push(node);
        }
        *place = index(tables.contexts.len());
        Ok(ctx)
    }

    /// `ctx`, a context of `from`, as a context of this stream: its chain of marks pushed here.
    pub fn import_ctx(
        &mut self,
        from: &TokenStream<'_>,
        ctx: Ctx,
    ) -> Result<Ctx, StreamError> {
        let Some(mut node_at) = ctx.node() else { return Ok(ctx) };
        let alloc = self.allocator();
        let mut marks = guard(CapVec::<Mark>::new(), alloc);
        let mut cur = ctx;
        let root = loop {
            if marks.0.len() > from.contexts().len() {
                return Err(StreamError::NoSuchContext { ctx: cur.0 });
            }
            let node =
                *from.contexts().get(wide(node_at)).ok_or(StreamError::NoSuchContext { ctx: cur.0 })?;
            // A single mark already has a portable parent. No reversal or partial chain to undo.
            if marks.0.is_empty() && node.parent.node().is_none() {
                return self.context(node);
            }
            with alloc = alloc {
                reserve_table(&mut marks.0, 1, Table::Contexts)?;
                marks.0.push(node.mark);
            }
            cur = node.parent;
            let Some(next) = cur.node() else { break cur };
            node_at = next;
        };
        let checkpoint = self.mark();
        let mut pending = LinearGuard::new(self, move |stream: &mut Self| stream.truncate(checkpoint));
        let mut parent = root;
        while let Some(mark) = marks.0.pop() {
            parent = (**pending).context(CtxNode { parent, mark })?;
        }
        let _ = LinearGuard::dismiss(pending);
        Ok(parent)
    }

    /// Appends the token at `at` of `from`, its context imported.
    pub fn push_from(
        &mut self,
        from: &TokenStream<'_>,
        at: usize,
    ) -> Result<(), StreamError> {
        let token = *from.tokens().get(at).ok_or(StreamError::TooLarge { table: Table::Tokens })?;
        let checkpoint = self.mark();
        let mut pending = LinearGuard::new(self, move |stream: &mut Self| stream.truncate(checkpoint));
        let ctx = (**pending).import_ctx(from, token.ctx)?;
        (**pending).push_whole(token.kind, from.whole_at(at), ctx)?;
        let _ = LinearGuard::dismiss(pending);
        Ok(())
    }

    /// The tokens `range` of this stream, as a stream of their own in `alloc`.
    pub fn copy_in<'b>(
        &self,
        range: core::ops::Range<usize>,
        alloc: Alloc<'b>,
    ) -> Result<TokenStream<'b>, StreamError> {
        let tokens = self.tokens().get(range.clone()).ok_or(StreamError::TooLarge { table: Table::Tokens })?;
        let mut out = TokenStream::new_in(alloc);
        // The destination only grows, so a run can share its first imported context.
        let mut previous = None;
        for (at, token) in range.zip(tokens) {
            let ctx = match previous {
                Some((source, imported)) if source == token.ctx => imported,
                Some(_) | None => {
                    let imported = out.import_ctx(self, token.ctx)?;
                    previous = Some((token.ctx, imported));
                    imported
                }
            };
            out.push_whole(token.kind, self.whole_at(at), ctx)?;
        }
        Ok(out)
    }

    /// This stream again, in its own allocator, each token offered to `fill` in order: one it
    /// pushes a replacement for (and answers `true`) is that replacement, every other is copied
    /// as it is. The contexts table is copied whole first, so a token's [`Ctx`] means the same in
    /// both streams and a replacement takes the token's own. How a reader fills an expansion's
    /// holes ([`crate::Expansion::fill_holes`]).
    pub(crate) fn refilled<E: From<StreamError>>(
        &self,
        fill: &mut dyn FnMut(usize, Token, &mut TokenStream<'a>) -> Result<bool, E>,
    ) -> Result<TokenStream<'a>, E> {
        let alloc = self.allocator();
        let mut out = with alloc = alloc { self.prepared() };
        for (at, token) in self.tokens().iter().enumerate() {
            if !fill(at, *token, &mut out)? {
                out.push_whole(token.kind, self.whole_at(at), token.ctx)?;
            }
        }
        Ok(out)
    }

    /// Names this stream's own expansion by its key: every [`MarkOf::This`] becomes
    /// [`MarkOf::Outer`] of `key`. An expansion's tokens are sealed so before they are the
    /// input of another call. If rebuilding the context index fails, the
    /// stream retains its original marks and is refused as unsealed.
    pub fn seal(&mut self, key: ContentId) {
        if !self.has_own_marks() {
            return;
        }
        if self.contexts().iter().any(|node| node.mark.of == MarkOf::Outer(key)) {
            // A collision can also merge children of the newly equal parents.
            // Intern in parent order, keeping the old numbering until the map is complete.
            let alloc = self.allocator();
            let mut sealed = TokenStream::new_in(alloc);
            let mut ids = guard(CapVec::<Ctx>::new(), alloc);
            with alloc = alloc {
                ids.0.reserve_exact(self.contexts().len());
                for mut node in self.contexts().iter().copied() {
                    if let Some(at) = node.parent.node() {
                        let Some(&parent) = ids.0.get(wide(at)) else { return };
                        node.parent = parent;
                    }
                    if node.mark.of == MarkOf::This {
                        node.mark.of = MarkOf::Outer(key);
                    }
                    let Ok(ctx) = sealed.context(node) else { return };
                    ids.0.push(ctx);
                }
            }
            // Every token context was checked on insertion, and ids has one
            // row per original context. Root contexts keep their numbering.
            for token in self.tables.0.tokens.iter_mut() {
                if let Some(&ctx) = token.ctx.node().and_then(|at| ids.0.get(wide(at))) {
                    token.ctx = ctx;
                }
            }
            core::mem::swap(&mut self.tables.0.contexts, &mut sealed.tables.0.contexts);
            core::mem::swap(&mut self.tables.0.context_slots, &mut sealed.tables.0.context_slots);
            return;
        }
        self.tables.0.context_slots.clear();
        for node in self.tables.0.contexts.iter_mut() {
            if node.mark.of == MarkOf::This {
                node.mark.of = MarkOf::Outer(key);
            }
        }
    }

    /// Sets the spacing of the token at `at`.
    pub(crate) fn set_spacing(&mut self, at: usize, spacing: Spacing) {
        if let Some(token) = self.tables.0.tokens.get_mut(at) {
            token.kind = token.kind.with_spacing(spacing);
        }
    }

    pub(crate) fn clear(&mut self) {
        let tables = &mut self.tables.0;
        tables.tokens.clear();
        tables.text.clear();
        tables.spelled = 0;
        tables.contexts.clear();
        tables.context_slots.clear();
    }

    /// Where the stream's three tables end now, for [`TokenStream::truncate`].
    pub(crate) fn mark(&self) -> StreamMark {
        StreamMark {
            tokens: self.len(),
            spelled: self.tables.0.spelled,
            text: self.text_table().len(),
            contexts: self.contexts().len(),
        }
    }

    /// Back to `mark`: the tokens pushed since, their text and the contexts made since go. A
    /// mark past the end or inside a UTF-8 character changes nothing.
    /// Importing a context can fail before its first token is written, so equal token
    /// counts alone do not imply an empty rollback.
    pub(crate) fn truncate(&mut self, mark: StreamMark) {
        if mark.tokens > self.len() || mark.contexts > self.contexts().len()
            || (mark.tokens == self.len() && mark.contexts == self.contexts().len())
        {
            return;
        }
        // A mark of this stream, taken between pushes, is always on a character boundary.
        if !self.tables.0.text.as_str().is_char_boundary(mark.text) {
            return;
        }
        let tables = &mut self.tables.0;
        tables.tokens.truncate(mark.tokens);
        tables.text.truncate(mark.text);
        tables.spelled = mark.spelled;
        // Removing in reverse insertion order cannot break a retained probe chain.
        if !tables.context_slots.is_empty() {
            for (at, &node) in tables.contexts.iter().enumerate().skip(mark.contexts).rev() {
                let slot = row_slot(&tables.context_slots, hash_node(node), |row| row == at);
                if let Some(place) = tables.context_slots.get_mut(slot) {
                    *place = 0;
                } else {
                    tables.context_slots.clear();
                    break;
                }
            }
        }
        tables.contexts.truncate(mark.contexts);
    }
}

/// The lengths of a stream's tables at one moment ([`TokenStream::mark`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct StreamMark {
    pub(crate) tokens: usize,
    spelled: usize,
    text: usize,
    contexts: usize,
}

/// An index of a table this crate keeps under `u32::MAX` entries ([`TokenStream::push`] refuses
/// more), as a `u32`.
pub(crate) fn index(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}

/// The tokens of `text` read in `edition`, each of the root context of that edition: comments
/// and spaces gone (a doc comment is its `#[doc = ".."]`), spacing kept.
///
/// Read straight from the lexer's kinds and lengths into the stream's own text table: no token
/// tree, no span and no interned symbol, so a call shares nothing with another thread and
/// everything it allocates is in `alloc`. Groups and spacing are read as rust-analyzer's token
/// trees read them (a stray closer is punctuation; a group left open is closed at the end),
/// which the tests held it equal to while that path was in the tree.
pub fn lex<'a>(
    text: &str,
    edition: Edition,
    alloc: Alloc<'a>,
) -> Result<TokenStream<'a>, LexError> {
    lex_placed(text, InputShape::Whole, edition, alloc, None::<fn(usize, (u32, u32))>)
}

/// [`lex`]; with `places`, each token's bytes in `text` are pushed in token order, one entry
/// per token (crate::origin_column `input_places`: an input token's index mapped to its bytes).
/// One lexer: the places are the lexer's own offsets, never a second reading of the text.
pub(crate) fn lex_placed<'a>(
    text: &str,
    shape: InputShape,
    edition: Edition,
    alloc: Alloc<'a>,
    places: Option<impl FnMut(usize, (u32, u32))>,
) -> Result<TokenStream<'a>, LexError> {
    with alloc = alloc {
        lex_placed_in(text, shape, edition, places)
    }
}

fn lex_placed_in<'a>(
    text: &str,
    shape: InputShape,
    edition: Edition,
    mut places: Option<impl FnMut(usize, (u32, u32))>,
) -> Result<TokenStream<'a>, LexError> using alloc: Alloc<'a> {
    use parser::SyntaxKind::{
        F_STRING, INNER_DOC_COMMENT, L_BRACK, L_CURLY, L_PAREN, LIFETIME_IDENT, OUTER_DOC_COMMENT,
        R_BRACK, R_CURLY, R_PAREN, REGEX_STRING, UNDERSCORE,
    };

    // Bound the input before LexedStr allocates its offset and kind columns.
    check_table::<u8>(0, text.len(), Table::Text)?;
    let mut prefixed = Buf::new_in(alloc);
    let mut lexed = parser::LexedStr::new(parser_edition(edition), text);
    // A macro argument has no file header. Only if the file lexer consumed one,
    // suppress its file-start special case with a trivia token and skip that token.
    // Keep offsets relative to the original input, with nothing after its last byte.
    let header = shape == InputShape::Inside && lexed.len() != 0
        && matches!(lexed.kind(0), parser::SyntaxKind::SHEBANG | parser::SyntaxKind::FRONTMATTER);
    if header {
        let trivia = "/* */";
        check_table::<u8>(trivia.len(), text.len(), Table::Text)?;
        prefixed.push_str(trivia);
        prefixed.push_str(text);
        lexed = parser::LexedStr::new(parser_edition(edition), prefixed.as_str());
    }
    if lexed.errors().next().is_some() {
        return Err(LexError::Refused { edition });
    }
    let refused = LexError::Refused { edition };
    let ctx = Ctx::root(edition);
    let mut out = TokenStream::new_in(alloc);
    // The groups open, the innermost last.
    let mut open = guard(CapVec::<Delim>::new(), alloc);
    // A failed close never walks the stack. Every successful search pops what it visits.
    let mut counts = [0usize; 4];
    // A literal's text with `\r\n` read as `\n`, or a doc comment's quoted: rare, so one buffer.
    let mut scratch = Buf::new_in(alloc);
    let mut last: Pending = None;
    let mut offset = 0usize;
    for i in usize::from(header)..lexed.len() {
        let kind = lexed.kind(i);
        let start = offset;
        offset += lexed.text_len(i);
        let token = text.get(start..offset).ok_or(refused)?;
        let delimiter = if matches!(kind, L_PAREN | R_PAREN) {
            Some(Delim::Paren)
        } else if matches!(kind, L_CURLY | R_CURLY) {
            Some(Delim::Brace)
        } else if matches!(kind, L_BRACK | R_BRACK) {
            Some(Delim::Bracket)
        } else {
            None
        };
        // A closer closes the innermost group it matches and every group inside that one; one
        // that matches none is a punctuation token.
        if let Some(delim) = delimiter.filter(|_| kind.is_l_delimiter()) {
            joined_to(&mut out, &mut last, start);
            open.0.push(delim);
            *counts.get_mut(usize::from(delim.byte())).ok_or(refused)? += 1;
            out.open(delim, ctx)?;
        } else if let Some(target) = delimiter.filter(|target| matches!(counts.get(usize::from(target.byte())), Some(&n) if n != 0)) {
            loop {
                let delim = open.0.pop().ok_or(refused)?;
                let count = counts.get_mut(usize::from(delim.byte())).ok_or(refused)?;
                *count = count.checked_sub(1).ok_or(refused)?;
                joined_to(&mut out, &mut last, start);
                out.close(delim, ctx)?;
                if delim == target {
                    break;
                }
            }
        } else if kind == INNER_DOC_COMMENT || kind == OUTER_DOC_COMMENT {
            joined_to(&mut out, &mut last, start);
            last = None;
            doc_comment(&mut out, &mut scratch, token, text.as_bytes().get(offset) == Some(&b'\n'), kind == INNER_DOC_COMMENT, ctx)
                .ok_or(refused)??;
        } else if kind.is_punct() && kind != UNDERSCORE {
            joined_to(&mut out, &mut last, start);
            let joint = i + 1 < lexed.len() && glues_after(lexed.kind(i + 1));
            let spacing = if joint { Spacing::Joint } else { Spacing::Alone };
            let char = token.chars().next().ok_or(refused)?;
            out.punct(char, spacing, ctx)?;
            if !joint {
                last = Some((out.len() - 1, offset));
            }
        } else if kind.is_any_identifier() || kind == UNDERSCORE {
            joined_to(&mut out, &mut last, start);
            let (raw, name) = match token.strip_prefix("r#") {
                Some(name) => (Raw::Yes, name),
                None => (Raw::No, token),
            };
            out.push(TokenKind::Ident { raw, spacing: Spacing::Alone }, name, ctx)?;
            last = Some((out.len() - 1, offset));
        } else if kind.is_literal() {
            joined_to(&mut out, &mut last, start);
            // A literal's value holds LF for each CR LF break (parser::line_break).
            let source = if token.contains('\r') {
                scratch.clear();
                for piece in parser::line_break::without_break_crs(token) {
                    scratch.push_str(piece);
                }
                scratch.as_str()
            } else {
                token
            };
            let (lit, text, suffix) = literal_parts(source).ok_or(refused)?;
            let suffix_len = Table::Text.index(suffix.len())?;
            let kind = TokenKind::Literal { kind: lit, suffix_len, spacing: Spacing::Alone };
            out.push_joined(kind, text, suffix, ctx)?;
            last = Some((out.len() - 1, offset));
        } else if kind == LIFETIME_IDENT {
            joined_to(&mut out, &mut last, start);
            out.punct('\'', Spacing::Joint, ctx)?;
            let name = token.get(1..).ok_or(refused)?;
            out.ident(name, ctx)?;
            last = Some((out.len() - 1, offset));
        } else if kind == REGEX_STRING || kind == F_STRING {
            // `re"..."` regex pattern literals and `f"..."` interpolated strings are Blaze syntax,
            // never silently dropped in Rust `macro_rules!` token trees.
            return Err(refused);
        }
        // Anything else (spaces, comments, a shebang) is not a token.
        place_new(&mut places, out.len(), start, offset)?;
    }
    // In a call, only a token touching the boundary is joint with the outer closer.
    if shape == InputShape::Inside {
        joined_to(&mut out, &mut last, text.len());
    }
    // A group the text leaves open is closed at its end.
    while let Some(delim) = open.0.pop() {
        joined_to(&mut out, &mut last, 0usize);
        out.close(delim, ctx)?;
    }
    place_new(&mut places, out.len(), text.len(), text.len())?;
    Ok(out)
}

/// Gives each token pushed since the last call the bytes `start..end`: a doc comment's tokens,
/// a lifetime's two and the groups one closer closes all stand at the text they were read from;
/// a group the text left open closes at its end.
fn place_new(places: &mut Option<impl FnMut(usize, (u32, u32))>, tokens: usize, start: usize, end: usize) -> Result<(), LexError> {
    let Some(places) = places.as_mut() else { return Ok(()) };
    let too_large = |_| StreamError::TooLarge { table: Table::Text };
    let (start, end) = (u32::try_from(start).map_err(too_large)?, u32::try_from(end).map_err(too_large)?);
    places(tokens, (start, end));
    Ok(())
}

/// Whether a punctuation token is joint (`Spacing::Joint`) with a next token of `kind`: one that
/// is punctuation alone, as rustc's lexer glues operators. Lifetimes are not punctuation in rustc
/// (`&'a` gives `&` `Spacing::JointHidden`, not `Spacing::Joint`).
fn glues_after(kind: parser::SyntaxKind) -> bool {
    use parser::SyntaxKind::{
        AMP, AT, BANG, CARET, COLON, COMMA, DOLLAR, DOT, EQ, L_ANGLE, MINUS, PERCENT, PIPE, PLUS,
        POUND, QUESTION, R_ANGLE, SEMICOLON, SLASH, STAR, TILDE,
    };
    matches!(
        kind,
        EQ | L_ANGLE
            | R_ANGLE
            | BANG
            | AMP
            | PIPE
            | TILDE
            | AT
            | DOT
            | COMMA
            | SEMICOLON
            | COLON
            | POUND
            | DOLLAR
            | QUESTION
            | PLUS
            | MINUS
            | STAR
            | SLASH
            | PERCENT
            | CARET
    )
}

/// A literal token's kind, the text inside its quotes (a number's digits) and its suffix (none
/// for `_`). A quoted literal keeps its suffix as rustc's lexer does: a suffix where none is
/// allowed is an error of the literal's use. Text that is no literal is an `Err` literal.
fn literal_parts(text: &str) -> Option<(LitKind, &str, &str)> {
    use rustc_lexer::LiteralKind as L;
    let token = rustc_lexer::tokenize(text, rustc_lexer::FrontmatterAllowed::No).next();
    let Some(rustc_lexer::Token { kind: rustc_lexer::TokenKind::Literal { kind, suffix_start }, .. }) =
        token
    else {
        return Some((LitKind::Err, text, ""));
    };
    let raw = |hashes: Option<u8>| hashes.unwrap_or_default();
    let (lit, start, end) = match kind {
        L::Int { .. } => (LitKind::Integer, 0, 0),
        L::Float { .. } => (LitKind::Float, 0, 0),
        L::Char { terminated } => (LitKind::Char, 1, usize::from(terminated)),
        L::Byte { terminated } => (LitKind::Byte, 2, usize::from(terminated)),
        L::Str { terminated } => (LitKind::Str, 1, usize::from(terminated)),
        L::ByteStr { terminated } => (LitKind::ByteStr, 2, usize::from(terminated)),
        L::CStr { terminated } => (LitKind::CStr, 2, usize::from(terminated)),
        L::RawStr { n_hashes } => {
            (LitKind::StrRaw(raw(n_hashes)), 2 + usize::from(raw(n_hashes)), 1 + usize::from(raw(n_hashes)))
        }
        L::RawByteStr { n_hashes } => (
            LitKind::ByteStrRaw(raw(n_hashes)),
            3 + usize::from(raw(n_hashes)),
            1 + usize::from(raw(n_hashes)),
        ),
        L::RawCStr { n_hashes } => (
            LitKind::CStrRaw(raw(n_hashes)),
            3 + usize::from(raw(n_hashes)),
            1 + usize::from(raw(n_hashes)),
        ),
    };
    let suffix_start = wide(suffix_start);
    let suffix = text.get(suffix_start..)?;
    let inside = text.get(start..suffix_start.checked_sub(end)?)?;
    Some((lit, inside, if suffix == "_" { "" } else { suffix }))
}

/// The minimal raw-string `#` count `n` (saturated at `u8::MAX`, matching `rustc_ast`'s
/// `tokenstream.rs` doc-comment desugaring) such that no `"` followed by `n` `#`s occurs in
/// `text`.
fn raw_str_hashes(text: &str) -> u8 {
    let mut bytes = text.bytes().peekable();
    let mut needed = 0u8;
    while let Some(byte) = bytes.next() {
        if byte == b'"' {
            let mut hashes = 0u8;
            while bytes.next_if_eq(&b'#').is_some() {
                hashes = hashes.saturating_add(1);
            }
            needed = needed.max(hashes.saturating_add(1));
        }
    }
    needed
}

/// The doc comment `token` as the attribute it stands for, `#[doc = r"..."]` (`#![..]` when
/// inner), unconditionally desugared to `LitKind::DocStrRaw(n)` matching `rustc_ast`; `None` if
/// it is not a doc comment's text.
fn doc_comment(
    out: &mut TokenStream<'_>,
    scratch: &mut Buf<'_>,
    token: &str,
    followed_by_lf: bool,
    inner: bool,
    ctx: Ctx,
) -> Option<Result<(), StreamError>> {
    // A line comment's token ends before its LF, so its break's CR is no part of it; inside, each
    // CR LF is one LF of the value (parser::line_break). Bare CRs in doc comments are already
    // refused by `parser::LexedStr::new`.
    let token = match token.starts_with("//") {
        true => parser::line_break::line_comment_text(token, followed_by_lf),
        false => token,
    };
    let from_end = if token.starts_with("/*") && token.ends_with("*/") { 2 } else { 0 };
    let body = token.get(3..token.len().checked_sub(from_end)?)?;
    let normalized = if body.contains('\r') {
        scratch.clear();
        for piece in parser::line_break::without_break_crs(body) {
            scratch.push_str(piece);
        }
        scratch.as_str()
    } else {
        body
    };
    let lit_kind = LitKind::DocStrRaw(raw_str_hashes(normalized));
    let write = |out: &mut TokenStream<'_>| -> Result<(), StreamError> {
        out.punct('#', Spacing::Alone, ctx)?;
        if inner {
            out.punct('!', Spacing::Alone, ctx)?;
        }
        out.open(Delim::Bracket, ctx)?;
        out.push(TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone }, "doc", ctx)?;
        out.punct('=', Spacing::Alone, ctx)?;
        let kind = TokenKind::Literal { kind: lit_kind, suffix_len: 0, spacing: Spacing::Alone };
        out.push(kind, normalized, ctx)?;
        out.close(Delim::Bracket, ctx)
    };
    Some(write(out))
}

/// The tokens inside a delimited group whose inner text is `text` (a function-like call's
/// input as written between its delimiters): [`lex`] of the text, except that the last token
/// is joint with the closing delimiter when it touches it (`Spacing::JointHidden`), as the
/// group's own lexing makes it. This is the one form of a call's input: the names library lexes
/// a call's text with it, and the body's lowering copies the same tokens out of the stream of
/// the body around the call, so one call is one [`crate::call_key`] in both layers.
pub fn lex_inside<'a>(
    text: &str,
    edition: Edition,
    alloc: Alloc<'a>,
) -> Result<TokenStream<'a>, LexError> {
    lex_placed(text, InputShape::Inside, edition, alloc, None::<fn(usize, (u32, u32))>)
}

/// [`lex`] of a text an expansion wrote, its tokens given back their hygiene: each token whose
/// byte offset in `text` has a mark in `mark_at` (the text's origin column, blaze-scope
/// `TextMarks` or a lowered body's marks) is in a context of that mark
/// ([`crate::origin_column::TextMark::as_outer_mark`]), and a marked `$` touching `crate` is one
/// `$crate` identifier, as the expansion made it (the column starts a `$crate` row at its `$`:
/// blaze-zir `body::mark_site::column_of_copy`). A token with no mark is as [`lex`] makes it: written
/// at the call, its `$` and `crate` stay two tokens, as rustc lexes a `$crate` written outside a
/// macro.
///
/// The Reference, "Macros By Example", "Hygiene": `$crate` "refers to the crate defining the
/// macro" the token came from, wherever the token is passed on. The one reader of an item
/// text's tokens as a macro's input: a call written in the text of an item a macro wrote
/// (tracing 0.1.44's `event!` writes `static __CALLSITE: $crate::callsite::DefaultCallsite =
/// $crate::callsite2! { .., kind: $crate::metadata::Kind::EVENT, level: $crate::Level::DEBUG,
/// .. }` inside a fn body; lexed without its marks, `kind: $kind:expr` met `$` and the call
/// failed with "Binding: `expected expression`": tempo t1500, tempo-payload-types
/// `ValidationLatencyEstimator::observe`).
pub fn lex_marked<'a>(
    text: &str,
    edition: Edition,
    mark_at: &dyn Fn(u32) -> Option<crate::origin_column::TextMark>,
    alloc: Alloc<'a>,
) -> Result<TokenStream<'a>, LexError> {
    let mut storage = guard(CapVec::<(u32, u32)>::new(), alloc);
    let places = &mut storage.0;
    let lexed = lex_placed(text, InputShape::Whole, edition, alloc, Some(|n, place| {
        with alloc = alloc { places.resize(n, place) }
    }))?;
    let tokens = lexed.tokens();
    // One place per token, always (`place_new`): fewer is a lexer this function does not know.
    if places.len() != tokens.len() {
        return Err(LexError::Refused { edition });
    }
    let mut out = TokenStream::new_in(alloc);
    out.try_reserve(tokens.len(), lexed.text_table().len())?;
    let mut i = 0;
    while let Some(&token) = tokens.get(i) {
        let &(start, end) = places.get(i).ok_or(LexError::Refused { edition })?;
        // Both halves of a lifetime share one lexer range. A rendered token column
        // can mark the name separately, while a parser word marks only the quote.
        let mark = if i > 0 && places.get(i - 1) == Some(&(start, end))
            && matches!(tokens.get(i - 1).map(|t| t.kind), Some(TokenKind::Punct { char: '\'', spacing: Spacing::Joint }))
            && matches!(token.kind, TokenKind::Ident { .. })
        {
            start.checked_add(1).and_then(mark_at).or_else(|| mark_at(start))
        } else {
            mark_at(start)
        };
        let ctx = match mark {
            None => token.ctx,
            Some(mark) => out.context(CtxNode { parent: token.ctx, mark: mark.as_outer_mark() })?,
        };
        // A marked `$` whose next token is a plain `crate` starting where it ends, or a plain
        // `crate` carrying an opaque crate-root mark (`blaze_scope::crate_roots::root_mark`: what
        // the item renderer wrote for `$crate` in an item-level expansion): restore both to one
        // `$crate` identifier with `ctx` so an inner macro's `$p:path`/`$t:tt`/`$e:expr` keeps
        // the defining crate's root.
        let crate_after = mark.and_then(|m| match token.kind {
            TokenKind::Punct { char: '$', .. } if m.transparency != crate::Transparency::Transparent => {
                let next = tokens.get(i + 1)?;
                let TokenKind::Ident { raw: Raw::No, spacing } = next.kind else { return None };
                (places.get(i + 1)?.0 == end && lexed.text_of(next) == "crate").then_some((spacing, 2usize))
            }
            TokenKind::Ident { raw: Raw::No, spacing }
                if m.transparency == crate::Transparency::Opaque && m.site.module.is_none()
                    && lexed.text_of(&token) == "crate" => Some((spacing, 1usize)),
            TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Literal { .. }
            | TokenKind::Open(_) | TokenKind::Close(_) => None,
        });
        match crate_after {
            Some((spacing, step)) => {
                out.push(TokenKind::Ident { raw: Raw::No, spacing }, "$crate", ctx)?;
                i += step;
            }
            None => {
                out.push_whole(token.kind, lexed.whole_at(i), ctx)?;
                i += 1;
            }
        }
    }
    Ok(out)
}

/// The last identifier, literal, or non-glued punctuation pushed, and where its text ends: it is
/// joint (`Spacing::JointHidden`) with the next token if that one starts there.
type Pending = Option<(usize, usize)>;

/// Marks the pending token `Spacing::JointHidden` when the next token starts where it ends.
fn joined_to(out: &mut TokenStream<'_>, last: &mut Pending, next: usize) {
    if let Some((at, _)) = last.take().filter(|&(_, end)| end == next) {
        out.set_spacing(at, Spacing::JointHidden);
    }
}

// SAFETY: a closed enum; it names nothing interned.
unsafe impl Portable for Delim {}
// SAFETY: a closed enum; it names nothing interned.
unsafe impl Portable for Spacing {}
// SAFETY: a closed enum and a count of `#`s.
unsafe impl Portable for LitKind {}
// SAFETY: a closed enum.
unsafe impl Portable for Raw {}
// SAFETY: a range of the stream's own text table, the same in every process.
unsafe impl Portable for Text {}
// SAFETY: a character, counts and closed enums.
unsafe impl Portable for TokenKind {}
// SAFETY: a root by edition, or an index of the stream's own context table, which travels
// with it: never an interned `SyntaxContext`.
unsafe impl Portable for Ctx {}
// SAFETY: this expansion, or an earlier one by its record's content key.
unsafe impl Portable for MarkOf {}
// SAFETY: MarkOf identifies the expansion and the definition site uses item keys.
// Edition, transparency and the local-inner flag are independent of the host.
unsafe impl Portable for Mark {}
// SAFETY: the parent is a root or an earlier row of the same table, paired with a portable mark.
unsafe impl Portable for CtxNode {}
// SAFETY: the kind is portable and the text range and context refer to the stream's tables.
unsafe impl Portable for Token {}
// SAFETY: records encode tokens, UTF-8 bytes and context nodes in stream order.
// The derived context lookup slots, buffer addresses and allocator are excluded.
unsafe impl Portable for TokenStream<'_> {}

/// The bound checks behind the `unsafe impl`s of this module: never called, compiled.
#[expect(dead_code, reason = "compiled for its bounds, never called")]
fn fields_are_portable() {
    fn portable<T: Portable + ?Sized>() {}
    portable::<ContentId>();
    portable::<CrateItemKey>();
    portable::<Option<ItemKey>>();
    portable::<char>();
    portable::<u32>();
    portable::<[u8]>();
}

#[cfg(test)]
mod text_tests {
    use blaze_ids::{ContentId, Hasher};
    use blaze_sim::{Config, Tape};

    use super::{
        Alloc, BUFFERED, Buf, Buffered, CapVec, CrateItemKey, Ctx, CtxNode, DefSite, Delim, Edition,
        Ident, InputShape, LitKind, Mark, MarkOf, Raw, Sink, Spacing, StreamError, StreamMark, Table,
        Token, TokenKind, TokenStream, Transparency, WholeText, guard, index, lex, lex_inside,
        lex_marked, probe_row, row_slot,
    };
    use crate::{ok, some};
    use crate::atoms::{Atoms, AtomsBuilder};

    #[test]
    fn rendered_raw_hashes_count_even_when_the_payload_is_empty() {
        let alloc = blaze_own::testing::heap().alloc();
        let ctx = Ctx::root(Edition::E2024);
        let mut stream = TokenStream::new_in(alloc);
        ok(stream.ident("x", ctx));
        // Place the counter one separator and one raw literal from the cap.
        let raw = LitKind::StrRaw(u8::MAX);
        stream.tables.0.spelled = crate::limit::OUTPUT_BYTES - (1 + 3 + 2 * usize::from(u8::MAX));
        let before = stream.mark();
        ok(stream.literal(raw, "", 0, ctx));
        let full = stream.clone_in(alloc);
        assert_eq!(stream.ident("y", ctx), Err(StreamError::TooLarge { table: Table::Text }));
        assert_eq!(stream, full);
        stream.truncate(before);
        assert_eq!(stream.literal(raw, "x", 0, ctx), Err(StreamError::TooLarge { table: Table::Text }));
        ok(stream.literal(raw, "", 0, ctx));
        assert_eq!(stream.mark(), full.mark());
    }

    #[test]
    fn doubling_is_checked_against_both_remaining_tables_before_reserve() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut stream = TokenStream::new_in(alloc);
        ok(stream.ident("x", Ctx::root(Edition::E2015)));
        let rows = crate::limit::OUTPUT_BYTES / core::mem::size_of::<Token>();
        let bytes = crate::limit::OUTPUT_BYTES;
        assert_eq!(stream.check_growth(rows - 1, bytes - 1), Ok(()));
        let mut copies = 1usize;
        while stream.check_growth(copies, copies).is_ok() {
            copies *= 2;
        }
        assert_eq!(stream.try_reserve(copies, copies), Err(StreamError::TooLarge { table: Table::Tokens }));
        while stream.check_growth(0, copies).is_ok() {
            copies *= 2;
        }
        assert_eq!(stream.try_reserve(0, copies), Err(StreamError::TooLarge { table: Table::Text }));
        assert_eq!(stream.len(), 1);
    }

    #[test]
    fn forced_keywords_follow_the_lexer_but_never_become_one_name() {
        let alloc = blaze_own::testing::heap().alloc();
        for edition in [Edition::E2015, Edition::E2018] {
            let stream = ok(lex_inside("k#fn", edition, alloc));
            assert_eq!(stream.len(), 3);
            assert_eq!(stream.text_at(0), "k");
            assert!(matches!(stream.tokens()[1].kind, TokenKind::Punct { char: '#', .. }));
            assert_eq!(stream.text_at(2), "fn");
        }
        for edition in [Edition::E2021, Edition::E2024] {
            assert!(lex_inside("k#fn", edition, alloc).is_err());
            let mut stream = TokenStream::new_in(alloc);
            assert_eq!(stream.ident("k#fn", Ctx::root(edition)), Err(StreamError::ForcedKeyword));
            assert!(stream.is_empty());
            ok(stream.ident("r#fn", Ctx::root(edition)));
            assert!(matches!(stream.tokens()[0].kind, TokenKind::Ident { raw: Raw::Yes, .. }));
        }
    }

    #[test]
    fn symbols_compose_without_changing_token_spelling() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut scratch = Buf::new_in(alloc);
        for (source, symbol) in [("cafe\u{301}", "café"), ("각", "각"), ("K", "K")] {
            let stream = ok(lex_inside(source, Edition::E2021, alloc));
            assert_eq!(Ident(stream.text_at(0)).nfc(&mut scratch), Ok(symbol));
            assert_eq!(Ident(source).hash(7), Ident(symbol).hash(7));
            assert_eq!(stream.text_at(0), source);
        }
    }

    #[test]
    fn inside_uses_the_real_end_for_comments_and_places() {
        use crate::origin_column::input_places;
        let alloc = blaze_own::testing::heap().alloc();
        let edition = Edition::E2021;
        let text = ")/// doc";
        let stream = ok(lex_inside(text, edition, alloc));
        assert_eq!(stream.len(), 7);
        assert!(matches!(stream.tokens()[0].kind, TokenKind::Punct { char: ')', .. }));
        assert_eq!(stream.text_at(5), " doc");
        let places = ok(input_places(text, InputShape::Inside, edition, alloc));
        assert_eq!(places.len(), stream.len());
        assert_eq!(places[0], (0, 1));
        assert_eq!(&places[1..], &[(1, 8); 6]);

        let text = "[x// rest";
        let stream = ok(lex_inside(text, edition, alloc));
        assert_eq!(stream.len(), 3);
        assert_eq!(stream.tokens()[1].kind.spacing(), Spacing::Alone);
        assert_eq!(stream.tokens()[2].kind, TokenKind::Close(Delim::Bracket));
        let places = ok(input_places(text, InputShape::Inside, edition, alloc));
        assert_eq!(places.as_slice(), &[(0, 1), (1, 2), (9, 9)]);
    }

    #[test]
    fn inside_preserves_header_like_tokens_and_boundary_spacing() {
        let alloc = blaze_own::testing::heap().alloc();
        for text in ["", ")", "#!foo", "---\nx\n---\n", "x", "x ", "'a", "[x]", "x +"] {
            let inside = ok(lex_inside(text, Edition::E2021, alloc));
            let mut source = Buf::new_in(alloc);
            source.push_char('{');
            source.push_str(text);
            source.push_char('}');
            let whole = ok(lex(source.as_str(), Edition::E2021, alloc));
            assert_eq!(inside, ok(whole.copy_in(1..whole.len() - 1, alloc)), "{text}");
        }
    }

    #[test]
    fn invalid_literal_suffix_leaves_both_tables_unchanged() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut stream = TokenStream::new_in(alloc);
        let ctx = Ctx::root(Edition::E2021);
        ok(stream.ident("before", ctx));
        let before = stream.clone_in(alloc);
        let literal = |suffix_len| TokenKind::Literal {
            kind: LitKind::Str, suffix_len, spacing: Spacing::Alone,
        };
        // "éβ" has character boundaries at 0, 2 and 4 only.
        for suffix_len in [1, 3, 5, u32::MAX] {
            let error = Err(StreamError::TooLarge { table: Table::Text });
            assert_eq!(stream.literal(LitKind::Str, "éβ", suffix_len, ctx), error);
            assert_eq!(stream.push(literal(suffix_len), "éβ", ctx), error);
            assert_eq!(stream.push_joined(literal(suffix_len), "é", "β", ctx), error);
            assert_eq!(stream, before);
        }
        for suffix_len in [0, 2, 4] {
            ok(stream.push_joined(literal(suffix_len), "é", "β", ctx));
            assert_eq!(stream.text_at(stream.len() - 1), "éβ");
        }
    }

    #[test]
    fn colliding_rows_remain_distinct_across_growth_and_wraparound() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut slots = guard(CapVec::<u32>::new(), alloc);
        for row in 0..64 {
            let slot = probe_row(&mut slots.0, row, u64::MAX, |_| u64::MAX, |i| i == row, alloc);
            assert_eq!(slots.0[slot], 0);
            slots.0[slot] = index(row) + 1;
        }
        for row in (0..64).rev() {
            let slot = row_slot(&slots.0, u64::MAX, |i| i == row);
            assert_eq!(slots.0[slot], index(row) + 1);
            slots.0[slot] = 0;
        }
    }

    #[test]
    fn marked_lifetime_and_derive_paths_keep_their_own_contexts() {
        let alloc = blaze_own::testing::heap().alloc();
        let mark = |hygiene| crate::origin_column::TextMark {
            site: DefSite { krate: CrateItemKey(ContentId([3; 32])), module: None },
            transparency: Transparency::SemiOpaque,
            edition: Edition::E2021,
            local_inner: false,
            hygiene,
        };
        for separate in [false, true] {
            let marks = |at| match at {
                0 => Some(mark(1)),
                1 if separate => Some(mark(2)),
                _ => None,
            };
            let stream = ok(lex_marked("'a", Edition::E2021, &marks, alloc));
            let tokens = stream.tokens();
            assert_eq!(stream.non_transparent_mark(tokens[0].ctx), Some(mark(1).as_outer_mark()));
            assert_eq!(stream.non_transparent_mark(tokens[1].ctx),
                Some(mark(if separate { 2 } else { 1 }).as_outer_mark()));
        }

        let sites = |first: usize| {
            let marks = |at| match at {
                9 => Some(mark(1)),
                11 => Some(mark(2)),
                _ => None,
            };
            let item = ok(lex_marked("#[derive(A,B)] struct S;", Edition::E2021, &marks, alloc));
            let mut derives = some(ok(crate::ItemAttrs::new(item).derives(&mut |_, _| Ok::<bool, ()>(true))));
            let _ = ok(derives.call_site(first, Edition::E2021));
            [ok(derives.call_site(0, Edition::E2021)), ok(derives.call_site(1, Edition::E2021))]
        };
        let forward = sites(0);
        assert_ne!(forward[0].ctx, forward[1].ctx);
        assert_eq!(forward, sites(1));
    }

    #[test]
    fn refused_hygiene_storage_leaves_the_stream_unchanged() {
        let inline = blaze_own::Inline::<1>::new();
        let erased = blaze_own::Erased::new(&inline);
        let mut stream = TokenStream::new_in(erased.bump().alloc());
        let before = stream.mark();
        let node = CtxNode {
            parent: Ctx::root(Edition::E2021),
            mark: Mark {
                of: MarkOf::This,
                transparency: Transparency::Opaque,
                edition: Edition::E2021,
                site: DefSite { krate: CrateItemKey(ContentId([3; 32])), module: None },
                local_inner: false,
            },
        };
        let mut source = TokenStream::new_in(blaze_own::testing::heap().alloc());
        let ctx = ok(source.context(node));
        let refused = Err(StreamError::TooLarge { table: Table::Contexts });
        assert_eq!(stream.context(node), refused);
        assert_eq!(stream.mark(), before);
        assert_eq!(stream.import_ctx(&source, ctx), refused);
        assert_eq!(stream.mark(), before);
    }

    #[test]
    fn transparent_marks_keep_the_parser_edition_and_local_inner_flag() {
        let arena = blaze_own::testing::arena();
        let mut stream = TokenStream::new_in(arena.alloc());
        let mark = Mark {
            of: MarkOf::This,
            transparency: Transparency::Transparent,
            edition: Edition::E2024,
            site: DefSite { krate: CrateItemKey(ContentId([3; 32])), module: None },
            local_inner: true,
        };
        let ctx = ok(stream.context(CtxNode { parent: Ctx::root(Edition::E2015), mark }));
        ok(stream.ident("gen", ctx));
        let origins = [crate::TokenOrigin::Made(Transparency::Transparent)];
        let bytes = ok(crate::token_record(arena, &stream, &origins, &crate::OriginMaps::NONE));
        let record = ok(blaze_tokens::Tokens::open(bytes));
        assert_eq!(record.edition(0), Edition::E2024);
        assert_eq!(record.mark(0), Some(crate::token_record::record_mark(mark)));
        assert_eq!(stream.non_transparent_mark(ctx), None);
    }

    #[test]
    fn context_indices_survive_rollback_copy_and_sealing_equal_marks() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut stream = TokenStream::new_in(alloc);
        let root = Ctx::root(Edition::E2021);
        let node = |of| CtxNode {
            parent: root,
            mark: Mark {
                of,
                transparency: Transparency::Opaque,
                edition: Edition::E2024,
                site: DefSite { krate: CrateItemKey(ContentId([3; 32])), module: None },
                local_inner: true,
            },
        };
        let outer = |n: u32| {
            let mut id = [0; 32];
            id[28..].copy_from_slice(&n.to_le_bytes());
            node(MarkOf::Outer(ContentId(id)))
        };
        // Keep both equal marks off row zero so lookup must rebuild and probe the index.
        let first = ok(stream.context(outer(u32::MAX)));
        let own = ok(stream.context(node(MarkOf::This)));
        let count = if cfg!(miri) { 48 } else { 4096 };
        for n in 0..count {
            assert_eq!(ok(stream.context(outer(n))).node(), Some(n + 2));
        }
        let checkpoint = stream.mark();
        ok(stream.context(outer(count)));
        stream.truncate(checkpoint);
        assert_eq!(stream.contexts().len(), checkpoint.contexts);
        for n in count..2 * count {
            let ctx = ok(stream.context(outer(n)));
            ok(stream.punct('+', Spacing::Alone, ctx));
        }
        stream.truncate(checkpoint);
        for n in (0..count).rev() {
            assert_eq!(ok(stream.context(outer(n))).node(), Some(n + 2));
        }
        assert_eq!(ok(stream.context(outer(count + 7))).node(), Some(count + 2));
        let parent = ok(stream.context(outer(0)));
        let child = ok(stream.context(CtxNode { parent: own, ..outer(3) }));
        let duplicate = ok(stream.context(CtxNode { parent, ..outer(3) }));
        ok(stream.ident("child", duplicate));
        stream.seal(ContentId([0; 32]));
        let canonical = ok(stream.context(CtxNode { parent: own, ..outer(3) }));
        assert_eq!(stream.tokens()[0].ctx, canonical);
        assert_eq!(stream.tokens()[0].ctx.raw() + 1, child.raw());
        assert_eq!(stream.context(outer(0)), Ok(own));
        let mut copy = stream.clone_in(alloc);
        assert_eq!(copy.context(outer(0)), Ok(own));
        assert_eq!(copy, stream);
        let last = ok(copy.context(outer(count + 7)));
        ok(copy.ident("sealed", last));
        let mut expansion = crate::Expansion::new_in(alloc);
        expansion.tokens = copy.clone_in(alloc);
        for _ in 0..2 {
            expansion.origins.push(crate::TokenOrigin::Made(Transparency::Transparent));
        }
        let bytes = ok(expansion.write_record(blaze_own::testing::arena(), &crate::OriginMaps::NONE));
        let read = ok(crate::Expansion::read_record(&bytes, alloc));
        assert_eq!(read, expansion);
        assert_eq!(read.tokens.tokens()[1].ctx, last);
        copy.clear();
        assert_eq!(copy.context(outer(7)), Ok(first));
    }

    #[test]
    fn unmatched_closers_above_deep_open_groups_stay_punctuation() {
        let alloc = blaze_own::testing::heap().alloc();
        let depth = if cfg!(miri) { 16 } else { 8192 };
        let mut source = guard(CapVec::<u8>::new(), alloc);
        with alloc = alloc {
            source.0.resize(depth, b'(');
            source.0.resize(2 * depth, b']');
            source.0.extend_from_slice(b"{[)]");
        }
        let text = ok(core::str::from_utf8(&source.0));
        let stream = ok(lex(text, Edition::E2021, alloc));
        let tokens = stream.tokens();
        assert_eq!(tokens.len(), 3 * depth + 5);
        for token in &tokens[depth..2 * depth] {
            assert!(matches!(token.kind, TokenKind::Punct { char: ']', .. }));
        }
        assert_eq!(tokens[2 * depth + 2].kind, TokenKind::Close(Delim::Bracket));
        assert_eq!(tokens[2 * depth + 3].kind, TokenKind::Close(Delim::Brace));
        assert_eq!(tokens[2 * depth + 4].kind, TokenKind::Close(Delim::Paren));
        assert!(matches!(tokens[2 * depth + 5].kind, TokenKind::Punct { char: ']', .. }));
        assert!(tokens[2 * depth + 6..].iter().all(|t| t.kind == TokenKind::Close(Delim::Paren)));
    }

    /// Texts of one to four bytes a character, a long one past a [`Buffered`] feed among them.
    const PIECES: [&str; 6] = ["a", "é", "日本", "🦀", "r#x", ""];

    // Each Buf guards its own string, including on truncate, clear and a failed push.
    fn keep<'a>(texts: &mut CapVec<Buf<'a>>, text: &str) using alloc: Alloc<'a> {
        texts.reserve(1);
        let mut saved = Buf::new_in(alloc);
        saved.push_str(text);
        texts.push(saved);
    }

    /// A drawn stream: idents, punctuation, groups and literals whose texts are drawn pieces
    /// (some longer than a feed), each pushed text kept beside it, then copied token by token
    /// ([`TokenStream::push_from`]) into a second stream.
    fn drawn<'a>(tape: &Tape, texts: &mut CapVec<Buf<'a>>) -> TokenStream<'a> using alloc: Alloc<'a> {
        let ctx = Ctx::root(Edition::ALL[tape.index(Edition::ALL.len(), "edition")]);
        let mut stream = TokenStream::new_in(alloc);
        let count = tape.index(if cfg!(miri) { 12 } else { 300 }, "tokens");
        for _ in 0..count {
            let mut text = Buf::new_in(alloc);
            let pieces = match tape.one_in(40, "long") {
                true => BUFFERED / 2 + tape.index(BUFFERED, "long pieces"),
                false => tape.index(6, "pieces"),
            };
            for _ in 0..pieces {
                text.push_str(PIECES[tape.index(PIECES.len(), "piece")]);
            }
            let as_str = text.as_str();
            let pushed = ok(match tape.below(4, "kind") {
                0 => stream.push(TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone }, as_str, ctx).map(|()| as_str),
                1 => stream.punct('+', Spacing::Joint, ctx).map(|()| ""),
                2 => stream.literal(LitKind::Str, as_str, 0, ctx).map(|()| as_str),
                _ => stream.open(Delim::Paren, ctx).map(|()| ""),
            });
            keep(texts, pushed);
        }
        stream
    }

    /// A drawn text of up to five pieces.
    fn piece_text<'a>(tape: &Tape) -> Buf<'a> using alloc: Alloc<'a> {
        let mut text = Buf::new_in(alloc);
        for _ in 0..tape.index(6, "pieces") {
            text.push_str(PIECES[tape.index(PIECES.len(), "piece")]);
        }
        text
    }

    /// The whole text table is one `str`, and every token reads back the text it was pushed
    /// with.
    fn reads_back(stream: &TokenStream<'_>, want: &[Buf<'_>], step: &str) {
        assert!(core::str::from_utf8(stream.text_table()).is_ok(), "after {step}: the text table is not one `str`");
        assert_eq!(stream.len(), want.len(), "after {step}: the token count");
        for (at, text) in want.iter().enumerate() {
            assert_eq!(stream.text_at(at), text.as_str(), "after {step}: token {at}");
        }
    }

    /// The ways a token's text enters a table, as [`every_push_path_keeps_the_table_one_str`]
    /// draws them; it also cuts back to marks and clears.
    const PATHS: [&str; 12] = [
        "push", "ident", "punct", "literal", "open or close", "push_whole of a &str",
        "push_whole of whole_at", "push_joined", "push_from", "mark", "truncate", "clear",
    ];

    /// No way in puts anything but UTF-8 into a stream's text table, so
    /// [`TokenStream::text_of`] reads it unchecked. Drawn steps through every push path
    /// ([`PATHS`]: the public `push`, `ident`, `punct`, `literal`, `open`, `close` and
    /// `push_from`, and the crate's `push_whole` of a `&str` and of another stream's
    /// `whole_at`, and `push_joined`), with cuts back to marks and clears between them; then the
    /// stream copied ([`TokenStream::copy_in`], [`TokenStream::clone_in`]) and written to an
    /// atom table and read back ([`TokenStream::from_rows`], and [`Atoms::extend_rows`] of a
    /// table regained through [`crate::atoms::Checked::atoms`]). After each, the whole table is
    /// UTF-8 and every token reads back its text.
    ///
    /// The other half, that nothing else writes a table, is the code's shape, not a test: this
    /// crate runs no doctests (`doctest = false`), so no `compile_fail` example shows it. The
    /// table is a private field of [`TokenStream`]. Its only append path, `push_joined`,
    /// takes whole strings.
    #[test]
    fn every_push_path_keeps_the_table_one_str() {
        blaze_sim::check(Config::cases(if cfg!(miri) { 4 } else { 128 }), |tape| {
            let alloc = blaze_own::testing::heap().alloc();
            let ctx = Ctx::root(Edition::ALL[tape.index(Edition::ALL.len(), "edition")]);
            // A second stream, to copy tokens from.
            let mut other_texts = guard(CapVec::<Buf<'_>>::new(), alloc);
            let other = with alloc = alloc { drawn(tape, &mut other_texts.0) };
            let mut stream = TokenStream::new_in(alloc);
            // What each token of `stream` reads back, kept beside it.
            let mut expected = guard(CapVec::<Buf<'_>>::new(), alloc);
            let want = &mut expected.0;
            // Marks taken and not yet cut below, each with the token count then.
            let mut marks = guard(CapVec::<(StreamMark, usize)>::new(), alloc);
            let ident = TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone };
            for _ in 0..tape.index(if cfg!(miri) { 16 } else { 120 }, "steps") {
                let drawn_text = with alloc = alloc { piece_text(tape) };
                let text = drawn_text.as_str();
                let path = tape.index(PATHS.len(), "path");
                match path {
                    0 => {
                        ok(stream.push(ident, text, ctx));
                        with alloc = alloc { keep(want, text) };
                    }
                    1 => {
                        ok(stream.ident(text, ctx));
                        with alloc = alloc { keep(want, text.strip_prefix("r#").unwrap_or(text)) };
                    }
                    2 => {
                        ok(stream.punct('+', Spacing::Joint, ctx));
                        with alloc = alloc { keep(want, "") };
                    }
                    3 => {
                        ok(stream.literal(LitKind::Str, text, 0, ctx));
                        with alloc = alloc { keep(want, text) };
                    }
                    4 => {
                        let pushed = match tape.coin("open") {
                            true => stream.open(Delim::Paren, ctx),
                            false => stream.close(Delim::Paren, ctx),
                        };
                        ok(pushed);
                        with alloc = alloc { keep(want, "") };
                    }
                    5 => {
                        ok(stream.push_whole(ident, WholeText::of(text), ctx));
                        with alloc = alloc { keep(want, text) };
                    }
                    6 | 8 if other.is_empty() => continue,
                    6 => {
                        let at = tape.index(other.len(), "copied");
                        ok(stream.push_whole(other.tokens()[at].kind, other.whole_at(at), ctx));
                        with alloc = alloc { keep(want, other_texts.0[at].as_str()) };
                    }
                    7 => {
                        let tail_text = with alloc = alloc { piece_text(tape) };
                        let tail = tail_text.as_str();
                        let suffix_len = ok(u32::try_from(tail.len()));
                        let kind = TokenKind::Literal { kind: LitKind::Str, suffix_len, spacing: Spacing::Alone };
                        ok(stream.push_joined(kind, text, tail, ctx));
                        let mut joined = drawn_text;
                        joined.push_str(tail);
                        with alloc = alloc {
                            want.reserve(1);
                            want.push(joined);
                        }
                    }
                    8 => {
                        let at = tape.index(other.len(), "copied");
                        ok(stream.push_from(&other, at));
                        with alloc = alloc { keep(want, other_texts.0[at].as_str()) };
                    }
                    9 => with alloc = alloc { marks.0.push((stream.mark(), want.len())) },
                    10 if marks.0.is_empty() => continue,
                    10 => {
                        let back = tape.index(marks.0.len(), "mark");
                        let (mark, len) = marks.0[back];
                        stream.truncate(mark);
                        want.truncate(len);
                        // The marks taken after it are past the end now: dropped, as a caller's are.
                        marks.0.truncate(back + 1);
                    }
                    _ => {
                        stream.clear();
                        want.clear();
                        marks.0.clear();
                    }
                }
                reads_back(&stream, want, PATHS[path]);
            }

            let copy = ok(stream.copy_in(0..stream.len(), alloc));
            reads_back(&copy, want, "copy_in");
            reads_back(&stream.clone_in(alloc), want, "clone_in");

            let mut builder = AtomsBuilder::new_in(alloc, tape.below(u64::MAX, "seed"));
            let mut interned = guard(CapVec::<u32>::new(), alloc);
            with alloc = alloc {
                ok(builder.intern_stream(&stream, &mut interned.0));
            }
            let built = builder.finish();
            let mut rows = guard(CapVec::<u8>::new(), alloc);
            with alloc = alloc { built.rows(&interned.0, &mut rows.0) };
            let atoms = ok(Atoms::of(&built.atoms, &built.text));
            let back = ok(TokenStream::from_rows(&atoms, &rows.0, ctx, alloc));
            reads_back(&back, want, "from_rows");
            let proof = atoms.checked();
            // SAFETY: `built.atoms` and `built.text` are the very bytes `Atoms::of` proved just
            // above, and nothing has written them since (`built` is not borrowed mutably).
            let again = some(unsafe { proof.atoms(&built.atoms, &built.text) });
            let mut grown = stream.clone_in(alloc);
            ok(again.extend_rows(&mut grown, &rows.0, |_| ctx));
            let mut twice = guard(CapVec::<Buf<'_>>::new(), alloc);
            for text in want.iter().chain(want.iter()) {
                with alloc = alloc { keep(&mut twice.0, text.as_str()) };
            }
            reads_back(&grown, &twice.0, "extend_rows of a regained table");
        });
    }

    /// A cut inside a character is refused: the table stays one `str`. A mark is only ever
    /// taken between pushes, so this one is made by hand, its text cut one byte into `é`.
    #[test]
    fn a_cut_inside_a_character_is_refused() {
        let alloc = blaze_own::testing::heap().alloc();
        let ctx = Ctx::root(Edition::E2021);
        let mut stream = TokenStream::new_in(alloc);
        ok(stream.push(TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone }, "é", ctx));
        let before = stream.clone_in(alloc);
        stream.truncate(StreamMark { tokens: 0, text: 1, contexts: 0, spelled: 0 });
        assert_eq!(stream, before);
        assert_eq!(stream.text_at(0), "é");
        stream.truncate(StreamMark { tokens: 0, text: 0, contexts: 1, spelled: 0 });
        assert_eq!(stream, before);
    }

    /// Every token's text reads back as the `str` pushed; a stream copied token by
    /// token is equal and reads back the same; and its canonical bytes hash to one digest fed
    /// to a hasher directly, through a [`Buffered`], or written out first.
    #[test]
    fn buffered_encode_is_encode() {
        blaze_sim::check(Config::cases(if cfg!(miri) { 4 } else { 128 }), |tape| {
            let alloc = blaze_own::testing::heap().alloc();
            let mut texts = guard(CapVec::<Buf<'_>>::new(), alloc);
            let stream = with alloc = alloc { drawn(tape, &mut texts.0) };
            for (at, text) in texts.0.iter().enumerate() {
                assert_eq!(stream.text_at(at), text.as_str(), "token {at}");
            }
            let copy = ok(stream.copy_in(0..stream.len(), alloc));
            assert!(copy == stream, "a copy token by token is the stream");
            for at in 0..stream.len() {
                assert_eq!(copy.text_at(at), stream.text_at(at), "copied token {at}");
            }
            let mut direct = Hasher::new("blaze v2 expand test 1");
            stream.encode(&mut direct);
            let mut buffered = Hasher::new("blaze v2 expand test 1");
            stream.encode(&mut Buffered::new(&mut buffered));
            let mut bytes = guard(CapVec::<u8>::new(), alloc);
            stream.encode(&mut *bytes);
            let written = ContentId::of("blaze v2 expand test 1", &bytes.0);
            assert_eq!(buffered.finish(), direct.finish(), "through a Buffered");
            assert_eq!(written, direct.finish(), "written out first");
        });
    }

    /// Totals a byte either side of 1, 2, 4, 8 and 16 chunks (and on them) put through a
    /// [`Buffered`] in drawn pieces (a token's few bytes, a block or so, a feed's edges, longer
    /// than a feed): its digest is the plain streamed one and the one-shot digest of the same
    /// bytes (blaze-blake3's tree, another path than the hasher's lazily merged stack).
    #[test]
    fn buffered_across_chunk_edges_is_one_shot() {
        let chunk = blaze_ids::b3::CHUNK_LEN;
        let alloc = blaze_own::testing::heap().alloc();
        let mut data = guard(CapVec::<u8>::new(), alloc);
        with alloc = alloc {
            data.0.extend_from_iter((0..16 * chunk + 1).map(|n: usize| n.wrapping_mul(131).to_le_bytes()[0]));
        }
        let data = data.0.as_slice();
        blaze_sim::check(Config::cases(if cfg!(miri) { 4 } else { 64 }), |tape| {
            let edge = tape.index(if cfg!(miri) { 6 } else { 15 }, "total");
            let total = ([1, 2, 4, 8, 16][edge / 3] * chunk - 1) + edge % 3;
            let mut direct = Hasher::new("blaze v2 expand test 1");
            let mut buffered = Hasher::new("blaze v2 expand test 1");
            {
                let mut sink = Buffered::new(&mut buffered);
                let mut at = 0;
                while at < total {
                    let take = match tape.below(4, "piece kind") {
                        0 => tape.index(9, "a token's"),
                        1 => tape.index(200, "a block or so"),
                        2 => BUFFERED - 1 + tape.index(3, "a feed's edge"),
                        _ => tape.index(3 * BUFFERED, "any"),
                    }
                    .min(total - at);
                    direct.update(&data[at..at + take]);
                    sink.put(&data[at..at + take]);
                    at += take;
                }
                // Dropped here: the held bytes are fed.
            }
            let want = ContentId::of("blaze v2 expand test 1", &data[..total]);
            assert_eq!(direct.finish(), want, "{total} B, streamed against one shot");
            assert_eq!(buffered.finish(), want, "{total} B, through a Buffered against one shot");
        });
    }
}
