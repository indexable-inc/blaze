//! The record's form: its columns ([`TokensRoot`]), its schema and form number, and the words a
//! token is made of ([`TokenRange`], [`Ctx`], [`CtxNode`], [`Mark`], [`MarkOf`], [`Origin`],
//! [`Lexeme`]), each defined once here for the writer (blaze-expand) and every reader.
//!
//! One rule per fact, used by the builder before it writes and by [`crate::Tokens::open`] once
//! after: [`check_word`], [`needs_lexeme`], [`Ctx::is_in`], [`Origin::from_parts`].

use blaze_format_core::{Part, Record, SchemaHash, Slice};
use blaze_id::{ContentId, CrateItemKey, ItemKey};
pub(crate) use blaze_own::blaze_int::idx as at;
use blaze_surface::{DefSite, Edition, Transparency};
use parser::SyntaxKind;

/// What the columns mean: raised whenever a number in this module changes meaning. A record of
/// another form is refused by its schema ([`TOKENS_SCHEMA`]) and written again (rule 26).
// 2: `NodeRow` carries `local_inner` in `flags` (bit 2), 2026-11-27.
pub const FORM: u64 = 2;

/// The record's schema: its name, [`FORM`] and the root's layout.
pub const TOKENS_SCHEMA: SchemaHash = blaze_format_core::schema_of(&[
    Part::Str("blaze-tokens Tokens"),
    Part::U64(FORM),
    Part::Schema(<TokensRoot as Record>::SCHEMA),
]);

/// The parser's words end in this many `EOF` words ([`parser::Tokens::PAD`]).
pub(crate) const PAD: usize = parser::Tokens::PAD;

/// A token's lexeme column entry when its kind's text is fixed (a punctuation, a delimiter, a
/// keyword): its text is [`SyntaxKind::fixed_text`].
pub(crate) const NO_LEXEME: u32 = u32::MAX;

/// The most tokens a record holds: every index, every end and the pad's words fit a `u32`.
pub(crate) const MAX_TOKENS: u32 = u32::MAX - 8;

// All bits above FRAGMENT belong to the parser extension field.
const EXTENSIONS_SHIFT: u32 = parser::FRAGMENT.trailing_zeros() + 1;
const EXTENSION_BITS: u32 = u32::MAX << EXTENSIONS_SHIFT;

blaze_format_core::record! {
    /// Tokens `start..end` of a token record (or of a view of one: [`crate::Tokens::slice`]),
    /// counted in tokens. A position inside an expansion is one of these (D122 rule 2): an
    /// item's extent, a body's, a nested call's input, a finding's. There is no conversion from
    /// a byte range: a reader that holds bytes holds a file, not an expansion.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    pub struct TokenRange: 1 {
        pub start: u32,
        pub end: u32,
    }
}

impl TokenRange {
    /// Tokens `start..end`. Panics when `end < start`, which names no tokens.
    pub const fn new(start: u32, end: u32) -> TokenRange {
        assert!(start <= end, "a token range that ends before it starts");
        TokenRange { start, end }
    }

    pub const fn len(self) -> u32 {
        assert!(self.start <= self.end, "an inverted token range");
        self.end - self.start
    }

    pub const fn is_empty(self) -> bool {
        self.start == self.end
    }

    /// Whether `inner` lies inside this range.
    pub const fn contains(self, inner: TokenRange) -> bool {
        self.start <= inner.start && inner.start <= inner.end && inner.end <= self.end
    }
}

/// A token's hygiene context: the root of an edition (a token no expansion made), or a node of
/// its record's context table. The same numbering blaze-expand's contexts column holds today.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Ctx(u32);

impl Ctx {
    /// The values below this are the roots, one per [`Edition`] (its byte).
    pub(crate) const ROOTS: u32 = 4;

    /// The root context of `edition`.
    pub fn root(edition: Edition) -> Ctx {
        Ctx(u32::from(edition.byte()))
    }

    /// The context of node `index` of a table.
    pub(crate) const fn of_node(index: u32) -> Ctx {
        Ctx(index + Ctx::ROOTS)
    }

    /// The edition of a root context; `None` for a node.
    pub fn root_edition(self) -> Option<Edition> {
        match self.0 < Ctx::ROOTS {
            true => Edition::from_byte(u8::try_from(self.0).ok()?),
            false => None,
        }
    }

    /// The index of a node in its record's table; `None` for a root.
    pub const fn node(self) -> Option<u32> {
        self.0.checked_sub(Ctx::ROOTS)
    }

    /// The context as the record holds it.
    pub const fn raw(self) -> u32 {
        self.0
    }

    pub(crate) const fn from_raw(raw: u32) -> Ctx {
        Ctx(raw)
    }

    /// Whether `raw` names a root or one of the first `nodes` nodes of a table.
    pub(crate) fn is_in(raw: u32, nodes: usize) -> bool {
        match raw.checked_sub(Ctx::ROOTS) {
            // Below `ROOTS`: each of the four values is an edition's byte.
            None => true,
            Some(node) => at(node) < nodes,
        }
    }

    /// Decode a root or a reference to one of the first `nodes` context rows.
    pub fn checked(raw: u32, nodes: usize) -> Option<Ctx> {
        Self::is_in(raw, nodes).then_some(Self::from_raw(raw))
    }

    /// The edition used by blaze-expand's emit_words, including transparent marks.
    pub(crate) fn edition(self, nodes: &[NodeRow]) -> Option<Edition> {
        match self.node() {
            Some(index) => Some(nodes.get(at(index))?.edition),
            None => self.root_edition(),
        }
    }
}

/// Which expansion a mark is of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MarkOf {
    /// The expansion the record is the output of, wherever it is placed.
    This,
    /// An earlier expansion, by its record's key.
    Outer(ContentId),
}

/// One expansion's mark on a context.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Mark {
    pub of: MarkOf,
    pub transparency: Transparency,
    /// The edition of the definition: what the token is read in.
    pub edition: Edition,
    pub site: DefSite,
    /// Whether this mark came from a `#[macro_export(local_inner_macros)]` macro definition.
    pub local_inner: bool,
}

/// A context of a record's table: a mark over a parent context, which is a root or an earlier
/// node.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CtxNode {
    pub parent: Ctx,
    pub mark: Mark,
}

/// Where a token of an expansion came from, by token index into one of the call's or the
/// definition's streams, never a byte position (rule 71): blaze-expand's `TokenOrigin`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Origin {
    /// Token `n` of the call's input.
    Input(u32),
    /// Token `n` of the attribute's arguments.
    AttrArgs(u32),
    /// Token `n` of the definition's body.
    Def(u32),
    /// Token `n` of a `macro m(params)` definition's parameters.
    Params(u32),
    /// Made by the expansion, with this transparency.
    Made(Transparency),
}

impl Origin {
    /// Its tag and value, as the two origin columns hold them.
    pub(crate) fn parts(self) -> (u8, u32) {
        match self {
            Origin::Input(at) => (0, at),
            Origin::AttrArgs(at) => (1, at),
            Origin::Def(at) => (2, at),
            Origin::Params(at) => (3, at),
            Origin::Made(transparency) => (4, u32::from(transparency.byte())),
        }
    }

    /// What [`Origin::parts`] wrote; `None` for a pair it does not write.
    pub(crate) fn from_parts(tag: u8, value: u32) -> Option<Origin> {
        Some(match tag {
            0 => Origin::Input(value),
            1 => Origin::AttrArgs(value),
            2 => Origin::Def(value),
            3 => Origin::Params(value),
            4 => Origin::Made(Transparency::from_byte(u8::try_from(value).ok()?)?),
            _ => return None,
        })
    }
}

/// A lexeme of a record's table, by its number: first-seen order, so two builders of the same
/// tokens number them alike. Two tokens of one record with one lexeme have equal numbers.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Lexeme(pub(crate) u32);

impl Lexeme {
    pub const fn index(self) -> u32 {
        self.0
    }
}

const FLAG_OUTER: u8 = 1 << 0;
const FLAG_HAS_MODULE: u8 = 1 << 1;
const FLAG_LOCAL_INNER: u8 = 1 << 2;
const FLAGS_USED: u8 = FLAG_OUTER | FLAG_HAS_MODULE | FLAG_LOCAL_INNER;

blaze_format_core::record! {
    /// A node of the context table: its mark's keys (zero where [`FLAG_OUTER`] or
    /// [`FLAG_HAS_MODULE`] is clear), its parent's raw [`Ctx`], and the mark's words.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub struct NodeRow: 2 {
        pub(crate) of: ContentId,
        pub(crate) krate: ContentId,
        pub(crate) module: ContentId,
        pub(crate) parent: u32,
        pub(crate) transparency: Transparency,
        pub(crate) edition: Edition,
        pub(crate) flags: u8,
        pub(crate) reserved: u8,
    }
}

const ZERO: ContentId = ContentId([0; 32]);

impl NodeRow {
    pub fn of(node: CtxNode) -> NodeRow {
        let Mark { of, transparency, edition, site, local_inner } = node.mark;
        let (outer, of) = match of {
            MarkOf::This => (false, ZERO),
            MarkOf::Outer(key) => (true, key),
        };
        let mut flags = 0u8;
        if outer {
            flags |= FLAG_OUTER;
        }
        if site.module.is_some() {
            flags |= FLAG_HAS_MODULE;
        }
        if local_inner {
            flags |= FLAG_LOCAL_INNER;
        }
        NodeRow {
            of,
            krate: site.krate.0,
            module: site.module.map_or(ZERO, |module| module.0),
            parent: node.parent.raw(),
            transparency,
            edition,
            flags,
            reserved: 0,
        }
    }

    pub fn node(self) -> CtxNode {
        let outer = (self.flags & FLAG_OUTER) != 0;
        let has_module = (self.flags & FLAG_HAS_MODULE) != 0;
        let local_inner = (self.flags & FLAG_LOCAL_INNER) != 0;
        CtxNode {
            parent: Ctx::from_raw(self.parent),
            mark: Mark {
                of: match outer {
                    true => MarkOf::Outer(self.of),
                    false => MarkOf::This,
                },
                transparency: self.transparency,
                edition: self.edition,
                site: DefSite {
                    krate: CrateItemKey(self.krate),
                    module: has_module.then_some(ItemKey(self.module)),
                },
                local_inner,
            },
        }
    }

    /// Why row `index` is not one [`NodeRow::of`] writes into a table: its parent not a root or
    /// an earlier node, reserved bits set, or a key where its flag says none.
    pub fn refused(self, index: usize) -> Option<&'static str> {
        if !Ctx::is_in(self.parent, index) {
            return Some("a context whose parent is not a root or an earlier context");
        }
        if (self.flags & !FLAGS_USED) != 0 || self.reserved != 0 {
            return Some("a context node with reserved flag bits set");
        }
        if (self.flags & FLAG_OUTER) == 0 && self.of != ZERO {
            return Some("a mark of this expansion that names an outer one");
        }
        if (self.flags & FLAG_HAS_MODULE) == 0 && self.module != ZERO {
            return Some("a definition site with a module its flag says it has not");
        }
        None
    }
}

blaze_format_core::record! {
    /// The root: one column per fact, each a slice of the buffer.
    ///
    /// - `words`: per token its parser word, then [`PAD`] words of `EOF`: n + 4 entries.
    /// - `lexeme_of`: per token its lexeme's number, [`NO_LEXEME`] for a kind of fixed text.
    /// - `ctxs`: per token its raw [`Ctx`].
    /// - `origin_values`, `origin_tags`: per token its [`Origin`] ([`Origin::parts`]).
    /// - `joined`: bit `i % 64` of word `i / 64` set when token `i` is joined to the next;
    ///   `ceil(n / 64)` words, bits past the last token clear.
    /// - `lexeme_ends`: per lexeme the end of its bytes in `lexeme_bytes` (lexeme 0 starts
    ///   at 0), non-decreasing (an error token may have empty spelling), the last one
    ///   `lexeme_bytes`' length.
    /// - `lexeme_bytes`: every distinct lexeme's UTF-8, once, in first-seen order.
    /// - `nodes`: the context table, each parent before its children.
    /// - `groups`: the invisible groups (a `macro_rules!` fragment passed on), as token ranges
    ///   sorted by start, an outer group before the groups it holds.
    #[derive(Clone, Copy, Debug)]
    pub(crate) struct TokensRoot: 1 {
        pub(crate) words: Slice<u32>,
        pub(crate) lexeme_of: Slice<u32>,
        pub(crate) ctxs: Slice<u32>,
        pub(crate) origin_values: Slice<u32>,
        pub(crate) origin_tags: Slice<u8>,
        pub(crate) joined: Slice<u64>,
        pub(crate) lexeme_ends: Slice<u32>,
        pub(crate) lexeme_bytes: Slice<u8>,
        pub(crate) nodes: Slice<NodeRow>,
        pub(crate) groups: Slice<TokenRange>,
    }
}

/// The kind of `word` when it is a word [`parser::Tokens::new`] takes and no `EOF`; else what is
/// wrong with it. Its [`parser::JOINT`], [`parser::FRAGMENT`] and syntax-extension bits are
/// kept as the writer made them (blaze-expand's `words_of`): they are the parser's.
pub(crate) fn check_word(word: u32, edition: Edition) -> Result<SyntaxKind, &'static str> {
    let fields = word & !(parser::JOINT | parser::FRAGMENT | EXTENSION_BITS);
    match parser::token_word(fields) {
        Err(parser::WordRefused::Kind) => return Err("a word whose kind is no SyntaxKind"),
        Err(parser::WordRefused::Edition) => return Err("a word whose edition is no Edition"),
        Err(parser::WordRefused::Extensions) => {
            return Err("a word whose syntax extensions are outside their bits");
        }
        Ok(known) if known != fields => return Err("a word with bits set that no field uses"),
        Ok(_) => {}
    }
    let Ok(extensions) = u8::try_from((word & EXTENSION_BITS) >> EXTENSIONS_SHIFT) else {
        return Err("the parser extension field exceeds a byte");
    };
    if parser::Extensions::from_bits(extensions).is_none() {
        return Err("a word marked with syntax extensions that are none");
    }
    let kind = parser::word_kind(word);
    if kind == SyntaxKind::EOF {
        return Err("an EOF word among the tokens");
    }
    // TOMBSTONE and EOF have discriminants 0 and 1. Derive the position of
    // the contextual field from the parser's packing, after checking both kinds.
    const CONTEXTUAL_SHIFT: u32 = parser::word(
        SyntaxKind::TOMBSTONE,
        SyntaxKind::EOF,
        parser::Edition::Edition2015,
    ).trailing_zeros();
    let contextual = parser::word_kind(fields >> CONTEXTUAL_SHIFT);
    let expected = match edition {
        Edition::E2015 => parser::Edition::Edition2015,
        Edition::E2018 => parser::Edition::Edition2018,
        Edition::E2021 => parser::Edition::Edition2021,
        Edition::E2024 => parser::Edition::Edition2024,
    };
    if fields != parser::word(kind, contextual, expected) {
        return Err("the parser word and hygiene context name different editions");
    }
    // Match blaze-expand's words_range. The parser builds composite punctuation
    // from joint single characters and recognizes weak keywords on IDENT only.
    if !matches!(kind, SyntaxKind::IDENT | SyntaxKind::LIFETIME_IDENT | SyntaxKind::ERROR)
        && !kind.is_literal()
        && !kind.is_strict_keyword(expected)
        && !(kind.is_punct() && matches!(kind.fixed_text(), Some(text) if text.len() == 1))
    {
        return Err("a kind that cannot be a single expansion input token");
    }
    if contextual != SyntaxKind::EOF
        && (kind != SyntaxKind::IDENT
            || (contextual != SyntaxKind::IDENT && !contextual.is_contextual_keyword(expected)))
    {
        return Err("an invalid contextual kind for this token and edition");
    }
    Ok(kind)
}

/// Whether a token of `kind` has a lexeme: its text is not fixed by its kind (an identifier, a
/// lifetime, a literal, an error token). A punctuation, a delimiter and a keyword have none.
pub(crate) fn needs_lexeme(kind: SyntaxKind) -> bool {
    kind.fixed_text().is_none()
}

/// The bytes of lexeme `k` of a table cut by `ends`.
pub(crate) fn lexeme_span(ends: &[u32], k: usize) -> Option<core::ops::Range<usize>> {
    let start = match k {
        0 => 0,
        k => at(*ends.get(k - 1)?),
    };
    Some(start..at(*ends.get(k)?))
}

/// `value` as a record's count.
pub(crate) const fn wide(value: usize) -> u64 {
    blaze_own::blaze_int::Cast::<usize, u64>::widen(value)
}

/// Full records must balance. Views may start or end inside a pair. Keep the walk
/// iterative and bound the scratch used even for hostile records.
const NESTING: usize = 1024;

/// The new node itself consumes one mark. The parent and every earlier
/// node have already passed the parent-before-child check, so an ancestor
/// at index i can contribute at most i + 1 further marks to the digest.
pub(crate) fn fits_mark_depth(mut parent: Ctx, earlier: &[NodeRow]) -> bool {
    let mut remaining = NESTING - 1;
    while let Some(index) = parent.node() {
        let i = at(index);
        if i < remaining {
            return true;
        }
        if remaining == 0 {
            return false;
        }
        remaining -= 1;
        let Some(node) = earlier.get(i) else { return false };
        parent = Ctx::from_raw(node.parent);
    }
    true
}

pub(crate) fn check_delimiters(words: &[u32], groups: &[TokenRange]) -> Result<(), (u32, &'static str)> {
    let mut stack = [0u32; NESTING];
    let mut depth = 0;
    let mut next = 0;
    for (i, &word) in words.iter().enumerate() {
        let kind = parser::word_kind(word);
        let Ok(token) = u32::try_from(i) else { return Err((u32::MAX, "too many tokens")) };
        // words_range marks the next emitted word after any invisible opener.
        // Even an empty group marks it, unless the group is at EOF.
        let first = next;
        while matches!(groups.get(next), Some(group) if group.start == token) {
            next += 1;
        }
        if (word & parser::FRAGMENT != 0) != (first != next) {
            return Err((token, "the parser fragment bit disagrees with the invisible groups"));
        }
        if kind.is_l_delimiter() {
            *stack.get_mut(depth).ok_or((token, "delimiter nesting exceeds 1024"))? = token;
            depth += 1;
        } else if kind.is_r_delimiter() {
            if depth == 0 {
                return Err((token, "a closing delimiter without an opener"));
            }
            depth -= 1;
            let open = stack.get(depth).and_then(|&i| words.get(at(i)))
                .ok_or((token, "missing delimiter opener"))?;
            let open = parser::word_kind(*open);
            if !matches!((open, kind),
                (SyntaxKind::L_CURLY, SyntaxKind::R_CURLY)
                | (SyntaxKind::L_BRACK, SyntaxKind::R_BRACK)
                | (SyntaxKind::L_PAREN, SyntaxKind::R_PAREN)
            ) {
                return Err((token, "a mismatched closing delimiter"));
            }
        }
    }
    if let Some(&open) = stack.get(..depth).and_then(|active| active.last()) {
        return Err((open, "an unclosed delimiter"));
    }
    Ok(())
}

/// Visible delimiters already balance. At each invisible close the visible depth
/// must be back at its entry value, and no closer may pop below it in between.
pub(crate) fn check_groups(words: &[u32], groups: &[TokenRange]) -> Result<(), (u32, &'static str)> {
    if groups.is_empty() {
        return Ok(());
    }
    let mut stack = [(0u32, 0u32); NESTING];
    let mut depth = 0usize;
    let mut visible = 0u32;
    let mut next = 0;
    for pos in 0..=words.len() {
        while let Some(&(row, entry)) = stack.get(..depth).and_then(|active| active.last()) {
            let group = groups.get(at(row)).ok_or((row, "missing invisible group"))?;
            if at(group.end) != pos {
                break;
            }
            if visible != entry {
                return Err((row, "an invisible group ends inside a visible delimiter pair"));
            }
            depth -= 1;
        }
        while let Some(group) = groups.get(next) {
            if at(group.start) != pos {
                break;
            }
            let Ok(row) = u32::try_from(next) else { return Err((u32::MAX, "too many groups")) };
            if let Some(&(parent, _)) = stack.get(..depth).and_then(|active| active.last()) {
                let outer = groups.get(at(parent)).ok_or((parent, "missing invisible group"))?;
                if group.end > outer.end {
                    return Err((row, "an invisible group crosses its parent"));
                }
            }
            let slot = stack.get_mut(depth).ok_or((row, "invisible group nesting exceeds 1024"))?;
            if !group.is_empty() {
                *slot = (row, visible);
                depth += 1;
            }
            next += 1;
        }
        if depth == 0 && next == groups.len() {
            break;
        }
        let Some(&word) = words.get(pos) else { break };
        let kind = parser::word_kind(word);
        if kind.is_l_delimiter() {
            visible += 1;
        } else if kind.is_r_delimiter() {
            visible -= 1;
            if let Some(&(row, entry)) = stack.get(..depth).and_then(|active| active.last()) {
                if visible < entry {
                    return Err((row, "an invisible group closes an outer delimiter"));
                }
            }
        }
    }
    Ok(())
}
