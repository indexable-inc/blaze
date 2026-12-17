//! An expansion's tokens as a blaze-tokens record (docs/plan/design/drive.md, D122 "An
//! expansion is its token record"): built from the same stream the item renderer walks today
//! (blaze-scope resolve.rs `render_with`), with no text rendered and nothing lexed again.
//!
//! # A stream token and a record token
//!
//! The record's tokens are the parser's words of the stream, made by the one conversion a
//! stream has ([`crate::parser_words`], `rules::words_of`), each word kept verbatim (its
//! `JOINT`, `FRAGMENT` and extension bits included). So:
//!
//! - a lifetime's `'` and its name are ONE record token: its lexeme `'name`, its context and
//!   edition the name's (as `words_of` reads the name's edition and `body_words` its hygiene),
//!   its origin the `'`'s;
//! - an invisible group's two delimiters make NO record token: the group is a
//!   [`TokensBuilder::group`] over the record tokens between them;
//! - every other stream token is one record token; its lexeme, for a kind with no fixed text
//!   (an identifier, a lifetime, a literal, an error), is the token's own spelling as
//!   [`crate::spell_token`] spells that one token (an identifier with its `r#`, a literal with
//!   its prefix, quotes and suffix; `$crate` as `$crate`, never a crate's name), never a slice
//!   of a rendered text;
//! - `joined` is the stream's spacing of the record token's last stream token being `Joint`:
//!   a punctuation character glued to the next (`>` `>` read as `>>`), the one spacing the
//!   parser reads (its `JOINT` bit). `JointHidden`, an identifier or literal touching the next
//!   token in the text it was lexed from, is a fact of that text's spaces: it is not kept, so
//!   two expansions that differ only in spaces are one record and one digest. A delimiter's
//!   spacing is `Alone`, so a delimiter is never joined.
//!
//! # How origins are counted
//!
//! In RECORD tokens of the source the origin names. `Origin::Input(n)` is record token `n` of
//! the call input's own token record (what [`record_indexes`] of the input gives a stream
//! index), `AttrArgs`, `Def` and `Params` likewise of the attribute's arguments, the
//! definition's body and its parameters. The stream origin [`TokenOrigin`] the expander made
//! counts STREAM tokens; it is mapped through the source's [`record_indexes`], which the
//! writer is given ([`OriginMaps`], [`SourceIndexes::of`]): the stream does not hold its
//! sources. A lifetime's origin is its `'`'s, whose index maps to the lifetime's one record
//! token (its name's maps to the same). `Made` needs no source.

use core::fmt;

use blaze_own::cap::Vec;
use blaze_own::{Alloc, Arena, DropWith};
use crate::atoms::wide;
use crate::GuardedVec;
use crate::guarded::{Guarded, guard};
use crate::literal::Buf;
use blaze_tokens::{BuildError, NewToken, Origin, TokenRange, TokensBuilder};

use crate::{
    body::{emit_words, spell_token},
    call::Call,
    def::MacroDefinition,
    expansion::{Expansion, TokenOrigin},
    tokens::{Delim, Mark, MarkOf, Spacing, TokenKind, TokenStream, index},
};

/// For each source an origin can name, its [`record_indexes`]: entry `n` the record token that
/// stream token `n` is, or is part of; one entry past the last at the stream's length.
#[derive(Clone, Copy, Debug)]
pub struct OriginMaps<'m> {
    /// The call's input ([`Call::input`]).
    pub input: Option<&'m [u32]>,
    /// The attribute's arguments ([`Call::attr_args`]).
    pub attr_args: Option<&'m [u32]>,
    /// The definition's body ([`MacroDefinition::body`]).
    pub body: Option<&'m [u32]>,
    /// The definition's parameters ([`MacroDefinition::params`]).
    pub params: Option<&'m [u32]>,
}

impl OriginMaps<'static> {
    /// No source: for tokens all made by the expansion, or none (a failure's record). A token
    /// that names a source is then refused ([`TokenRecordError::NoSource`]).
    pub const NONE: OriginMaps<'static> =
        OriginMaps { input: None, attr_args: None, body: None, params: None };
}

impl OriginMaps<'_> {
    fn validate(&self, origins: &[TokenOrigin]) -> Result<(), TokenRecordError> {
        for (source, map) in [
            ("input", self.input), ("attribute arguments", self.attr_args),
            ("definition", self.body), ("parameters", self.params),
        ] {
            if let Some(rows) = map {
                if rows.first() != Some(&0) || rows.len().saturating_sub(1) > wide(u32::MAX)
                    || rows.iter().zip(rows.iter().skip(1)).any(|(&a, &b)| b < a || b - a > 1)
                {
                    return Err(TokenRecordError::InvalidMap { source });
                }
            }
        }
        // Projection drops invisible delimiters and the name half of a lifetime.
        // These still name source tokens, even when the map points at the record end.
        for (at, &origin) in origins.iter().enumerate() {
            mapped_origin(origin, self, OriginPosition::Stream(index(at)))?;
        }
        Ok(())
    }
}

/// The [`record_indexes`] of one call's and one definition's sources, in the allocator named.
pub struct SourceIndexes<'a> {
    columns: Guarded<'a, SourceColumns>,
}

#[blaze::linear]
struct SourceColumns {
    input: Vec<u32>,
    attr_args: Vec<u32>,
    body: Vec<u32>,
    params: Vec<u32>,
}

impl DropWith<Alloc<'_>> for SourceColumns {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        let _params = guard(self.params, alloc);
        let _body = guard(self.body, alloc);
        let _attr_args = guard(self.attr_args, alloc);
        let _input = guard(self.input, alloc);
    }
}

impl<'a> SourceIndexes<'a> {
    /// The sources of `call` of `def`: what [`crate::expand`] read the expansion's tokens from.
    pub fn of(def: &MacroDefinition<'_>, call: &Call<'_>, alloc: Alloc<'a>) -> SourceIndexes<'a> {
        with alloc = alloc {
            let mut columns = guard(SourceColumns {
                input: Vec::new(),
                attr_args: Vec::new(),
                body: Vec::new(),
                params: Vec::new(),
            }, alloc);
            emit_indexes(call.input(), &mut columns.0.input);
            if let Some(args) = call.attr_args() {
                emit_indexes(args, &mut columns.0.attr_args);
            }
            emit_indexes(def.body(), &mut columns.0.body);
            if let Some(params) = def.params() {
                emit_indexes(params, &mut columns.0.params);
            }
            SourceIndexes { columns }
        }
    }

    pub fn maps(&self) -> OriginMaps<'_> {
        // emit_words always appends the final count, even for an empty stream.
        // Only absent sources have no rows.
        let columns = &self.columns.0;
        OriginMaps {
            input: Some(columns.input.as_slice()),
            attr_args: (!columns.attr_args.is_empty()).then_some(columns.attr_args.as_slice()),
            body: Some(columns.body.as_slice()),
            params: (!columns.params.is_empty()).then_some(columns.params.as_slice()),
        }
    }
}

/// For each token of `stream`, the record token it is or is part of (a lifetime's `'` and name
/// the same one; an invisible delimiter the record token after it), then the record's token
/// count: the `word_at` of the one conversion ([`crate::parser_words`]).
pub fn record_indexes<'a>(stream: &TokenStream<'_>) -> GuardedVec<'a, u32> using alloc: Alloc<'a> {
    let mut indexes = guard(Vec::new(), alloc);
    emit_indexes(stream, &mut indexes.0);
    GuardedVec::new(indexes)
}

fn emit_indexes(stream: &TokenStream<'_>, indexes: &mut Vec<u32>) using alloc: Alloc<'_> {
    indexes.reserve(stream.len().min(4095) + 1);
    emit_words(stream, |_| {}, |at| indexes.push(at));
}

/// Why an expansion's tokens are not a token record.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TokenRecordError {
    /// A source index map must start at zero and advance by at most one per token.
    InvalidMap { source: &'static str },
    /// blaze-tokens' builder refused a token, context or group.
    Build(BuildError),
    /// Stream token `token` came from `origin`, a source no map was given for.
    NoSource { token: u32, origin: TokenOrigin },
    /// Token `token` came from `origin`, past the source stream or its projected record.
    PastSource { token: u32, origin: TokenOrigin, tokens: u32 },
    /// Stream token `token`: the delimiters do not pair up (`what`).
    Group { token: u32, what: &'static str },
    /// A stream needs exactly one origin per token, including its invisible delimiters.
    OriginCount { tokens: usize, origins: usize },
}

impl From<BuildError> for TokenRecordError {
    fn from(error: BuildError) -> TokenRecordError {
        TokenRecordError::Build(error)
    }
}

impl fmt::Display for TokenRecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            TokenRecordError::InvalidMap { source } => write!(f, "invalid {source} stream-to-record map"),
            TokenRecordError::Build(error) => write!(f, "an expansion's token record: {error}"),
            TokenRecordError::NoSource { token, origin } => write!(
                f,
                "an expansion's token record, token {token}: it came from {origin:?}, a source the writer was not given"
            ),
            TokenRecordError::PastSource { token, origin, tokens } => write!(
                f,
                "an expansion's token record, token {token}: it came from {origin:?}, past the {tokens} tokens of that source"
            ),
            TokenRecordError::Group { token, what } => {
                write!(f, "an expansion's token record, stream token {token}: {what}")
            }
            TokenRecordError::OriginCount { tokens, origins } => write!(
                f,
                "an expansion's token record has {origins} origins for {tokens} stream tokens"
            ),
        }
    }
}

impl core::error::Error for TokenRecordError {}

impl Expansion<'_> {
    /// The expansion's tokens as a blaze-tokens record in `arena` (see the module's doc), its
    /// origins counted in record tokens of the sources `maps` gives. Equal expansions with
    /// equal maps give equal bytes.
    pub fn token_record<'b>(&self, arena: Arena<'b>, maps: &OriginMaps<'_>) -> Result<&'b [u8], TokenRecordError> {
        token_record(arena, &self.tokens, &self.origins, maps)
    }
}

/// `stream`, whose token `i` came from `origins[i]`, as a blaze-tokens record in `arena`.
pub fn token_record<'b>(
    arena: Arena<'b>,
    stream: &TokenStream<'_>,
    origins: &[TokenOrigin],
    maps: &OriginMaps<'_>,
) -> Result<&'b [u8], TokenRecordError> {
    with alloc = arena.alloc() {
        token_record_in(arena, stream, origins, maps)
    }
}

fn token_record_in<'b>(
    arena: Arena<'b>,
    stream: &TokenStream<'_>,
    origins: &[TokenOrigin],
    maps: &OriginMaps<'_>,
) -> Result<&'b [u8], TokenRecordError> using alloc: Alloc<'_> {
    if stream.len() != origins.len() {
        return Err(TokenRecordError::OriginCount { tokens: stream.len(), origins: origins.len() });
    }
    maps.validate(origins)?;
    let parser = crate::body::parser_words(stream, alloc);
    let groups = record_groups(stream, &parser)?;
    let mut out = TokensBuilder::new();
    // Sealing interns equal marks and remaps their users. Both record views
    // therefore share the stream's numbering, including every parent ID.
    for (at, node) in stream.contexts().iter().enumerate() {
        let row = node.record(at).ok_or(BuildError::Parent)?;
        let id = out.context(arena, row.node())?;
        if id.node() != Some(index(at)) {
            return Err(TokenRecordError::Build(BuildError::Parent));
        }
    }
    let mut spelled = Buf::new_in(alloc);
    for (k, range) in parser.source_tokens(stream).enumerate() {
        let invalid = TokenRecordError::Group { token: index(range.start), what: "invalid parser word projection" };
        let word = *parser.words.get(k).ok_or(invalid)?;
        let source = *origins.get(range.start).ok_or(invalid)?;
        let tokens = stream.tokens().get(range).ok_or(invalid)?;
        let token = tokens.last().ok_or(invalid)?;
        let origin = mapped_origin(source, maps, OriginPosition::Record(index(k)))?;
        let ctx = blaze_tokens::Ctx::checked(token.ctx.raw(), stream.contexts().len())
            .ok_or(BuildError::Context { token: index(k) })?;
        out.push(arena, NewToken {
            word,
            lexeme: lexeme(stream, tokens, word, &mut spelled),
            joined: token.kind.spacing() == Spacing::Joint,
            ctx,
            origin,
        })?;
    }
    for group in groups.0.iter() {
        out.group(arena, *group)?;
    }
    let record: &'b [u8] = out.finish(arena)?;
    Ok(record)
}

/// Project the source's actual pairs before erasing invisible delimiters. Looking only at
/// the visible depth of each endpoint would accept groups that close and reopen a sibling.
fn record_groups<'a>(
    stream: &TokenStream<'_>,
    parser: &crate::body::ParserWords<'_>,
) -> Result<Guarded<'a, Vec<TokenRange>>, TokenRecordError> using alloc: Alloc<'a> {
    let mut groups = guard(Vec::new(), alloc);
    let mut invalid = None;
    let bad = stream.check_groups(|open, close| {
        let (Some(token), Some(&start), Some(&end)) = (
            stream.tokens().get(wide(open)),
            parser.word_at.get(wide(open)),
            parser.word_at.get(wide(close)),
        ) else {
            invalid = Some(open);
            return;
        };
        if token.kind == TokenKind::Open(Delim::Invisible) {
            groups.0.push(TokenRange::new(start, end));
        }
    });
    if let Some(token) = invalid {
        return Err(TokenRecordError::Group { token, what: "missing delimiter projection" });
    }
    if let Some(token) = bad {
        return Err(TokenRecordError::Group { token, what: "unpaired or crossing delimiters" });
    }
    groups.0.sort_unstable_by(|a, b| a.start.cmp(&b.start).then(b.end.cmp(&a.end)));
    Ok(groups)
}

fn lexeme<'s>(
    stream: &TokenStream<'_>,
    tokens: &[crate::tokens::Token],
    word: u32,
    spelled: &'s mut Buf<'_>,
) -> Option<&'s str> {
    if parser::word_kind(word).fixed_text().is_some() {
        return None;
    }
    spelled.clear();
    for token in tokens {
        spell_token(stream, token, &mut |piece| spelled.push_str(piece));
    }
    Some(spelled.as_str())
}

/// Both views can be individually well formed and have equal lengths yet describe
/// different expansions. Compare the same projection the writer uses.
pub(crate) fn verify_projection(
    expansion: &Expansion<'_>,
    record: blaze_tokens::Tokens<'_>,
    maps: Option<&OriginMaps<'_>>,
) -> Result<(), crate::record::RecordError> {
    use crate::record::{RecordColumn, RecordError};
    let invalid_projection = |error| {
        let (column, at, what) = match error {
            TokenRecordError::Group { token, what } => (RecordColumn::Tokens, wide(token).saturating_mul(4), what),
            TokenRecordError::NoSource { .. } => (RecordColumn::Origins, 0, "missing source map"),
            TokenRecordError::PastSource { .. } => (RecordColumn::Origins, 0, "origin past source"),
            TokenRecordError::InvalidMap { .. } => (RecordColumn::Origins, 0, "invalid source map"),
            TokenRecordError::OriginCount { .. } => (RecordColumn::Origins, 0, "wrong origin count"),
            TokenRecordError::Build(_) => (RecordColumn::Tokens, 0, "token record build failed"),
        };
        RecordError::Invalid { column, at, what }
    };
    let stream = &expansion.tokens;
    if let Some(maps) = maps {
        maps.validate(&expansion.origins).map_err(invalid_projection)?;
    }
    let alloc = stream.allocator();
    let parser = crate::body::parser_words(stream, alloc);
    let words = parser.words.len().checked_sub(parser::Tokens::PAD).ok_or(RecordError::Invalid {
        column: RecordColumn::Tokens, at: 0, what: "missing parser word padding",
    })?;
    if record.len() != words {
        return Err(RecordError::TokenCount { tokens: index(record.len()), words: index(words) });
    }
    let nodes = record.nodes().map(|node| (node.parent.raw(), node.mark));
    let expected = stream.contexts().iter().map(|node| (node.parent.raw(), record_mark(node.mark)));
    if !nodes.eq(expected) {
        return Err(RecordError::Invalid { column: RecordColumn::Contexts, at: 0, what: "different token record contexts" });
    }
    let groups = with alloc = alloc { record_groups(stream, &parser) };
    let groups = groups.map_err(invalid_projection)?;
    if !record.groups().eq(groups.0.iter().copied()) {
        return Err(RecordError::Invalid { column: RecordColumn::Tokens, at: 0, what: "different invisible groups" });
    }
    let mut spelled = Buf::new_in(alloc);
    // Without the external sources, the observed indexes must still be a
    // restriction of a map starting at zero and advancing by zero or one.
    let mut observed = guard(Vec::<(u64, u32, u32)>::new(), alloc);
    for (k, range) in parser.source_tokens(stream).enumerate() {
        let first = range.start;
        let invalid = || RecordError::Invalid {
            column: RecordColumn::Tokens, at: first.saturating_mul(4), what: "invalid parser word projection",
        };
        let tokens = stream.tokens().get(range).ok_or_else(invalid)?;
        let token = tokens.last().ok_or_else(invalid)?;
        let word = *parser.words.get(k).filter(|_| k < words).ok_or_else(invalid)?;
        let source = *expansion.origins.get(first).ok_or_else(invalid)?;
        let stored = record.origin(k);
        let mut observe = |at: u32, word: u32| {
            // Group by the low three source bits of TokenOrigin::to_word.
            with alloc = alloc { observed.0.push((source.to_word() & 7, at, word)); }
            at < u32::MAX && word <= at
        };
        let agrees = match maps {
            Some(maps) => mapped_origin(source, maps, OriginPosition::Record(index(k))) == Ok(stored),
            None => match source {
                TokenOrigin::Input(at) => matches!(stored, Origin::Input(word) if observe(at, word)),
                TokenOrigin::AttrArgs(at) => matches!(stored, Origin::AttrArgs(word) if observe(at, word)),
                TokenOrigin::Def(at) => matches!(stored, Origin::Def(word) if observe(at, word)),
                TokenOrigin::Params(at) => matches!(stored, Origin::Params(word) if observe(at, word)),
                TokenOrigin::Made(mode) => stored == Origin::Made(mode),
            },
        };
        if record.word(k) != word
            || record.ctx(k).raw() != token.ctx.raw()
            || record.is_joined(k) != (token.kind.spacing() == Spacing::Joint)
            || !agrees
            || record.lexeme(k) != lexeme(stream, tokens, word, &mut spelled)
        {
            return Err(RecordError::Invalid {
                column: RecordColumn::Tokens, at: first.saturating_mul(4), what: "stream token disagrees with token record",
            });
        }
    }
    observed.0.sort_unstable();
    for (&(kind, from, left), &(next, to, right)) in observed.0.iter().zip(observed.0.iter().skip(1)) {
        if kind == next && (right < left || right - left > to - from) {
            return Err(RecordError::Invalid {
                column: RecordColumn::Origins, at: 0, what: "inconsistent source-to-record indexes",
            });
        }
    }
    Ok(())
}

pub(crate) fn record_mark(mark: Mark) -> blaze_tokens::Mark {
    blaze_tokens::Mark {
        of: match mark.of {
            MarkOf::This => blaze_tokens::MarkOf::This,
            MarkOf::Outer(key) => blaze_tokens::MarkOf::Outer(key),
        },
        transparency: mark.transparency,
        edition: mark.edition,
        site: mark.site,
        local_inner: mark.local_inner,
    }
}

enum OriginPosition {
    Stream(u32),
    Record(u32),
}

fn mapped_origin(
    origin: TokenOrigin,
    maps: &OriginMaps<'_>,
    position: OriginPosition,
) -> Result<Origin, TokenRecordError> {
    let (at, map, record): (u32, Option<&[u32]>, fn(u32) -> Origin) = match origin {
        TokenOrigin::Input(at) => (at, maps.input, Origin::Input),
        TokenOrigin::AttrArgs(at) => (at, maps.attr_args, Origin::AttrArgs),
        TokenOrigin::Def(at) => (at, maps.body, Origin::Def),
        TokenOrigin::Params(at) => (at, maps.params, Origin::Params),
        TokenOrigin::Made(transparency) => return Ok(Origin::Made(transparency)),
    };
    let (token, projected) = match position {
        OriginPosition::Stream(token) => (token, false),
        OriginPosition::Record(token) => (token, true),
    };
    let map = map.ok_or(TokenRecordError::NoSource { token, origin })?;
    // One entry per source token, then one for the record's end: an origin names a token.
    let tokens = map.len().saturating_sub(1);
    if let Some((&end, rows)) = map.split_last() {
        if let Some(&word) = rows.get(wide(at)) {
            if !projected || word < end {
                return Ok(record(word));
            }
        }
    }
    Err(TokenRecordError::PastSource { token, origin, tokens: index(tokens) })
}

#[cfg(test)]
#[test]
fn invisible_delimiters_and_lifetime_names_still_need_source_tokens() {
    let alloc = blaze_own::testing::heap().alloc();
    let arena = blaze_own::testing::arena();
    let ctx = crate::Ctx::root(crate::Edition::E2021);
    let mut expansion = Expansion::new_in(alloc);
    crate::ok(expansion.tokens.open(Delim::Invisible, ctx));
    crate::ok(expansion.tokens.punct('\'', Spacing::Joint, ctx));
    crate::ok(expansion.tokens.ident("a", ctx));
    crate::ok(expansion.tokens.close(Delim::Invisible, ctx));
    let made = TokenOrigin::Made(crate::Transparency::Transparent);
    for _ in 0..4 {
        expansion.origins.push(made);
    }
    // The invisible group's end is a valid stream token with no projected word.
    let maps = OriginMaps { input: Some(&[0, 0, 0]), ..OriginMaps::NONE };
    let short = OriginMaps { input: Some(&[0, 0]), ..OriginMaps::NONE };
    for at in [0, 2, 3] {
        expansion.origins[at] = TokenOrigin::Input(1);
        let bytes = crate::ok(expansion.write_record(arena, &maps));
        assert_eq!(crate::ok(Expansion::read_record_with_maps(&bytes, alloc, &maps)), expansion);
        for invalid in [&short, &OriginMaps::NONE] {
            assert!(expansion.write_record(arena, invalid).is_err());
            assert!(Expansion::read_record_with_maps(&bytes, alloc, invalid).is_err());
        }
        expansion.origins[at] = made;
    }
}

#[cfg(test)]
#[test]
fn source_indexes_are_bounded_and_exact_when_mapped() {
    let alloc = blaze_own::testing::heap().alloc();
    let arena = blaze_own::testing::arena();
    let mut expansion = Expansion::new_in(alloc);
    crate::ok(expansion.tokens.ident("x", crate::Ctx::root(crate::Edition::E2021)));
    expansion.origins.push(TokenOrigin::Input(1));
    let plain = OriginMaps { input: Some(&[0, 1, 2]), ..OriginMaps::NONE };
    let joined = OriginMaps { input: Some(&[0, 0, 1]), ..OriginMaps::NONE };
    let bytes = crate::ok(expansion.write_record(arena, &plain));
    assert_eq!(crate::ok(Expansion::read_record_with_maps(&bytes, alloc, &plain)), expansion);
    assert!(Expansion::read_record_with_maps(&bytes, alloc, &joined).is_err());
    let invalid = OriginMaps { input: Some(&[0, 2, 3]), ..OriginMaps::NONE };
    assert!(expansion.write_record(arena, &invalid).is_err());
    let end = OriginMaps { input: Some(&[0, 1, 1]), ..OriginMaps::NONE };
    assert!(expansion.write_record(arena, &end).is_err());
    expansion.origins[0] = TokenOrigin::Input(0);
    let record = crate::ok(crate::expansion_tokens(&bytes));
    assert!(verify_projection(&expansion, record, None).is_err());
}
