//! Lower an expander's parser words directly. Spellings go into ZIR's byte pool
//! for presentation and lexeme access. The parser never lexes that pool.

use blaze_expand::{Delim, Expansion, Fragment, HoleOf, TokenKind, parser_words, spell_token};
use blaze_own::Alloc;
use parser::SyntaxKind as K;

use crate::{
    ByTokens, Edition, Extensions, Hole, Origin, OutlineScratch, ParseError, RangeU32, SideBySide,
    VerificationEnabled, ZirFile, ZirSlab, file_items, lower,
};

/// Item text rendered for name resolution. The presentation can spell a marked `$crate`
/// as `crate`, and can restore doc comments inside generated macro definitions. Its projected
/// rows and diagnostics use these byte coordinates.
pub struct RenderedItems<'r, 's: 'r> {
    pub text: &'r str,
    /// Omitted when the rendering requires the source lexer (for example, restored comments).
    pub columns: Option<&'r file_items::TokenColumns<'r>>,
    /// Each rendered span's start, end and first original stream-token index, in order.
    pub places: &'r [(u32, u32, u32)],
    pub scratch: &'r mut OutlineScratch<'s>,
}

pub enum ExpansionInput<'r, 's: 'r> {
    Fragment(Fragment),
    RenderedItems(RenderedItems<'r, 's>),
}

impl<'r, 's: 'r> From<Fragment> for ExpansionInput<'r, 's> {
    fn from(fragment: Fragment) -> Self { Self::Fragment(fragment) }
}

impl<'r, 's: 'r> From<RenderedItems<'r, 's>> for ExpansionInput<'r, 's> {
    fn from(items: RenderedItems<'r, 's>) -> Self { Self::RenderedItems(items) }
}

impl ZirSlab {
    /// Lower the output of one macro call against the grammar for its fragment.
    /// Origin indexes remain relative to the call's and definition's streams.
    /// The caller supplies the enclosing file's verification mode for all fragments.
    pub fn from_expansion<'r, 's: 'r>(
        expansion: &Expansion<'_>,
        edition: Edition,
        ext: Extensions,
        verification: VerificationEnabled,
        input: impl Into<ExpansionInput<'r, 's>>,
    ) -> Result<Self, ParseError> using alloc: Alloc<'_> {
        let file = lower::fill_file(ZirFile::empty(edition, ext, verification), |file| append_metadata(file, expansion))?;
        let file = match input.into() {
            ExpansionInput::Fragment(fragment) => {
                let file = lower::fill_file(file, |file| append_expansion_tokens(file, expansion))?;
                lower::lower_tokens(file, fragment.entry(), false)?
            }
            ExpansionInput::RenderedItems(items) => parse_rendered_items(file, expansion, items)?,
        };
        Ok(Self { file })
    }
}

fn append_metadata(
    file: &mut ZirFile, expansion: &Expansion<'_>,
) -> Result<(), ParseError> using alloc: Alloc<'_> {
    let stream = &expansion.tokens;
    u32::try_from(stream.len()).map_err(ParseError::size_limit)?;
    if stream.len() != expansion.origins.len() {
        return Err(ParseError::BadExpansion("expansion needs an origin for every stream token"));
    }
    for token in stream.tokens() {
        if let TokenKind::Literal { suffix_len, .. } = token.kind {
            let text = stream.text_of(token);
            let suffix_len = usize::try_from(suffix_len).map_err(ParseError::size_limit)?;
            if text.len().checked_sub(suffix_len).map_or(true, |at| !text.is_char_boundary(at)) {
                return Err(ParseError::BadExpansion("invalid expansion literal suffix"));
            }
        }
        file.token_contexts.try_push(token.ctx.raw()).map_err(ParseError::refused)?;
    }
    for (index, node) in stream.contexts().iter().enumerate() {
        let row = node.record(index).ok_or(ParseError::BadExpansion("invalid expansion context parent"))?;
        file.hygiene.try_push(row).map_err(ParseError::refused)?;
    }
    file.origin_map.try_extend_from_iter(expansion.origins.iter().copied().map(Origin::from_token_origin)).map_err(ParseError::allocation)?;
    Ok(())
}

fn append_expansion_tokens(
    file: &mut ZirFile, expansion: &Expansion<'_>,
) -> Result<(), ParseError> using alloc: Alloc<'_> {
    let stream = &expansion.tokens;
    let tokens = stream.tokens();
    let parser = parser_words(stream, alloc);
    let mut ranges = parser.source_tokens(stream);
    let word_before = |end: usize| {
        let missing = || ParseError::BadExpansion("missing expansion parser word");
        let index = parser.word_at.get(end).and_then(|at| at.checked_sub(1)).ok_or_else(missing)?;
        let index = usize::try_from(index).map_err(ParseError::size_limit)?;
        parser.words.get(index).copied().ok_or_else(missing)
    };
    let invalid_range = || ParseError::BadExpansion("invalid expansion token range");
    let mut previous = None;
    let mut end = 0;
    while let Some(mut range) = ranges.next() {
        let source = tokens.get(range.clone()).ok_or_else(invalid_range)?;
        let first = source.first().ok_or_else(invalid_range)?;
        if previous.is_some_and(|kind| !blaze_expand::glued_in_text(kind, first.kind)) {
            file.strings.try_push(b' ').map_err(ParseError::refused)?;
        }
        let spelling_start = file.strings.len();
        let lo = u32::try_from(spelling_start).map_err(ParseError::size_limit)?;
        let mut word = word_before(range.end)?;
        let paired_root = range.len() == 1 && stream.dollar_crate_len(range.start) == Some(2);
        if paired_root {
            let keyword = ranges.next().filter(|next| next.start == range.end && next.len() == 1)
                .ok_or(ParseError::BadExpansion("missing crate keyword in expansion parser words"))?;
            range.end = keyword.end;
            let edition = crate::parser_edition(stream.edition_of(tokens.get(keyword.start).ok_or_else(invalid_range)?.ctx));
            let fragment = (word | word_before(keyword.end)?) & parser::FRAGMENT;
            word = parser::word(K::IDENT, K::IDENT, edition) | fragment;
            file.strings.try_extend_from_slice(b"$crate").map_err(ParseError::allocation)?;
        } else {
            for token in source {
                let mut written = Ok(());
                spell_token(stream, token, &mut |piece| {
                    if written.is_ok() {
                        written = file.strings.try_extend_from_slice(piece.as_bytes());
                    }
                });
                written.map_err(ParseError::allocation)?;
            }
        }
        let hi = u32::try_from(file.strings.len()).map_err(ParseError::size_limit)?;
        if lo == hi {
            return Err(ParseError::BadExpansion("empty expansion token spelling"));
        }
        let input = RangeU32 {
            start: u32::try_from(range.start).map_err(ParseError::size_limit)?,
            end: u32::try_from(range.end).map_err(ParseError::size_limit)?,
        };
        let mut start = lo;
        if matches!(parser::word_kind(word), K::INT_NUMBER | K::FLOAT_NUMBER)
            && file.strings.get(spelling_start) == Some(&b'-')
        {
            start = lo.checked_add(1).ok_or(ParseError::TooLarge)?;
            if hi <= start {
                return Err(ParseError::BadExpansion("signed expansion literal needs a number"));
            }
            // Proc macros can supply a signed literal as one stream token. The grammar
            // reads the unary minus separately, with the same origin as the number.
            let edition = crate::parser_edition(stream.edition_of(first.ctx));
            let minus = parser::word(K::MINUS, K::EOF, edition) | (word & parser::FRAGMENT);
            file.raw_tokens.try_push(minus).map_err(ParseError::refused)?;
            file.token_ranges.try_push(RangeU32 { start: lo, end: start }).map_err(ParseError::refused)?;
            file.token_inputs.try_push(input).map_err(ParseError::refused)?;
            word &= !parser::FRAGMENT;
        }
        file.raw_tokens.try_push(word).map_err(ParseError::refused)?;
        file.token_ranges.try_push(RangeU32 { start, end: hi }).map_err(ParseError::refused)?;
        file.token_inputs.try_push(input).map_err(ParseError::refused)?;
        previous = Some(tokens.get(range.clone()).and_then(|slice| slice.last()).ok_or_else(invalid_range)?.kind);
        end = range.end;
    }
    if tokens.get(end..).ok_or_else(invalid_range)?.iter().any(|token|
        !matches!(token.kind, TokenKind::Open(Delim::Invisible) | TokenKind::Close(Delim::Invisible)))
    {
        return Err(ParseError::BadExpansion("incomplete expansion parser word"));
    }
    file.source_len = u32::try_from(file.strings.len()).map_err(ParseError::size_limit)?;
    finish_input_map(file, expansion)
}

fn parse_rendered_items(
    #[blaze::consumes] file: ZirFile, expansion: &Expansion<'_>, items: RenderedItems<'_, '_>,
) -> Result<ZirFile, ParseError> using alloc: Alloc<'_> {
    let mut lexed = None;
    let file = lower::fill_file(file, |file| {
        file.rendered_expansion = true;
        file.source_len = u32::try_from(items.text.len()).map_err(ParseError::size_limit)?;
        file.strings.try_extend_from_slice(items.text.as_bytes()).map_err(ParseError::allocation)?;
        lexed = match items.columns {
            Some(columns) => {
                file_items::copy_rendered_tokens(file, items.text, columns, &mut items.scratch.surface)
                    .map_err(|error| {
                        use crate::file_items::TokensRefused;
                        match error {
                            TokensRefused::Allocation(cause) => ParseError::allocation(cause),
                            TokensRefused::TextTooLong { .. } => ParseError::TooLarge,
                            TokensRefused::Empty { .. } => ParseError::BadExpansion("empty rendered token"),
                            TokensRefused::Overlaps { .. } => ParseError::BadExpansion("overlapping rendered tokens"),
                            TokensRefused::Word { .. } => ParseError::BadExpansion("invalid rendered token word"),
                            TokensRefused::NotAToken { .. } => ParseError::BadExpansion("rendered trivia or EOF"),
                            TokensRefused::OutsideText { .. } => ParseError::BadExpansion("rendered token outside text"),
                            TokensRefused::SplitsChar { .. } => ParseError::BadExpansion("rendered token splits character"),
                        }
                    })?;
                None
            }
            None => {
                let lexed = parser::LexedStr::new(file.edition, items.text);
                lower::append_lexed_tokens(file, &lexed)?;
                Some(lexed)
            }
        };
        map_rendered_inputs(file, expansion, items.text, items.places)
    })?;
    lower::lower_tokens_in::<SideBySide, ByTokens>(
        file, parser::TopEntryPoint::SourceFile, true, true, lexed.as_ref(), false, items.scratch,
    )
}

fn map_rendered_inputs(
    file: &mut ZirFile, expansion: &Expansion<'_>, text: &str, places: &[(u32, u32, u32)],
) -> Result<(), ParseError> using alloc: Alloc<'_> {
    let stream = &expansion.tokens;
    let tokens = stream.tokens();
    let index = |value: u32| usize::try_from(value).map_err(ParseError::size_limit);
    let mut previous_end = 0;
    let mut previous_token = None;
    for &(start, end, token) in places {
        if start < previous_end || end <= start || end > file.source_len
            || text.get(index(start)?..index(end)?).is_none()
            || index(token)? >= tokens.len() || previous_token.is_some_and(|at| token <= at)
        {
            return Err(ParseError::BadExpansion("invalid rendered expansion token placement"));
        }
        previous_end = end;
        previous_token = Some(token);
    }

    let mut first = 0;
    let mut joiner = parser::Joiner::new();
    let mut previous_end = 0;
    for (at, range) in file.token_ranges.iter().enumerate() {
        while places.get(first).is_some_and(|&(_, end, _)| end <= range.start) {
            first += 1;
        }
        let Some(&(lo, mut covered, start)) = places.get(first).filter(|&&(start, _, _)| start < range.end) else {
            return Err(ParseError::BadExpansion("rendered expansion word has no stream token"));
        };
        // A word can split a place ($crate) or join adjacent places ('a). Every
        // byte still needs an origin before we apply the last token's context.
        let mut last = first;
        while covered < range.end {
            let Some(&(next, end, _)) = places.get(last + 1) else {
                break;
            };
            if next != covered {
                break;
            }
            covered = end;
            last += 1;
        }
        if lo > range.start || covered < range.end {
            return Err(ParseError::BadExpansion("incomplete rendered expansion word placement"));
        }
        let last_token = places.get(last).ok_or(ParseError::BadExpansion("missing token placement"))?.2;
        let next_token = last_token.checked_add(1).ok_or(ParseError::TooLarge)?;
        // A collapsed dollar/keyword pair has just one place. A caller may also supply
        // separate spans, in which case each parser word keeps its own stream token.
        let folded_root = stream.dollar_crate_len(index(last_token)?) == Some(2)
            && places.get(last + 1).map_or(true, |&(_, _, token)| token != next_token);
        let end = next_token.checked_add(u32::from(folded_root)).ok_or(ParseError::TooLarge)?;
        file.token_inputs.try_push(RangeU32 { start, end }).map_err(ParseError::refused)?;

        // Match ZirView::token_context even for a lifetime or folded `$crate`.
        // Both the renderer and the source lexer can have used the call's edition.
        let token = tokens.get(index(start)?..index(end)?).and_then(|slice| slice.last())
            .ok_or(ParseError::BadExpansion("invalid rendered expansion origin"))?;
        let edition = crate::parser_edition(stream.edition_of(token.ctx));
        let spelling = text.get(range.as_range())
            .ok_or(ParseError::BadExpansion("invalid rendered spelling range"))?;
        let missing_word = || ParseError::BadExpansion("missing rendered expansion word");
        let raw = *file.raw_tokens.get(at).ok_or_else(missing_word)?;
        if !crate::body::valid_word(raw) || parser::word_kind(raw).is_trivia() {
            return Err(ParseError::BadExpansion("invalid rendered expansion word"));
        }
        let word = rendered_word(raw, spelling, edition);
        // IDENT and a strict keyword affect the join to their neighbours differently.
        if previous_end != range.start {
            joiner.gap();
        }
        let joins = joiner.token(parser::word_kind(word), || spelling.ends_with('.'));
        if joins.before {
            *file.raw_tokens.get_mut(..at).and_then(|words| words.last_mut()).ok_or_else(missing_word)? |= parser::JOINT;
        }
        *file.raw_tokens.get_mut(at).ok_or_else(missing_word)? = joins.marked(word);
        previous_end = range.end;
    }
    finish_input_map(file, expansion)
}

fn rendered_word(word: u32, spelling: &str, edition: Edition) -> u32 {
    let word = word & !parser::JOINT;
    let kind = parser::word_kind(word);
    if word == parser::word(kind, K::EOF, edition) || word == parser::word(kind, K::IDENT, edition) {
        return word;
    }
    if kind.is_any_identifier() {
        // The rendered spelling includes any raw identifier prefix.
        if let Some(keyword) = K::from_keyword(spelling, edition) {
            return parser::word(keyword, K::EOF, edition);
        }
        return parser::word(K::IDENT, K::from_contextual_keyword(spelling, edition).unwrap_or(K::IDENT), edition);
    }
    // Decode through the parser so contextual literal kinds survive an edition change.
    let mut padded = [parser::Tokens::EOF_WORD; parser::Tokens::PAD + 1];
    if let Some(first) = padded.first_mut() { *first = word; }
    parser::word(kind, parser::Tokens::new(&padded, false).contextual_kind(0), edition)
}

fn finish_input_map(file: &mut ZirFile, expansion: &Expansion<'_>) -> Result<(), ParseError>
using alloc: Alloc<'_> {
    for hole in expansion.holes.iter() {
        let word = file.token_inputs.partition_point(|range| range.end <= hole.token);
        let invalid = || ParseError::BadExpansion("location hole does not name its placeholder literal");
        let raw = *file.raw_tokens.get(word).ok_or_else(invalid)?;
        let spelling = file.token_ranges.get(word).and_then(|range| file.strings.get(range.as_range()))
            .ok_or_else(invalid)?;
        if !file.token_inputs.get(word).is_some_and(|range| range.start == hole.token && range.len() == 1)
            || !is_location_placeholder(hole.of, raw, spelling)
        {
            return Err(invalid());
        }
        file.holes.try_push(Hole::new(u32::try_from(word).map_err(ParseError::size_limit)?, hole.of)).map_err(ParseError::refused)?;
    }
    // Both token hashing and deferred body lookup consume this ordered, unique map.
    if file.holes.windows(2).any(|pair| matches!(pair, [a, b] if a.token > b.token)) {
        file.holes.sort_unstable_by_key(|hole| hole.token);
    }
    if file.holes.windows(2).any(|pair| matches!(pair, [a, b] if a.token == b.token)) {
        return Err(ParseError::BadExpansion("duplicate location hole for parser token"));
    }
    if file.token_inputs.len() == file.origin_map.len()
        && file.token_inputs.iter().enumerate().all(|(word, range)| {
            usize::try_from(range.start) == Ok(word) && range.len() == 1
        })
    {
        file.token_inputs.clear_and_free();
    }
    Ok(())
}

pub(crate) fn is_location_placeholder(kind: HoleOf, word: u32, text: &[u8]) -> bool {
    if !crate::body::valid_word(word) { return false; }
    match kind {
        HoleOf::Line | HoleOf::Column => parser::word_kind(word) == K::INT_NUMBER && text == b"0u32",
        HoleOf::File | HoleOf::ModulePath => parser::word_kind(word) == K::STRING && text == b"\"\"",
    }
}

// Expansion's constructor is private to blaze-expand. Build its required
// columns directly so the fixtures never need a second set of buffers.
#[cfg(test)]
pub(crate) fn test_expansion<'a>(
    tokens: blaze_expand::TokenStream<'a>,
    origins: impl Iterator<Item = blaze_expand::TokenOrigin>,
    line: Option<u32>,
) -> Expansion<'a> using alloc: Alloc<'a> {
    use blaze_expand::GuardedVec;

    let mut expansion = Expansion {
        tokens,
        origins: GuardedVec::empty(),
        holes: GuardedVec::empty(),
        nested: GuardedVec::empty(),
        reads: blaze_expand::Reads::new_in(alloc),
        diagnostics: GuardedVec::empty(),
        notes: GuardedVec::empty(),
        arm: None,
    };
    for origin in origins {
        expansion.origins.push(origin);
    }
    if let Some(token) = line {
        expansion.holes.push(blaze_expand::Hole { token, of: HoleOf::Line });
    }
    expansion
}

#[cfg(test)]
mod tests {
    use blaze_expand::{Ctx, CtxNode, DefSite, LitKind, Mark, MarkOf, Raw, Spacing, TokenOrigin,
        TokenStream, Transparency};
    use blaze_surface::{ContentId, CrateItemKey, ItemKey};

    use blaze_own::DropWith;
    use super::{
        Delim, Edition, Extensions, Fragment, Hole, HoleOf, K, OutlineScratch, ParseError, RangeU32,
        RenderedItems, TokenKind, ZirSlab, file_items, rendered_word, test_expansion,
    };
    use crate::{VerificationEnabled, ZirInst, ZirTag, ZirView};

    #[test]
    fn rendered_keywords_follow_the_token_edition_and_raw_spelling() {
        let ident = parser::word(K::IDENT, K::IDENT, Edition::Edition2021);
        assert_eq!(rendered_word(ident, "gen", Edition::Edition2024),
            parser::word(K::GEN_KW, K::EOF, Edition::Edition2024));
        assert_eq!(rendered_word(ident, "r#gen", Edition::Edition2024),
            parser::word(K::IDENT, K::IDENT, Edition::Edition2024));
        let dyn_kw = parser::word(K::DYN_KW, K::EOF, Edition::Edition2021);
        assert_eq!(rendered_word(dyn_kw, "dyn", Edition::Edition2015),
            parser::word(K::IDENT, K::DYN_KW, Edition::Edition2015));
    }

    #[test]
    fn rendered_items_read_marked_names_in_the_definition_edition() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut tokens = TokenStream::new_in(alloc);
            let caller = Ctx::root(blaze_expand::Edition::E2024);
            let site = DefSite { krate: CrateItemKey(ContentId([7; 32])), module: None };
            let marked = tokens.context(CtxNode {
                parent: caller,
                mark: Mark { of: MarkOf::This, transparency: Transparency::SemiOpaque,
                    edition: blaze_expand::Edition::E2021, site, local_inner: false },
            }).map_err(|_| "invalid context")?;
            tokens.ident("fn", caller).map_err(|_| "invalid token")?;
            tokens.ident("gen", marked).map_err(|_| "invalid token")?;
            tokens.open(Delim::Paren, caller).map_err(|_| "invalid token")?;
            tokens.close(Delim::Paren, caller).map_err(|_| "invalid token")?;
            tokens.open(Delim::Brace, caller).map_err(|_| "invalid token")?;
            tokens.close(Delim::Brace, caller).map_err(|_| "invalid token")?;
            let text = "fn gen() {}";
            let places = [(0, 2, 0), (3, 6, 1), (6, 7, 2), (7, 8, 3), (9, 10, 4), (10, 11, 5)];
            let origins = places.iter().map(|&(_, _, at)| TokenOrigin::Def(at));
            let expansion = test_expansion(tokens, origins, None);
            let mut columns = file_items::TokenColumns::new();
            let kinds = [K::FN_KW, K::GEN_KW, K::L_PAREN, K::R_PAREN, K::L_CURLY, K::R_CURLY];
            for (&(start, end, _), kind) in places.iter().zip(kinds) {
                let word = parser::word(kind, K::EOF, Edition::Edition2024);
                columns.push(word, start, end).map_err(|_| "invalid token column")?;
            }
            for columns in [None, Some(&columns)] {
                let mut scratch = OutlineScratch::new_in(alloc);
                let slab = crate::scratch::guard(ZirSlab::from_expansion(
                    &expansion, Edition::Edition2024, Extensions::NONE, VerificationEnabled::Disabled,
                    RenderedItems { text, columns, places: &places, scratch: &mut scratch },
                ).map_err(|_| "mixed-edition item")?, alloc);
                let view = slab.view();
                assert!(scratch.copy_surface_outline(alloc).errors().is_empty());
                assert_eq!(view.item_name_text(0), "gen");
                assert_eq!(view.token_context(1).ok_or("missing context")?.raw(), marked.raw());
                assert_eq!(view.raw_tokens[0], parser::word(K::FN_KW, K::EOF, Edition::Edition2024));
                assert_eq!(view.raw_tokens[1], parser::word(K::IDENT, K::IDENT, Edition::Edition2021));
            }
        }
        Ok(())
    }

    #[test]
    fn rendered_identifier_needs_an_origin_for_every_byte() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let text = "fn foo(){}";
            let tokens = blaze_expand::lex(text, blaze_expand::Edition::E2021, alloc)
                .map_err(|_| "lex rendered item")?;
            let expansion = test_expansion(tokens, (0..6).map(TokenOrigin::Def), None);
            for name in [(3, 5, 1), (4, 6, 1)] {
                let places = [(0, 2, 0), name, (6, 7, 2), (7, 8, 3), (8, 9, 4), (9, 10, 5)];
                let mut scratch = OutlineScratch::new_in(alloc);
                match ZirSlab::from_expansion(
                    &expansion, Edition::Edition2021, Extensions::NONE, VerificationEnabled::Disabled,
                    RenderedItems { text, columns: None, places: &places, scratch: &mut scratch },
                ) {
                    Err(ParseError::BadExpansion("incomplete rendered expansion word placement")) => {}
                    Err(_) => return Err("unexpected expansion error"),
                    Ok(slab) => {
                        slab.drop_with(alloc);
                        return Err("accepted a partial identifier placement");
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn direct_parser_folds_a_paired_root_and_splits_a_signed_literal() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let edition = blaze_expand::Edition::E2021;
            let root = Ctx::root(edition);
            let mut tokens = TokenStream::new_in(alloc);
            let site = DefSite { krate: CrateItemKey(ContentId([7; 32])), module: None };
            let marked = tokens.context(CtxNode {
                parent: root,
                mark: Mark { of: MarkOf::This, transparency: Transparency::Opaque, edition, site, local_inner: false },
            }).map_err(|_| "invalid context")?;
            tokens.punct('$', Spacing::JointHidden, root).map_err(|_| "invalid token")?;
            tokens.ident("crate", marked).map_err(|_| "invalid token")?;
            tokens.punct(':', Spacing::Joint, marked).map_err(|_| "invalid token")?;
            tokens.punct(':', Spacing::Alone, marked).map_err(|_| "invalid token")?;
            tokens.ident("call", marked).map_err(|_| "invalid token")?;
            tokens.open(Delim::Paren, marked).map_err(|_| "invalid token")?;
            tokens.literal(LitKind::Integer, "-1i32", 3, marked).map_err(|_| "invalid token")?;
            tokens.close(Delim::Paren, marked).map_err(|_| "invalid token")?;
            let count = u32::try_from(tokens.len()).map_err(|_| "too many tokens")?;
            let origins = (0..count).map(TokenOrigin::Def);
            let expansion = test_expansion(tokens, origins, None);
            let slab = crate::scratch::guard(ZirSlab::from_expansion(
                &expansion, Edition::Edition2021, Extensions::NONE, VerificationEnabled::Enabled, Fragment::Expr,
            ).map_err(|_| "direct expression")?, alloc);
            let bytes = blaze_format::to_bytes(&slab.file, blaze_format::Own(alloc));
            let view = ZirView::read(&bytes).map_err(|_| "direct expression round-trip")?;
            assert_eq!(view.verification, VerificationEnabled::Enabled);
            assert_eq!(view.raw_tokens.len(), expansion.tokens.len());
            assert_eq!(view.raw_token_text(0), "$crate");
            assert_eq!(view.token_input(0), Some(RangeU32 { start: 0, end: 2 }));
            assert_eq!(view.token_context(0).ok_or("missing context")?.raw(), marked.raw());
            assert_eq!(view.raw_token_text(5), "-");
            assert_eq!(view.raw_token_text(6), "1i32");
            assert_eq!(view.token_input(5), Some(RangeU32 { start: 6, end: 7 }));
            assert_eq!(view.token_input(5), view.token_input(6));
            assert!(view.tags.contains(&ZirTag::Unary.byte()));
        }
        Ok(())
    }

    #[test]
    fn rendered_items_map_split_dollar_crate_merged_lifetime_and_hole() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let edition = blaze_expand::Edition::E2021;
            let mut tokens = TokenStream::new_in(alloc);
            let root = Ctx::root(edition);
            let site = DefSite { krate: CrateItemKey(ContentId([7; 32])), module: None };
            let marked = tokens.context(CtxNode {
                parent: root,
                mark: Mark { of: MarkOf::This, transparency: Transparency::Opaque, edition, site, local_inner: true },
            }).map_err(|_| "invalid context")?;
            let mut text = crate::scratch::string(alloc);
            let mut places = crate::scratch::vector::<(u32, u32, u32)>(alloc);
            let mut line = None;
            for (at, piece) in ["macro_rules", "!", "exported", "{", "(", ")", "=", ">", "{",
                "$crate", "(", "'", "a", ",", "0u32", ")", "}", "}"].into_iter().enumerate()
            {
                let at = u32::try_from(at).map_err(|_| "too many tokens")?;
                let spacing = Spacing::Alone;
                let kind = match piece {
                    "{" => TokenKind::Open(Delim::Brace),
                    "}" => TokenKind::Close(Delim::Brace),
                    "(" => TokenKind::Open(Delim::Paren),
                    ")" => TokenKind::Close(Delim::Paren),
                    "0u32" => TokenKind::Literal { kind: LitKind::Integer, suffix_len: 3, spacing },
                    "!" | "=" | ">" | "'" | "," => TokenKind::Punct { char: piece.chars().next().ok_or("missing punctuation")?, spacing },
                    _ => TokenKind::Ident { raw: Raw::No, spacing },
                };
                let spelling = match kind {
                    TokenKind::Ident { .. } | TokenKind::Literal { .. } => piece,
                    TokenKind::Punct { .. } | TokenKind::Open(_) | TokenKind::Close(_) => "",
                };
                if piece != "a" && piece != ">" && !text.is_empty() {
                    text.push(' ');
                }
                let start = u32::try_from(text.len()).map_err(|_| "text too long")?;
                text.push_str(piece);
                places.push((start, u32::try_from(text.len()).map_err(|_| "text too long")?, at));
                tokens.push(kind, spelling, if piece == "$crate" { marked } else { root }).map_err(|_| "invalid token")?;
                if piece == "0u32" {
                    line = Some(at);
                }
            }
            let origins = places.iter().map(|&(_, _, at)| TokenOrigin::Def(at));
            let expansion = test_expansion(tokens, origins, line);
            let mut scratch = OutlineScratch::new_in(alloc);
            let slab = crate::scratch::guard(ZirSlab::from_expansion(
                &expansion, Edition::Edition2021, Extensions::NONE, VerificationEnabled::Disabled,
                RenderedItems { text: &text, columns: None, places: &places, scratch: &mut scratch },
            ).map_err(|_| "rendered item expansion")?, alloc);
            let outline = scratch.copy_surface_outline(alloc);
            assert!(outline.errors().is_empty());
            assert_eq!(outline.items(), file_items::outline(&text, blaze_surface::Edition::E2021, alloc).items());

            let bytes = blaze_format::to_bytes(&slab.file, blaze_format::Own(alloc));
            let view = ZirView::read(&bytes).map_err(|_| "rendered expansion round-trip")?;
            let word = |text| {
                let at = (0..view.raw_tokens.len()).find(|&at| view.raw_token_text(at) == text)
                    .ok_or("missing rendered word")?;
                u32::try_from(at).map_err(|_| "word index overflow")
            };
            let dollar = word("$")?;
            let crate_word = word("crate")?;
            for at in [dollar, crate_word] {
                assert_eq!(view.token_input(at), Some(RangeU32 { start: 9, end: 10 }));
                let node = view.token_context(at).ok_or("missing context")?.node().ok_or("missing mark")?;
                let index = usize::try_from(node).map_err(|_| "mark index overflow")?;
                assert_eq!(view.hygiene.get(index).ok_or("invalid mark")?.node().mark.site, site);
            }
            assert_eq!(view.token_input(word("'a")?), Some(RangeU32 { start: 11, end: 13 }));
            assert_eq!(view.holes, &[Hole::new(word("0u32")?, HoleOf::Line)]);
            assert_eq!(view.origin_map[14].token_origin(), Some(TokenOrigin::Def(14)));
        }
        Ok(())
    }

    #[test]
    fn expansion_keeps_word_edition_context_origin_and_opaque_hole() -> Result<(), &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut tokens = TokenStream::new_in(alloc);
            let edition = blaze_expand::Edition::E2021;
            let root = Ctx::root(edition);
            let site = DefSite {
                krate: CrateItemKey(ContentId([7; 32])),
                module: Some(ItemKey(ContentId([9; 32]))),
            };
            let outer = tokens.context(CtxNode {
                parent: root,
                mark: Mark { of: MarkOf::Outer(ContentId([5; 32])), transparency: Transparency::Opaque,
                    edition, site, local_inner: true },
            }).map_err(|_| "invalid context")?;
            let inner = tokens.context(CtxNode {
                parent: outer,
                mark: Mark { of: MarkOf::This, transparency: Transparency::SemiOpaque,
                    edition, site, local_inner: false },
            }).map_err(|_| "invalid context")?;
            // `gen` is a keyword in the slab's edition, but an identifier in this token's.
            tokens.push(TokenKind::Ident { raw: Raw::No, spacing: Spacing::JointHidden }, "gen", outer).map_err(|_| "invalid token")?;
            tokens.push(TokenKind::Punct { char: '!', spacing: Spacing::Alone }, "", outer).map_err(|_| "invalid token")?;
            tokens.push(TokenKind::Open(Delim::Paren), "", outer).map_err(|_| "invalid token")?;
            tokens.push(TokenKind::Open(Delim::Invisible), "", inner).map_err(|_| "invalid token")?;
            tokens.push(TokenKind::Literal { kind: LitKind::Integer, suffix_len: 3, spacing: Spacing::Alone },
                "0u32", inner).map_err(|_| "invalid integer")?;
            tokens.push(TokenKind::Close(Delim::Invisible), "", inner).map_err(|_| "invalid token")?;
            tokens.push(TokenKind::Punct { char: '\'', spacing: Spacing::Joint }, "", inner).map_err(|_| "invalid token")?;
            tokens.push(TokenKind::Ident { raw: Raw::No, spacing: Spacing::Alone }, "a", outer).map_err(|_| "invalid token")?;
            tokens.push(TokenKind::Close(Delim::Paren), "", outer).map_err(|_| "invalid token")?;
            let mut origins = [TokenOrigin::Def(17); 9];
            origins[3] = TokenOrigin::Params(10);
            origins[4] = TokenOrigin::Made(Transparency::SemiOpaque);
            origins[5] = TokenOrigin::Input(3);
            origins[6] = TokenOrigin::Input(4);
            origins[7] = TokenOrigin::Input(5);
            let expansion = test_expansion(tokens, origins.into_iter(), Some(4));
            let slab = crate::scratch::guard(ZirSlab::from_expansion(
                &expansion, Edition::Edition2024, Extensions::NONE, VerificationEnabled::Disabled, Fragment::Expr,
            ).map_err(|_| "direct expansion")?, alloc);
            let bytes = blaze_format::to_bytes(&slab.file, blaze_format::Own(alloc));
            let view = ZirView::read(&bytes).map_err(|_| "expansion slab round-trip")?;
            assert_eq!(view.raw_tokens.len(), 6);
            assert_eq!(parser::word_kind(view.raw_tokens[0]), parser::SyntaxKind::IDENT);
            assert_ne!(view.raw_tokens[3] & parser::FRAGMENT, 0);
            let at = view.tags.iter().position(|&tag| tag == ZirTag::MacroCall.byte())
                .ok_or("missing macro call")?;
            let call = ZirInst(u32::try_from(at).map_err(|_| "call index overflow")?);
            assert_eq!(view.macro_call(call).ok_or("missing call data")?.hygiene_ctx, 0);
            let origins = view.inst_origins(call);
            assert_eq!(origins[0].token_origin(), Some(TokenOrigin::Def(17)));
            assert_eq!(origins[3].token_origin(), Some(TokenOrigin::Params(10)));
            assert_eq!(origins[4].token_origin(), Some(TokenOrigin::Made(Transparency::SemiOpaque)));
            assert_eq!(origins[5].token_origin(), Some(TokenOrigin::Input(3)));
            assert_eq!(view.token_input(3), Some(RangeU32 { start: 4, end: 5 }));
            assert_eq!(view.token_input(4), Some(RangeU32 { start: 6, end: 8 }));
            assert_eq!(view.raw_token_text(4), "'a");
            assert_eq!(origins[6].token_origin(), Some(TokenOrigin::Input(4)));
            assert_eq!(origins[7].token_origin(), Some(TokenOrigin::Input(5)));
            assert_eq!(view.input_token_context(6).ok_or("missing context")?.node(), Some(1));
            assert_eq!(view.token_context(4).ok_or("missing context")?.node(), Some(0));
            assert_eq!(view.holes, &[Hole::new(3, HoleOf::Line)]);
            assert_eq!(view.raw_token_text(3), "0u32");
            let context = view.token_context(3).ok_or("missing context")?;
            let index = usize::try_from(context.node().ok_or("missing mark")?).map_err(|_| "mark index overflow")?;
            let inner = view.hygiene.get(index).ok_or("invalid mark")?.node();
            let index = usize::try_from(inner.parent.node().ok_or("missing mark")?).map_err(|_| "mark index overflow")?;
            let outer = view.hygiene.get(index).ok_or("invalid mark")?.node();
            assert_eq!(outer.parent.root_edition(), Some(edition));
            assert_eq!(outer.mark.of, blaze_tokens::MarkOf::Outer(ContentId([5; 32])));
            assert_eq!(outer.mark.site, site);
            assert!(outer.mark.local_inner);
        }
        Ok(())
    }
}
