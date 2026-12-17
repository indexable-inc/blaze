//! Source syntax and stable token-place queries shared by ZIR and its consumers.

use blaze_surface::Edition;
use blaze_own::cap::Vec;
use crate::scratch::Guarded;
use parser::{Extensions, SyntaxKind, VerificationEnabled};

pub(crate) fn item_tokens<'t>(
    words: &'t [u32], fragments: bool, extensions: Extensions, scratch: &'t mut Guarded<'_, Vec<u32>>,
) -> parser::Tokens<'t> {
    metatype_tokens(parser::Tokens::new(words, fragments), words, fragments, extensions, false, scratch)
}

/// The Rust grammar accepts a path, but reserves the spelling `type` for
/// declarations. Give it an identifier only in metatype positions. Keep the
/// original words for macro input, diagnostics, spans and token fingerprints.
/// The parser's scratch input is populated only on the first substitution.
pub(crate) fn metatype_tokens<'t>(
    tokens: parser::Tokens<'t>,
    words: &[u32],
    fragments: bool,
    extensions: Extensions,
    in_comptime: bool,
    scratch: &'t mut Guarded<'_, Vec<u32>>,
) -> parser::Tokens<'t> {
    use SyntaxKind::{
        ASYNC_KW, BANG, BREAK_KW, COLON, COMMA, COMPTIME_KW, CONST_KW, ELSE_KW, EOF, EQ,
        EXTERN_KW, FAT_ARROW, FN_KW, GEN_KW, IDENT, LAZY_BODY, L_BRACK, L_CURLY, L_PAREN,
        MACRO_RULES_KW, MINUS, MOVE_KW, MUT_KW, PIPE, POUND, REF_KW, RETURN_KW, R_ANGLE,
        R_BRACK, R_CURLY, R_PAREN, SEMICOLON, STATIC_KW, STRING, TYPE_KW, UNDERSCORE, YIELD_KW,
    };
    scratch.clear();
    let mut scope: Option<(usize, bool)> = None;
    let mut closure_params: Option<usize> = None;
    let mut pointer_params = None;
    let mut depth = 0usize;
    let mut opaque = 0usize;
    let mut prev = EOF;
    // A Rust crate may opt into individual extensions such as uniq. Only the
    // full Blaze set enables unqualified metatypes, including on expansion words.
    let blaze_marks = u32::from(Extensions::ALL_BLAZE.bits()) << (parser::FRAGMENT.trailing_zeros() + 1);
    // Every caller supplies the same words as the parser view, with optional EOF padding.
    let words = words.split_at(words.len().min(tokens.len())).0;
    for (i, &word) in words.iter().enumerate() {
        let kind = tokens.kind(i);
        if kind == L_CURLY && tokens.contextual_kind(i) == LAZY_BODY {
            // The outline lexer includes the matching close in this token.
            if opaque == 0 && scope.is_some_and(|(base, _)| base == depth) {
                scope = None;
            }
        } else if matches!(kind, L_PAREN | L_BRACK | L_CURLY)
            && (opaque != 0 || prev == POUND
                // A never return type and unary negation also end in a bang.
                || (prev == BANG && i >= 2 && matches!(tokens.kind(i - 2), IDENT | POUND))
                || (prev == IDENT && i >= 3 && tokens.kind(i - 2) == BANG
                    && tokens.contextual_kind(i - 3) == MACRO_RULES_KW))
        {
            opaque += 1;
        } else if opaque != 0 {
            if matches!(kind, R_PAREN | R_BRACK | R_CURLY) {
                opaque -= 1;
            }
        } else if kind == PIPE {
            // The lexer splits `=>`. A bare `>` can end a type before a union separator.
            let prev = if prev == R_ANGLE && i >= 2 && tokens.kind(i - 2) == EQ && tokens.is_joint(i - 2) {
                FAT_ARROW
            } else {
                prev
            };
            if closure_params == Some(depth) {
                closure_params = None;
            } else if closure_params.is_none() && matches!(prev,
                EOF | L_PAREN | L_BRACK | L_CURLY | COMMA | SEMICOLON | COLON | EQ | FAT_ARROW
                | MOVE_KW | ASYNC_KW | STATIC_KW | GEN_KW | CONST_KW | RETURN_KW | YIELD_KW
                | BREAK_KW | ELSE_KW)
            {
                closure_params = Some(depth);
            }
        } else if matches!(kind, L_PAREN | L_BRACK | L_CURLY) {
            depth += 1;
            // The grammar handles metatypes in type position. Qualifiers in
            // a pointer's parameter list cannot enable values in the caller.
            if pointer_params.is_none() && kind == L_PAREN && prev == FN_KW {
                pointer_params = Some(depth);
            }
        } else if matches!(kind, R_PAREN | R_BRACK | R_CURLY) {
            if pointer_params == Some(depth) {
                pointer_params = None;
            }
            depth = depth.saturating_sub(1);
            if closure_params.is_some_and(|d| depth < d) {
                closure_params = None;
            }
            // A braced const argument in the header is followed by ',' or '>'.
            if kind == R_CURLY && scope.is_some_and(|(base, _)| depth <= base)
                && !matches!(tokens.kind(i + 1), COMMA | R_ANGLE)
            {
                scope = None;
            } else if let Some((base, widen_paren)) = scope && depth < base {
                // Only a function parameter can cross its closing parenthesis, once.
                scope = (kind == R_PAREN && widen_paren).then_some((depth, false));
            }
        } else if kind == SEMICOLON {
            if closure_params == Some(depth) {
                closure_params = None;
            }
            if scope.is_some_and(|(base, _)| base == depth) {
                scope = None;
            }
        } else if scope.is_none() && pointer_params.is_none()
            && kind == IDENT && tokens.contextual_kind(i) == COMPTIME_KW
            // A comptime parameter can discard its argument or bind by
            // reference. It still enables metatype values in the body.
            && {
                let keyword = tokens.kind(i + 1);
                matches!(keyword, FN_KW | IDENT | MUT_KW | REF_KW | UNDERSCORE)
                    || parser::FnQualifier::from_kind(keyword).is_some()
            }
        {
            // An explicitly qualified item can also be parsed in isolation, without
            // the enclosing crate's extension set. Do not affect the following item.
            // A function pointer such as `f: comptime unsafe extern "C" fn()`
            // qualifies that type, not the surrounding function's body.
            let mut at = i + 1;
            while at < words.len() {
                let keyword = if tokens.kind(at) == IDENT { tokens.contextual_kind(at) } else { tokens.kind(at) };
                if parser::FnQualifier::from_kind(keyword).is_none() {
                    break;
                }
                at += 1;
                if keyword == EXTERN_KW && tokens.kind(at) == STRING {
                    at += 1;
                }
            }
            let is_fn = tokens.kind(at) == FN_KW;
            if !is_fn || tokens.kind(at + 1) != L_PAREN {
                let widen_paren = !is_fn && depth > 0 && closure_params != Some(depth);
                scope = Some((depth, widen_paren));
            }
        } else if kind == TYPE_KW && (in_comptime || scope.is_some()
            || extensions == Extensions::ALL_BLAZE || word & blaze_marks == blaze_marks)
        {
            let next = tokens.kind(i + 1);
            // Leave `type Name = ...`, `type const ...` and associated types alone.
            let annotation = prev == COLON
                || (prev == R_ANGLE && i >= 2 && tokens.kind(i - 2) == MINUS);
            let value = matches!(next, COMMA | R_PAREN | R_BRACK | R_CURLY | SEMICOLON)
                || (next == COLON && tokens.kind(i + 2) == COLON);
            if !matches!(next, IDENT | CONST_KW) && (annotation || value) {
                if scratch.is_empty() {
                    // Token records omit the parser padding from their public word slice.
                    with alloc = scratch.alloc() {
                        scratch.reserve(words.len() + parser::Tokens::PAD);
                        scratch.extend_from_slice(words);
                        scratch.extend_from_slice(&[parser::Tokens::EOF_WORD; parser::Tokens::PAD]);
                    }
                }
                let (_, contextual, edition, _, _) = tokens.token(i);
                // Change just the two kinds, retaining jointness, fragment and extension marks.
                if let Some(slot) = scratch.get_mut(i) {
                    *slot ^= parser::word(TYPE_KW, contextual, edition) ^ parser::word(IDENT, IDENT, edition);
                }
            }
        }
        prev = kind;
    }
    if scratch.is_empty() {
        tokens.with_extensions(extensions)
    } else {
        parser::Tokens::new(scratch.as_slice(), fragments).with_extensions(extensions)
    }
}

/// Convert a ZIR offset to a slice index without wrapping on narrower targets.
pub(crate) fn wide(at: u32) -> usize {
    usize::try_from(at).unwrap_or(usize::MAX)
}

/// Scans leading inner attributes (`#![blaze::uniq]`, `#![blaze::records]`,
/// `#![blaze::error_unions]`, `#![blaze::compute]`, `#![blaze::numeric]`,
/// `#![blaze::schedule]`, and `#![blaze::edition = "2027"]`) at the top of `text` before the
/// first item, returning the combined [`Extensions`] set with zero allocations.
pub fn detect_blaze_extensions(text: &str) -> Extensions {
    syntax_settings(text).0
}

/// Parse-wide verification syntax is independent of token-local extension bits.
pub fn detect_verification_enabled(text: &str) -> VerificationEnabled {
    syntax_settings(text).1
}

/// The file scanner and syntax detection must agree about where Rust tokens can begin.
pub(super) fn after_shebang(text: &str) -> &str {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind as K, tokenize};

    let source = text.strip_prefix('\u{FEFF}').unwrap_or(text);
    // A script's shebang is absent when the first non-trivia token after #! is [.
    if let Some(tail) = source.strip_prefix("#!") {
        if !tail.starts_with('[') {
            let first = tokenize(tail, FrontmatterAllowed::No, Cpu::BASELINE).find(|t| !matches!(
                t.kind, K::Whitespace | K::LineComment { doc_style: None }
                    | K::BlockComment { doc_style: None, .. }
            ));
            if !first.is_some_and(|t| t.kind == K::OpenBracket) {
                return tail.split_once('\n').map_or("", |(_, rest)| rest);
            }
        }
    }
    source
}

/// Read both file-level settings together for callers caching crate syntax.
pub fn syntax_settings(text: &str) -> (Extensions, VerificationEnabled) {
    use blaze_lex::{Cpu, DocStyle, FrontmatterAllowed, LiteralKind, TokenKind as K, tokenize};

    let mut verification = VerificationEnabled::Disabled;
    let mut ext = Extensions::NONE;
    if u32::try_from(text.len()).is_err() { return (ext, verification); }
    let source = after_shebang(text);
    // The usual item slice starts directly with a declaration.
    if !matches!(source.trim_start().as_bytes().first(), Some(b'#' | b'/' | b'-')) {
        return (ext, verification);
    }

    // Brackets inside strings and commas inside comments do not delimit attributes
    // or features. Read just the leading tokens, without materializing a token list.
    let mut offset = 0usize;
    let mut words = tokenize(source, FrontmatterAllowed::Yes, Cpu::BASELINE).filter_map(|token| {
        let start = offset;
        offset = offset.checked_add(wide(token.len))?;
        if matches!(
            token.kind,
            K::Whitespace
                | K::Frontmatter { .. }
                | K::LineComment { doc_style: None | Some(DocStyle::Inner) }
                | K::BlockComment { doc_style: None | Some(DocStyle::Inner), .. }
        ) {
            None
        } else {
            Some((token.kind, source.get(start..offset)?))
        }
    });
    while matches!(words.next(), Some((K::Pound, _)))
        && matches!(words.next(), Some((K::Bang, _)))
        && matches!(words.next(), Some((K::OpenBracket, _)))
    {
        let mut depth = 1usize;
        let mut attr = words.by_ref().take_while(|(kind, _)| {
            if *kind == K::OpenBracket {
                depth = depth.saturating_add(1);
            } else if *kind == K::CloseBracket {
                depth = depth.saturating_sub(1);
            }
            depth != 0
        }).fuse();
        let mut enable = false;
        let mut extension = Extensions::NONE;
        if let Some((K::Ident, name)) = attr.next() {
            if name == "feature" && matches!(attr.next(), Some((K::OpenParen, _))) {
                let mut found = false;
                while let Some((kind, feature)) = attr.next() {
                    if kind != K::Ident {
                        enable = found && kind == K::CloseParen;
                        break;
                    }
                    found |= feature == "blaze_verify";
                    let sep = attr.next().map(|(kind, _)| kind);
                    if sep != Some(K::Comma) {
                        enable = found && sep == Some(K::CloseParen);
                        break;
                    }
                }
            } else if name == "blaze"
                && matches!(attr.next(), Some((K::Colon, _)))
                && matches!(attr.next(), Some((K::Colon, _)))
            {
                let setting = attr.next().filter(|(kind, _)| *kind == K::Ident).map(|(_, name)| name);
                if setting == Some("edition") && matches!(attr.next(), Some((K::Eq, _))) {
                    if let Some((K::Literal { kind: LiteralKind::Str { terminated: true }, .. }, rhs)) = attr.next()
                    {
                        if let Some(ed) = rhs.strip_prefix('"')
                            .and_then(|s| s.strip_suffix('"'))
                            .and_then(parser::BlazeEdition::from_version)
                        {
                            extension = ed.default_extensions();
                            enable = true;
                        }
                    }
                } else {
                    extension = match setting {
                        Some("uniq") => Extensions::UNIQ,
                        Some("records") => Extensions::RECORDS,
                        Some("error_unions") => Extensions::ERROR_UNIONS,
                        Some("compute") => Extensions::COMPUTE,
                        Some("numeric") => Extensions::NUMERIC,
                        Some("schedule") => Extensions::SCHEDULE,
                        Some("enum_literals") => Extensions::ENUM_LITERALS,
                        Some(_) | None => Extensions::NONE,
                    };
                }
            }
        }
        if attr.count() == 0 && depth == 0 {
            ext = ext.with(extension);
            if enable {
                verification = VerificationEnabled::Enabled;
            }
        }
    }
    (ext, verification)
}

/// Where a range of an item's text is as its tokens count it (`parser::token_key::TokenPlace`):
/// `range` of `item`, the item's text from its first token, read in `edition`. What a record
/// keyed by the item's tokens holds in place of bytes (rule 71): the key stands across a trivia
/// edit, and so does this place, where a byte range would point at stale text. Refused, never
/// clamped (rule 3): a range that starts or ends in trivia, or cuts a token it does not lie in.
pub fn token_place(
    item: &str,
    edition: Edition,
    range: core::ops::Range<usize>,
) -> Result<parser::token_key::TokenPlace, parser::token_key::PlaceError> {
    parser::token_key::TokenPlace::from_bytes(item, parser_edition(edition), range)
}

/// The bytes of `item` (an item's text today, from its first token, in `edition`) that `place`
/// ([`token_place`]) covers: where a finding stored as tokens is printed.
pub fn place_bytes(
    place: parser::token_key::TokenPlace,
    item: &str,
    edition: Edition,
) -> Result<core::ops::Range<usize>, parser::token_key::PlaceError> {
    place.to_bytes(item, parser_edition(edition))
}

/// Literal forms recognized at token boundaries and inside skipped bodies.
pub const fn skip_options(edition: Edition) -> blaze_lex::SkipOptions {
    use blaze_lex::SkipOptions;
    match edition {
        Edition::E2015 | Edition::E2018 => SkipOptions::RUST_2015,
        Edition::E2021 => SkipOptions::RUST_2021,
        Edition::E2024 => SkipOptions::CURRENT,
    }
}

/// The edition as one byte of a hash, by name, so a reordering of `Edition` changes no hash.
pub(crate) fn edition_byte(edition: parser::Edition) -> u8 {
    match edition {
        parser::Edition::Edition2015 => 0,
        parser::Edition::Edition2018 => 1,
        parser::Edition::Edition2021 => 2,
        parser::Edition::Edition2024 => 3,
    }
}

/// The schema's edition as the parser's.
pub fn parser_edition(edition: Edition) -> parser::Edition {
    match edition {
        Edition::E2015 => parser::Edition::Edition2015,
        Edition::E2018 => parser::Edition::Edition2018,
        Edition::E2021 => parser::Edition::Edition2021,
        Edition::E2024 => parser::Edition::Edition2024,
    }
}

/// The parser's `SyntaxKind` of an [`ItemDetail::Unhandled`](blaze_surface::ItemDetail::Unhandled)
/// entry, whose number is this crate's parser's. Unknown discriminants denote a syntax error.
pub fn syntax_kind(syntax: u16) -> SyntaxKind {
    if syntax >= u16::from(SyntaxKind::__LAST) { return SyntaxKind::ERROR; }
    SyntaxKind::from(syntax)
}

#[cfg(test)]
mod tests {
    use super::{Extensions, syntax_settings};
    use parser::VerificationEnabled::{Disabled, Enabled};

    #[test]
    fn comptime_patterns_enable_metatype_values_in_eager_and_deferred_bodies() -> Result<(), &'static str> {
        use crate::{ItemIdx, ZirFile, lower_file, scratch::guard};
        let alloc = blaze_own::testing::heap().alloc();
        for source in [
            "fn discard(comptime _: u8) -> type { type }",
            "fn borrow(comptime ref x: u8) -> type { type }",
            "fn f(comptime x: u32) { let _ = type::make(); }",
            "fn f(a: u8, comptime x: u32) { let _ = type::make(); }",
            "fn f() { let _ = |comptime x: u32| type::make(); }",
            "comptime ghost fn hidden() -> type { type }",
            "comptime spec fn model() -> type { type }",
            "comptime fn generic<T = u8>(x: T) -> type where T: Copy { type }",
        ] {
            with alloc = alloc {
                let eager = guard(ZirFile::parse(source).map_err(|_| "parse comptime function")?, alloc);
                assert_eq!(eager.item_count(), 1, "{source}");
                let outline = guard(lower_file(source.as_bytes(), parser::Edition::CURRENT, Extensions::NONE)
                    .map_err(|_| "outline comptime function")?, alloc);
                let body = guard(outline.lower_body(ItemIdx(0)).map_err(|_| "parse deferred body")?, alloc);
                assert!(!body.view().tags.is_empty(), "{source}");
            }
        }
        Ok(())
    }

    #[test]
    fn error_unions_preserve_comptime_parameter_scope() -> Result<(), &'static str> {
        use crate::{ItemIdx, lower, lower_file, scratch::guard};
        let alloc = blaze_own::testing::heap().alloc();
        for source in [
            "fn f(a: A | B, comptime x: u32) { let _ = type::make(); }",
            "fn f(a: (A) | B, comptime x: u32) { let _ = type::make(); }",
            "fn f(a: Foo<A> | B, comptime x: u32) { let _ = type::make(); }",
        ] {
            with alloc = alloc {
                let eager = guard(lower::parse(source, parser::Edition::CURRENT, Extensions::ERROR_UNIONS, Disabled, false)
                    .map_err(|_| "parse function with error union")?, alloc);
                assert_eq!(eager.item_count(), 1, "{source}");
                let outline = guard(lower_file(source.as_bytes(), parser::Edition::CURRENT, Extensions::ERROR_UNIONS)
                    .map_err(|_| "outline function with error union")?, alloc);
                let body = guard(outline.lower_body(ItemIdx(0)).map_err(|_| "parse deferred body")?, alloc);
                assert!(!body.view().tags.is_empty(), "{source}");
            }
        }
        Ok(())
    }

    #[test]
    fn comptime_closure_parameters_do_not_qualify_the_enclosing_body() -> Result<(), &'static str> {
        use crate::{ItemIdx, ParseError, ZirFile, lower_file, scratch::guard};
        let alloc = blaze_own::testing::heap().alloc();
        for source in [
            "fn f(_: [u8; (|comptime x: u32| x)(1)]) { let _ = type::make(); }",
            "fn f(_: [u8; (move |comptime x: u32| x)(1)]) { let _ = type::make(); }",
            "fn f(_: [u8; (|a: u8, comptime x: u32| x)(0, 1)]) { let _ = type::make(); }",
            "fn f(_: [u8; { let _ = |comptime x: u32| x; 1 }]) { let _ = type::make(); }",
        ] {
            with alloc = alloc {
                let eager = guard(ZirFile::parse(source), alloc);
                assert!(matches!(&*eager, Err(ParseError::Syntax { .. })), "{source}");
                let outline = guard(lower_file(source.as_bytes(), parser::Edition::CURRENT, Extensions::NONE)
                    .map_err(|_| "outline function with closure in array length")?, alloc);
                let body = guard(outline.lower_body(ItemIdx(0)), alloc);
                assert!(matches!(&*body, Err(ParseError::Syntax { .. })), "{source}");
            }
        }
        Ok(())
    }

    #[test]
    fn missing_comptime_return_type_preserves_next_alias() -> Result<(), &'static str> {
        use crate::{ZirFile, ParseError, lower_file, scratch::guard};
        let alloc = blaze_own::testing::heap().alloc();
        for source in [
            "comptime fn broken() -> ; type Next = u8;",
            "comptime fn broken() -> type Next = u8;",
        ] {
            with alloc = alloc {
                let eager = guard(ZirFile::parse(source), alloc);
                assert!(matches!(&*eager, Err(ParseError::Syntax { .. })), "{source}");
                let outline = guard(lower_file(source.as_bytes(), parser::Edition::CURRENT, Extensions::NONE)
                    .map_err(|_| "recover after missing return type")?, alloc);
                assert_eq!(outline.item_name_text(1), "Next", "{source}");
            }
        }
        Ok(())
    }

    #[test]
    fn only_bracket_tokens_delimit_inner_attributes() {
        for (source, expected) in [
            ("#![doc = \"]\"]\n#![blaze::uniq]", Extensions::UNIQ),
            ("#![doc = \"[\"]\n#![blaze::records]", Extensions::RECORDS),
            ("#![doc = r#\"]\"#]\n#![blaze::compute]", Extensions::COMPUTE),
            ("#![cfg_attr(a, doc = \"]\")]\n#![blaze::error_unions]", Extensions::ERROR_UNIONS),
            ("#![attr([']', '['])]\n#![blaze::numeric]", Extensions::NUMERIC),
            ("#[doc = \"]\"]\n#![blaze::uniq]\n#![feature(blaze_verify)]", Extensions::NONE),
            ("/// outer doc\n#![blaze::uniq]\n#![feature(blaze_verify)]", Extensions::NONE),
            ("//! inner doc\n#![blaze::uniq]", Extensions::UNIQ),
        ] {
            assert_eq!(syntax_settings(source), (expected, Disabled), "{source}");
        }
    }

    #[test]
    fn verification_after_doc_with_closing_bracket() {
        assert_eq!(
            syntax_settings("#![doc = \"]\"]\n#![blaze::edition = \"2027\"]"),
            (Extensions::BLAZE_2027, Enabled),
        );
        assert_eq!(
            syntax_settings("#![doc = \"]\"]\n#![feature(blaze_verify)]"),
            (Extensions::NONE, Enabled),
        );
        assert_eq!(
            syntax_settings("#![feature(\"]\", blaze_verify)]"),
            (Extensions::NONE, Disabled),
        );
    }
}
