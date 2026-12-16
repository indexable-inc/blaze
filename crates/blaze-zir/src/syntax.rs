//! Source syntax and stable token-place queries shared by ZIR and its consumers.

use blaze_surface::Edition;
use parser::{Extensions, SyntaxKind, VerificationEnabled};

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

/// Read both file-level settings together for callers caching crate syntax.
pub fn syntax_settings(text: &str) -> (Extensions, VerificationEnabled) {
    use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};

    let mut verification = VerificationEnabled::Disabled;
    let mut ext = Extensions::NONE;
    let mut source = text.strip_prefix('\u{FEFF}').unwrap_or(text);
    // The usual item slice starts directly with a declaration.
    if !matches!(source.trim_start().as_bytes().first(), Some(b'#' | b'/' | b'-')) {
        return (ext, verification);
    }
    // A script's shebang is absent when the first non-trivia token after #! is [.
    if let Some(tail) = source.strip_prefix("#!") {
        if !tail.starts_with('[') {
            let first = tokenize(tail, FrontmatterAllowed::No, Cpu::BASELINE).find(|t| !matches!(
                t.kind, TokenKind::Whitespace | TokenKind::LineComment { doc_style: None }
                    | TokenKind::BlockComment { doc_style: None, .. }
            ));
            if !first.is_some_and(|t| t.kind == TokenKind::OpenBracket) {
                source = tail.split_once('\n').map_or("", |(_, rest)| rest);
            }
        }
    }

    // Brackets inside strings and commas inside comments do not delimit attributes
    // or features. Read just the leading tokens, without materializing a token list.
    let mut offset = 0usize;
    let mut words = tokenize(source, FrontmatterAllowed::Yes, Cpu::BASELINE).filter_map(|token| {
        let start = offset;
        offset += token.len as usize;
        if matches!(token.kind, TokenKind::Whitespace | TokenKind::Frontmatter { .. }
            | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. })
        {
            None
        } else {
            Some(&source[start..offset])
        }
    });
    while words.next() == Some("#") && words.next() == Some("!") && words.next() == Some("[") {
        let mut depth = 1usize;
        let mut attr = words.by_ref().take_while(|word| {
            if *word == "[" {
                depth += 1;
            } else if *word == "]" {
                depth -= 1;
            }
            depth != 0
        }).fuse();
        let mut enable = false;
        let mut extension = Extensions::NONE;
        if let Some(name) = attr.next() {
            if name == "feature" && attr.next() == Some("(") {
                let mut found = false;
                while let Some(feature) = attr.next() {
                    if feature == ")" {
                        enable = found && attr.next().is_none();
                        break;
                    }
                    found |= feature == "blaze_verify";
                    let sep = attr.next();
                    if sep != Some(",") {
                        enable = found && sep == Some(")") && attr.next().is_none();
                        break;
                    }
                }
            } else if name == "blaze" && attr.next() == Some(":") && attr.next() == Some(":") {
                let setting = attr.next();
                if setting == Some("edition") && attr.next() == Some("=") {
                    if let Some(ed) = attr.next()
                        .and_then(|rhs| rhs.strip_prefix('"'))
                        .and_then(|s| s.strip_suffix('"'))
                        .and_then(parser::BlazeEdition::from_version)
                    {
                        extension = ed.default_extensions();
                        enable = true;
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
/// entry, whose number is this crate's parser's. Panics past the parser's last kind, which no
/// outline of this crate holds.
pub fn syntax_kind(syntax: u16) -> SyntaxKind {
    SyntaxKind::from(syntax)
}
