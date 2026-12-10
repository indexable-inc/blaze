//! Source syntax and stable token-place queries shared by ZIR and its consumers.

use blaze_surface::Edition;
use parser::{Extensions, SyntaxKind};

/// Scans leading inner attributes (`#![blaze::uniq]`, `#![blaze::records]`,
/// `#![blaze::error_unions]`, `#![blaze::compute]`, `#![blaze::numeric]`,
/// `#![blaze::schedule]`, and `#![blaze::edition = "2027"]`) at the top of `text` before the
/// first item, returning the combined [`Extensions`] set with zero allocations.
pub fn detect_blaze_extensions(text: &str) -> Extensions {
    let mut rest = text.strip_prefix('\u{FEFF}').unwrap_or(text);
    let mut ext = Extensions::NONE;
    loop {
        // Skip whitespace and comments (`//...`, nested `/*...*/`) using slice prefix stripping
        // (no manual byte indices or hardcoded token lengths).
        loop {
            rest = rest.trim_ascii_start();
            if let Some(after) = rest.strip_prefix("//") {
                rest = match after.split_once('\n') {
                    Some((_, tail)) => tail,
                    None => "",
                };
            } else if let Some(mut after) = rest.strip_prefix("/*") {
                let mut depth = 1usize;
                while depth > 0 && !after.is_empty() {
                    if let Some(tail) = after.strip_prefix("/*") {
                        depth += 1;
                        after = tail;
                    } else if let Some(tail) = after.strip_prefix("*/") {
                        depth -= 1;
                        after = tail;
                    } else {
                        let step = after.chars().next().map_or(1, char::len_utf8);
                        after = after.get(step..).unwrap_or("");
                    }
                }
                rest = after;
            } else {
                break;
            }
        }
        // Only leading `#![...]` inner attributes can enable crate/file extensions.
        let Some(after) = rest.strip_prefix("#![") else {
            break;
        };
        let mut depth = 1usize;
        let mut inner_len = None;
        for (idx, ch) in after.char_indices() {
            match ch {
                '[' => depth += 1,
                ']' => {
                    depth -= 1;
                    if depth == 0 {
                        inner_len = Some(idx);
                        break;
                    }
                }
                _ => {}
            }
        }
        let Some(end) = inner_len else {
            break;
        };
        if let Some(inner) = after.get(..end) {
            let trimmed = inner.trim();
            if let Some(after_blaze) = trimmed.strip_prefix("blaze")
                && let Some(after_colons) = after_blaze.trim_start().strip_prefix("::")
            {
                let rest_attr = after_colons.trim();
                match rest_attr {
                    "uniq" => ext = ext.with(Extensions::UNIQ),
                    "records" => ext = ext.with(Extensions::RECORDS),
                    "error_unions" => ext = ext.with(Extensions::ERROR_UNIONS),
                    "compute" => ext = ext.with(Extensions::COMPUTE),
                    "numeric" => ext = ext.with(Extensions::NUMERIC),
                    "schedule" => ext = ext.with(Extensions::SCHEDULE),
                    "enum_literals" => ext = ext.with(Extensions::ENUM_LITERALS),
                    _ => {
                        if let Some(after_edition) = rest_attr.strip_prefix("edition")
                            && let Some(rhs) = after_edition.trim_start().strip_prefix('=')
                            && let Some(ver) =
                                rhs.trim().strip_prefix('"').and_then(|s| s.strip_suffix('"'))
                            && let Some(ed) = parser::BlazeEdition::from_version(ver)
                        {
                            ext = ext.with(ed.default_extensions());
                        }
                    }
                }
            }
        }
        rest = after.get(end + ']'.len_utf8()..).unwrap_or("");
    }
    ext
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
