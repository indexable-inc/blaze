//! Decode literal and format text from the same ZIR view, including its expansion buffer.

use blaze_build::FmtPiece;
use blaze_own::{Bump, LinearGuard, String, cap};
use blaze_zir::body::{Expr, ExprId, FmtPiece as Piece, ZirBodyView};
use parser::unescape::{self, EscapeError, MixedUnit};

#[derive(Clone, Copy)]
enum BraceMode {
    None,
    Decoded,
    SourceOnly,
}

/// ZIR parses f-string braces in source text and format_args! braces after unescaping.
fn template_mode(prefix: &str) -> (bool, BraceMode) {
    let prefix = prefix.trim_end_matches('#');
    let raw = prefix.ends_with('r');
    let fstring = prefix.strip_suffix('r').unwrap_or(prefix).ends_with('f');
    (raw, if fstring { BraceMode::SourceOnly } else { BraceMode::Decoded })
}

fn text<'a>(src: &str, raw: bool, braces: BraceMode, bump: Bump<'a>) -> Option<&'a str> {
    let mut out = String::with_capacity_in(src.len(), bump);
    let mut valid = true;
    let mut pending: Option<char> = None;
    let emit = |span: core::ops::Range<usize>, unit: Result<char, EscapeError>| match unit {
        Ok(c) => {
            let pair = match braces {
                BraceMode::None => false,
                BraceMode::Decoded => true,
                BraceMode::SourceOnly => span.end.saturating_sub(span.start) == 1,
            };
            if let Some(first) = pending.take() {
                valid &= pair && first == c;
            } else if pair && matches!(c, '{' | '}') {
                pending = Some(c);
                return;
            }
            out.push(c);
        }
        Err(e) => valid &= !e.is_fatal(),
    };
    if raw {
        unescape::check_raw_str(src, emit);
    } else {
        unescape::unescape_str(src, emit);
    }
    if !valid || pending.is_some() {
        return None;
    }
    Some(out.into_bump_str())
}

/// The builder adds the C string terminator itself.
pub(super) fn bytes<'a>(token: &str, bump: Bump<'a>) -> Option<&'a [u8]> {
    let byte = token.starts_with('b');
    let c_string = token.starts_with('c');
    let token = if byte || c_string { token.get(1..)? } else { token };
    let raw = token.starts_with('r');
    let quoted = if let Some(rest) = token.strip_prefix('r') {
        let hashes = rest.get(..rest.find('"')?)?;
        if !hashes.bytes().all(|b| b == b'#') {
            return None;
        }
        rest.strip_prefix(hashes)?.strip_suffix(hashes)?
    } else {
        token
    };
    let src = quoted.strip_prefix('"')?.strip_suffix('"')?;
    if !byte && !c_string {
        return Some(text(src, raw, BraceMode::None, bump)?.as_bytes());
    }
    let alloc = bump.alloc();
    let mut out = LinearGuard::new(
        with alloc = alloc { cap::Vec::<u8>::with_capacity(src.len()) },
        |v| v.drop_in_bump(),
    );
    let mut valid = true;
    if byte {
        let emit = |_: core::ops::Range<usize>, unit: Result<u8, EscapeError>| match unit {
            Ok(b) => with alloc = alloc { out.push(b) },
            Err(e) => valid &= !e.is_fatal(),
        };
        if raw {
            unescape::check_raw_byte_str(src, emit);
        } else {
            unescape::unescape_byte_str(src, emit);
        }
    } else if raw {
        unescape::check_raw_c_str(src, |_, unit| match unit {
            Ok(c) => with alloc = alloc {
                out.extend_from_slice(c.get().encode_utf8(&mut [0; 4]).as_bytes())
            },
            Err(e) => valid &= !e.is_fatal(),
        });
    } else {
        unescape::unescape_c_str(src, |_, unit| match unit {
            Ok(MixedUnit::Char(c)) => with alloc = alloc {
                out.extend_from_slice(c.get().encode_utf8(&mut [0; 4]).as_bytes())
            },
            Ok(MixedUnit::HighByte(b)) => with alloc = alloc { out.push(b.get()) },
            Err(e) => valid &= !e.is_fatal(),
        });
    }
    if !valid {
        return None;
    }
    Some(bump.alloc_slice_copy(out.as_slice()))
}

pub(super) fn template<'a>(
    view: &ZirBodyView<'_>,
    expr: ExprId,
    bump: Bump<'a>,
) -> Option<&'a [FmtPiece<'a>]> {
    let Expr::FormatArgs { row } = view.expr(expr).ok()? else {
        return None;
    };
    let fmt = view.format_args(view.row(row).ok()?).ok()?;
    // The template range starts just after the opening quote. Use that offset even
    // when a comment before the literal contains a quote.
    let range = view.expr_range(expr).ok()?;
    let start = fmt.template.raw().start.checked_sub(range.raw().start)?;
    let start = crate::index(start);
    let prefix = view.text_at(range).ok()?.get(..start)?.strip_suffix('"')?;
    let (raw, braces) = template_mode(prefix);
    let rows = view.rows(fmt.pieces).ok()?;
    let alloc = bump.alloc();
    let capacity = rows.len().checked_add(usize::from(fmt.newline))?;
    let mut pieces = LinearGuard::new(
        with alloc = alloc { cap::Vec::<FmtPiece<'a>>::with_capacity(capacity) },
        |v| v.drop_in_bump(),
    );
    for &node in rows {
        match view.fmt_piece(node).ok()? {
            Piece::Text(r) => {
                let value = text(view.text_at(r).ok()?, raw, braces, bump)?;
                if !value.is_empty() {
                    with alloc = alloc { pieces.push(FmtPiece::Text(value)); }
                }
            }
            Piece::Arg { spec, .. } => {
                let spec = text(view.text_at(spec).ok()?, raw, BraceMode::None, bump)?;
                with alloc = alloc { pieces.push(FmtPiece::Arg { spec }); }
            }
        }
    }
    if fmt.newline {
        with alloc = alloc { pieces.push(FmtPiece::Text("\n")); }
    }
    Some(bump.alloc_slice_copy(pieces.as_slice()))
}

#[cfg(test)]
mod tests {
    use super::{template_mode, text};

    #[test]
    fn f_string_pairs_only_source_braces() {
        let arena = blaze_own::HeapArena::new();
        let (raw, mode) = template_mode("f");
        let piece = |src: &str| text(src, raw, mode, arena.bump());
        assert_eq!(piece(r"\u{7b}\u{7b}"), Some("{{"));
        assert_eq!(piece(r"\u{7b}"), Some("{"));
        assert_eq!(piece("{{"), Some("{"));
        assert_eq!(piece(r"{\u{7b}"), None);
        assert_eq!(piece("{}"), None);
    }

    #[test]
    fn format_args_pairs_decoded_braces() {
        let arena = blaze_own::HeapArena::new();
        let (raw, mode) = template_mode("format_args!(");
        let piece = |src: &str| text(src, raw, mode, arena.bump());
        assert_eq!(piece(r"\u{7b}\u{7b}"), Some("{"));
        assert_eq!(piece(r"{\u{7b}"), Some("{"));
        assert_eq!(piece("{{}}"), Some("{}"));
        assert_eq!(piece(r"\u{7b}"), None);
    }
}
