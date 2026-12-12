//! Decode literal and format text from the same ZIR view, including its expansion buffer.

use blaze_build::FmtPiece;
use blaze_own::{Bump, String, Vec};
use blaze_zir::body::{Expr, ExprId, FmtPiece as Piece, ZirBodyView};
use parser::unescape::{self, EscapeError, MixedUnit};

/// ZIR cuts pieces in source coordinates but recognizes braces in the decoded value.
/// Collapse doubled braces after unescaping, and only in literal template pieces.
fn text<'a>(src: &str, raw: bool, braces: bool, bump: Bump<'a>) -> Option<&'a str> {
    let mut out = String::with_capacity_in(src.len(), bump);
    let mut valid = true;
    let mut pending: Option<char> = None;
    let emit = |_: core::ops::Range<usize>, unit: Result<char, EscapeError>| match unit {
        Ok(c) => {
            if let Some(first) = pending.take() {
                valid &= first == c;
            } else if braces && matches!(c, '{' | '}') {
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
    let token = if byte || c_string { &token[1..] } else { token };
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
        return Some(text(src, raw, false, bump)?.as_bytes());
    }
    let mut out: Vec<u8, Bump<'a>> = Vec::with_capacity_in(src.len(), bump);
    let mut valid = true;
    if byte {
        let emit = |_: core::ops::Range<usize>, unit: Result<u8, EscapeError>| match unit {
            Ok(b) => out.push(b),
            Err(e) => valid &= !e.is_fatal(),
        };
        if raw {
            unescape::check_raw_byte_str(src, emit);
        } else {
            unescape::unescape_byte_str(src, emit);
        }
    } else if raw {
        unescape::check_raw_c_str(src, |_, unit| match unit {
            Ok(c) => out.extend_from_slice(c.get().encode_utf8(&mut [0; 4]).as_bytes()),
            Err(e) => valid &= !e.is_fatal(),
        });
    } else {
        unescape::unescape_c_str(src, |_, unit| match unit {
            Ok(MixedUnit::Char(c)) => out.extend_from_slice(c.get().encode_utf8(&mut [0; 4]).as_bytes()),
            Ok(MixedUnit::HighByte(b)) => out.push(b.get()),
            Err(e) => valid &= !e.is_fatal(),
        });
    }
    if !valid {
        return None;
    }
    Some(out.into_bump_slice())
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
    let prefix = view.text_at(range).ok()?.get(..start as usize)?.strip_suffix('"')?;
    let raw = prefix.trim_end_matches('#').ends_with('r');
    let rows = view.rows(fmt.pieces).ok()?;
    let mut pieces: Vec<FmtPiece<'a>, Bump<'a>> =
        Vec::with_capacity_in(rows.len() + usize::from(fmt.newline), bump);
    for &node in rows {
        match view.fmt_piece(node).ok()? {
            Piece::Text(r) => {
                let value = text(view.text_at(r).ok()?, raw, true, bump)?;
                if !value.is_empty() {
                    pieces.push(FmtPiece::Text(value));
                }
            }
            Piece::Arg { spec, .. } => {
                let spec = text(view.text_at(spec).ok()?, raw, false, bump)?;
                pieces.push(FmtPiece::Arg { spec });
            }
        }
    }
    if fmt.newline {
        pieces.push(FmtPiece::Text("\n"));
    }
    Some(pieces.into_bump_slice())
}
