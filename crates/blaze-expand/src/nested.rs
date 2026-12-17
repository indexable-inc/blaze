//! The macro calls in a stream, found without parsing it: `path!(..)` (and `[..]`, `{..}`),
//! `macro_rules! name {..}` and `macro name(..) {..}`. A call's arguments and a definition's
//! body are skipped, not scanned: they are the call's to expand, or a template.
//!
//! Attribute macros and derives are not found here: which attributes are macros is a name
//! resolution, and their items' extents a parse, so the caller's parse of the expansion (the
//! same one a file's items come from) finds them.

use blaze_own::Alloc;
use crate::GuardedVec;

use crate::{
    error::StreamError,
    expansion::{NestedCall, NestedKind, PathScope, Range},
    tokens::{Edition, Raw, TokenKind, TokenStream, index},
};

/// The macro calls and definitions of `stream`, in order.
pub fn find_calls<'a>(
    stream: &TokenStream<'_>,
    alloc: Alloc<'a>,
) -> Result<GuardedVec<'a, NestedCall>, StreamError> {
    with alloc = alloc {
        let mut found = GuardedVec::empty();
        visit_calls(stream, |call| {
            found.try_reserve(1, crate::Table::Tokens)?;
            found.push(call);
            Ok(())
        })?;
        Ok(found)
    }
}

pub(crate) fn visit_calls(
    stream: &TokenStream<'_>,
    mut emit: impl FnMut(NestedCall) -> Result<(), StreamError>,
) -> Result<(), StreamError> {
    let tokens = stream.tokens();
    let mut at = 0;
    // Earliest viable start of the path ending here. Keep it only across a segment
    // followed by `::` or a `::` followed by an identifier. In particular, a keyword
    // rejected as a segment leaves the next `::` free to start an absolute path.
    let mut start = 0;
    while at < tokens.len() {
        if is_path_sep(stream, at) && plain_or_raw_ident(stream, at + 2).is_some() {
            at += 2;
        }
        if let Some((call, next)) = definition_at(stream, at) {
            emit(call)?;
            at = next;
        } else if let Some(is_name) = segment(stream, at) {
            at += 1;
            if is_path_sep(stream, at) {
                continue;
            }
            if is_name && is_punct(stream, at, '!') {
                if let Some(close) = stream.close_of(at + 1) {
                    emit(NestedCall {
                        kind: NestedKind::FnLike,
                        path: Range { start: index(start), end: index(at) },
                        name: None,
                        args: Range { start: index(at + 1), end: index(close + 1) },
                        params: None,
                        scope: PathScope::AsWritten,
                    })?;
                    at = close + 1;
                }
            }
        } else {
            at += 1;
        }
        start = at;
    }
    Ok(())
}

/// `macro_rules ! name group` or `macro name (params)? {body}` at `at`.
fn definition_at(stream: &TokenStream<'_>, at: usize) -> Option<(NestedCall, usize)> {
    let tokens = stream.tokens();
    let keyword = plain_ident(stream, at)?;
    let path = Range { start: index(at), end: index(at + 1) };
    match keyword {
        b"macro_rules" => {
            if !is_punct(stream, at + 1, '!') || plain_or_raw_ident(stream, at + 2).is_none() {
                return None;
            }
            let open = at + 3;
            if !matches!(tokens.get(open)?.kind, TokenKind::Open(_)) {
                return None;
            }
            let close = stream.close_of(open)?;
            let call = NestedCall {
                kind: NestedKind::MacroRules,
                path,
                name: Some(index(at + 2)),
                args: Range { start: index(open), end: index(close + 1) },
                params: None,
                scope: PathScope::AsWritten,
            };
            Some((call, close + 1))
        }
        b"macro" => {
            plain_or_raw_ident(stream, at + 1)?;
            let mut open = at + 2;
            let mut params = None;
            if matches!(tokens.get(open)?.kind, TokenKind::Open(crate::tokens::Delim::Paren)) {
                let close = stream.close_of(open)?;
                params = Some(Range { start: index(open), end: index(close + 1) });
                open = close + 1;
            }
            if !matches!(tokens.get(open)?.kind, TokenKind::Open(crate::tokens::Delim::Brace)) {
                return None;
            }
            let close = stream.close_of(open)?;
            let call = NestedCall {
                kind: NestedKind::Macro2,
                path,
                name: Some(index(at + 1)),
                args: Range { start: index(open), end: index(close + 1) },
                params,
                scope: PathScope::AsWritten,
            };
            Some((call, close + 1))
        }
        _ => None,
    }
}

/// Whether the token at `at` can be a path segment, and if so whether it can be a macro's
/// name (not a path keyword).
fn segment(stream: &TokenStream<'_>, at: usize) -> Option<bool> {
    let token = stream.tokens().get(at)?;
    let TokenKind::Ident { raw, .. } = token.kind else { return None };
    if raw == Raw::Yes {
        return Some(true);
    }
    let text = stream.text_of(token);
    if matches!(text, "crate" | "self" | "super" | "Self" | "$crate") {
        return Some(false);
    }
    (!is_keyword(text, stream.edition_of(token.ctx))).then_some(true)
}

fn is_path_sep(stream: &TokenStream<'_>, at: usize) -> bool {
    matches!(
        stream.tokens().get(at).map(|it| it.kind),
        Some(TokenKind::Punct { char: ':', spacing: crate::tokens::Spacing::Joint })
    ) && is_punct(stream, at + 1, ':')
}

fn is_punct(stream: &TokenStream<'_>, at: usize, want: char) -> bool {
    matches!(stream.tokens().get(at).map(|it| it.kind), Some(TokenKind::Punct { char, .. }) if char == want)
}

/// The text of a plain (not raw) identifier at `at`.
fn plain_ident<'s>(stream: &'s TokenStream<'_>, at: usize) -> Option<&'s [u8]> {
    let token = stream.tokens().get(at)?;
    matches!(token.kind, TokenKind::Ident { raw: Raw::No, .. }).then(|| stream.bytes_at(at))
}

fn plain_or_raw_ident(stream: &TokenStream<'_>, at: usize) -> Option<()> {
    matches!(stream.tokens().get(at)?.kind, TokenKind::Ident { .. }).then_some(())
}

/// Whether `text` is a strict or reserved keyword in `edition`: no macro's name.
fn is_keyword(text: &str, edition: Edition) -> bool {
    let all = matches!(
        text,
        "as" | "break"
            | "const"
            | "continue"
            | "crate"
            | "else"
            | "enum"
            | "extern"
            | "false"
            | "fn"
            | "for"
            | "if"
            | "impl"
            | "in"
            | "let"
            | "loop"
            | "match"
            | "mod"
            | "move"
            | "mut"
            | "pub"
            | "ref"
            | "return"
            | "self"
            | "Self"
            | "static"
            | "struct"
            | "super"
            | "trait"
            | "true"
            | "type"
            | "unsafe"
            | "use"
            | "where"
            | "while"
            | "abstract"
            | "become"
            | "box"
            | "do"
            | "final"
            | "macro"
            | "override"
            | "priv"
            | "typeof"
            | "unsized"
            | "virtual"
            | "yield"
    );
    let since_2018 = edition >= Edition::E2018 && matches!(text, "async" | "await" | "dyn" | "try");
    let since_2024 = edition >= Edition::E2024 && text == "gen";
    all || since_2018 || since_2024
}

#[cfg(test)]
mod tests {
    use super::{Edition, NestedKind, Range, find_calls};
    use crate::{literal::Buf, tokens::lex};

    #[test]
    fn long_paths_keep_the_first_viable_start() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut source = Buf::new_in(alloc);
        for _ in 0..16_384 {
            source.push_str("a::");
        }
        source.push_str("end; ::");
        for _ in 0..16_384 {
            source.push_str("b::");
        }
        source.push_str("r#match!(hidden!())");
        let stream = lex(source.as_str(), Edition::E2024, alloc).expect("path tokens");
        let calls = find_calls(&stream, alloc).expect("balanced paths");
        assert_eq!(calls.len(), 1);
        let start = 3 * 16_384 + 2;
        let end = start + 2 + 3 * 16_384 + 1;
        assert_eq!(calls[0].path, Range { start, end });
        assert_eq!(calls[0].args, Range { start: end + 1, end: end + 7 });
    }

    #[test]
    fn keywords_restart_paths_and_definitions_skip_their_bodies() {
        let alloc = blaze_own::testing::heap().alloc();
        let stream = lex(
            "a::if::self::r#type!{} super!() a:::b![] c::macro_rules! m { hidden!() }",
            Edition::E2024,
            alloc,
        )
        .expect("path tokens");
        let calls = find_calls(&stream, alloc).expect("balanced paths");
        assert_eq!(calls.len(), 3);
        assert_eq!(calls[0].path, Range { start: 4, end: 10 });
        assert_eq!(calls[1].path, Range { start: 19, end: 22 });
        assert_eq!(calls[2].kind, NestedKind::MacroRules);
        assert_eq!(calls[2].path, Range { start: 28, end: 29 });
    }
}
