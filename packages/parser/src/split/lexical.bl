use core::ops::Range;

use rustc_lexer::{FrontmatterAllowed, LiteralKind, TokenKind, tokenize};

// The bootstrap compiler handles a char prefix as one byte. Match all three.
const BOM: &str = "\u{feff}";

// Carry the end through trivia until the next starter is known. In
// particular, never cut between two attributes or before a trailing ';'.
enum Pending {
    None,
    End(usize),
    Pound(usize),
    Name(usize),
}

/// Partition a Rust source into contiguous byte ranges, keeping the header with
/// the first item and inter-item trivia (including doc comments) with the next.
/// A target of zero requests every recognized cut. An empty source has no ranges.
///
/// These lexical ranges help schedule work. They may split an item, so parsing
/// each range independently can change the result. For grammar-checked cuts,
/// use [`crate::TopEntryPoint::parse_chunked`] on the full token stream.
///
/// A source too large for the lexer's u32 offsets stays in one range.
pub fn split_top_level_chunks(source: &str, target: usize, mut emit: impl FnMut(Range<usize>)) {
    use TokenKind::{
        And, At, Bang, BlockComment, Caret, CloseBrace, CloseBracket, CloseParen, Colon, Comma,
        Dollar, Dot, Eof, Eq, ForcedKeywordIdent, Frontmatter, Gt, GuardedStrPrefix, Ident,
        InvalidIdent, Lifetime, LineComment, Literal, Lt, Minus, OpenBrace, OpenBracket, OpenParen,
        Or, Percent, Plus, Pound, Question, RawIdent, RawLifetime, Semi, Slash, Star, Tilde, Unknown,
        UnknownPrefix, UnknownPrefixLifetime, Whitespace,
    };

    if source.is_empty() {
        return;
    }
    if source.len() <= target || u32::try_from(source.len()).is_err() {
        emit(0..source.len());
        return;
    }
    let text = source.strip_prefix(BOM).unwrap_or(source);
    let Some(text) = text.get(crate::lexed_str::script_prefix(text).1..) else {
        emit(0..source.len());
        return;
    };
    let mut offset = source.len() - text.len();
    let mut start = 0;
    let mut depth = [0usize; 3];

    let mut pending = Pending::None;
    for token in tokenize(text, FrontmatterAllowed::No) {
        let at = offset;
        let Ok(len) = usize::try_from(token.len) else { break };
        let Some(end) = at.checked_add(len) else { break };
        let Some(lexeme) = source.get(at..end) else { break };
        offset = end;
        let kind = token.kind;
        match kind {
            Whitespace | LineComment { .. } | BlockComment { .. } => continue,
            // Only the edition-aware lexer understands Blaze regex quoting.
            UnknownPrefix if lexeme == "re" => break,
            // Re-lexing the name after '#' can expose a literal prefix.
            ForcedKeywordIdent | RawLifetime
                if matches!(source.as_bytes().get(offset), Some(b'#' | b'"' | b'\'')) => break,
            // Before 2021 the quote opens an ordinary string. An interior
            // quote or escape can change its end. A suffix after a closing
            // hash can itself start a new literal in those editions.
            Literal { kind: LiteralKind::RawCStr { n_hashes }, suffix_start } => {
                let Some(hashes) = n_hashes else { break };
                let hashes = usize::from(hashes);
                let Ok(end) = usize::try_from(suffix_start) else { break };
                let Some(close) = end.checked_sub(1 + hashes) else { break };
                let Some(body) = lexeme.as_bytes().get(3 + hashes..close) else { break };
                if (hashes != 0 && end != len) || body.iter().any(|&b| matches!(b, b'"' | b'\\')) {
                    break;
                }
            }
            // A guarded prefix can consume the opening quote as punctuation.
            // The remaining literal contents are unsafe to scan for cuts.
            GuardedStrPrefix | Eof => break,
            OpenParen => depth[0] += 1,
            OpenBracket => depth[1] += 1,
            OpenBrace => depth[2] += 1,
            CloseParen if depth[0] != 0 => depth[0] -= 1,
            CloseBracket if depth[1] != 0 => depth[1] -= 1,
            CloseBrace if depth[2] != 0 => depth[2] -= 1,
            CloseParen | CloseBracket | CloseBrace => break,
            Frontmatter { .. } | Ident | InvalidIdent | RawIdent | ForcedKeywordIdent
            | UnknownPrefix | UnknownPrefixLifetime | RawLifetime | Literal { .. } | Lifetime { .. }
            | Semi | Comma | Dot | At | Pound | Tilde | Question | Colon | Dollar | Eq | Bang
            | Lt | Gt | Minus | And | Or | Plus | Star | Slash | Caret | Percent | Unknown => {}
        }

        let mut cut = |end| {
            emit(start..end);
            start = end;
            Pending::None
        };
        pending = match pending {
            Pending::End(end) if kind == Pound => Pending::Pound(end),
            Pending::End(end) if kind == Ident && !item_keyword(lexeme) => {
                // A macro name may precede '!', but "for !" in an impl
                // and "where !" in a predicate continue the same item.
                if crate::SyntaxKind::from_keyword(lexeme, crate::Edition::CURRENT).is_some() {
                    Pending::None
                } else {
                    Pending::Name(end)
                }
            }
            Pending::End(end) if kind == RawIdent => Pending::Name(end),
            Pending::End(end) if kind == Ident => cut(end),
            Pending::Pound(end) if kind == OpenBracket => cut(end),
            Pending::Name(end) if kind == Bang => cut(end),
            Pending::None | Pending::End(_) | Pending::Pound(_) | Pending::Name(_) => Pending::None,
        };

        if matches!(kind, Semi | CloseBrace)
            && depth == [0; 3]
            && offset - start >= target
        {
            pending = Pending::End(offset);
        }
    }
    if start < source.len() {
        emit(start..source.len());
    }
}

fn item_keyword(name: &str) -> bool {
    matches!(
        name,
        "pub" | "fn" | "struct" | "enum" | "union" | "impl" | "trait" | "mod"
            | "const" | "static" | "type" | "use" | "extern" | "unsafe" | "async"
            | "default" | "auto" | "macro_rules" | "macro" | "actor" | "machine"
            | "pure" | "comptime" | "safe" | "gen"
    )
}

#[cfg(test)]
mod tests {
    use super::{Range, split_top_level_chunks};

    fn ranges(source: &str, target: usize) -> Vec<Range<usize>> {
        let mut chunks = Vec::new();
        split_top_level_chunks(source, target, |range| chunks.push(range));
        chunks
    }

    fn check(items: &[&str]) {
        let source = items.concat();
        let chunks = ranges(&source, 1);
        let actual: Vec<_> = chunks.into_iter().map(|range| &source[range]).collect();
        assert_eq!(actual, items);
        blaze_alloc_count::assert_at_most(0, "scanning borrowed item ranges", || {
            let mut count = 0;
            split_top_level_chunks(&source, 1, |_| count += 1);
            assert_eq!(count, items.len());
        });
    }

    #[test]
    fn headers_trivia_and_attributes() {
        check(&[
            "\u{feff}#!/usr/bin/env cargo\n---cargo\n}; fn fake() {}\n---\n#![no_std]\n\
             #![cfg_attr(x, doc = \"}; fn fake\")]\nfn first() {}",
            "\n// }; fn fake() {\n/* /* /* */ }; fn fake() {} */ */\n\
             /// Docs\n#[cfg(any(a, b))]\n# /* gap */ [test] fn second() {}",
            "\n/** more */ pub struct Café;",
            "\nmacro_rules! m { () => {{ fn nested() {} }} }",
            "\nm! { ; fn nested() {} }",
            "\nactor A {}\n",
        ]);
        check(&["#! /* comment */ [cfg(x)] fn f() {}", " fn g() {}"]);
        check(&["# /* c */ ![cfg(x)] fn f() {}", " # /* c */ [test] fn g() {}"]);
        check(&["---cargo\r\n}; fn fake() {}\r\n---\r\nfn f() {}", " fn g() {}"]);
        check(&["---bad!\nfn f() {}", "\nfn g() {}\n---\n"]);
    }

    #[test]
    fn literal_contents_are_opaque() {
        let hashes = "#".repeat(300);
        let many = format!("const BIG: &str = r{hashes}\"a\"##; fn fake() {{}}\"{hashes};");
        check(&[
            r###"const A: &str = r#"fn fake() {}"#;"###,
            r###"const B: &[u8] = br##""#; fn fake() {}"##;"###,
            r###"const C: &CStr = cr#"}; fn fake() {"#;"###,
            r###"const D: &str = "\"}; fn fake() {";"###,
            r###"const E: &[u8] = b"\"}; fn fake() {";"###,
            r###"const F: &CStr = c"\"}; fn fake() {";"###,
            r###"fn f<'a>(s: &'a str) -> &'static str {
                let _ = ('a', '}', '\'', '\\', '\n', '\x7f', '\u{1234}', b'}', b'a', b'\'');
                let _: &'_ str = s;
                r"}; fn fake() {"
            }"###,
            &many,
            "struct Real;",
        ]);
    }

    #[test]
    fn ordinary_string_after_f_allows_later_cuts() {
        check(&[
            r#"const S: &str = f"}; fn fake() {";"#,
            " fn real() {}",
            " struct Tail;",
        ]);
    }

    #[test]
    fn edition_sensitive_prefixes_keep_ambiguous_suffixes_whole() {
        for tail in [
            r###" const A: T = re#"a"; fn fake() {}"#; struct Real;"###,
            r###" const A: T = cr"abc\"; fn fake() {}"; struct Real;"###,
            r###" const A: T = cr#"a"; fn fake() {}"#; struct Real;"###,
            r###" const A: T = k#f"{ "; fn fake() {}" }"; struct Real;"###,
            r###" const A: T = 'r#r"abc\"; fn fake() {}"; struct Real;"###,
        ] {
            check(&["struct First;", tail]);
        }
    }

    #[test]
    fn identifiers_lifetimes_and_unterminated_quotes() {
        check(&[
            "type F = for<'a> fn(&'a mut T);",
            " fn r#type<'a: 'static>() { 'label: loop { break 'label; } }",
            " r#match! { $x @ α; fn fake() {} }",
            " // λ\nstruct Δ;",
            " const S: &str = \"unterminated; fn fake() {}",
        ]);
        check(&["struct A;", " const S: &str = r#\"; fn fake() {}"]);
        check(&["struct A;", " const C: char = '}; fn fake() {}"]);
        check(&["struct A;", " const S: &str = #\"; fn fake() {}\"#;"]);
    }

    #[test]
    fn continuations_and_targets() {
        check(&[
            "use a::{b, c};",
            "type T = Array<{ N + 1 }>;",
            "const X: usize = { 1 } + 2;",
            "impl m!{} for ! {}",
            "fn f() -> m!{} { 1 }",
            "fn g() { /* never closed }; fn fake() {}",
        ]);
        let text = "mod a;mod b;mod c;";
        assert_eq!(ranges(text, 7), [0..12, 12..18]);
        let whole = ranges(text, text.len());
        assert_eq!(whole.len(), 1);
        assert_eq!(whole[0], 0..text.len());
        let repeated = "fn a(){}".repeat(16);
        assert_eq!(ranges(&repeated, 64), [0..64, 64..128]);
        assert!(ranges("", 0).is_empty());
    }
}
