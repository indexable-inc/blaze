//! An attribute's value written as a macro call, read to the literal it expands to.
//!
//! The Reference, "Attributes", "Meta Item Attribute Syntax" (the pinned toolchain's
//! share/doc/rust/html/reference/attributes.html): "Expressions in meta items must macro-expand
//! to literal expressions, which must not include integer or float type suffixes. Expressions
//! which are not literal expressions will be syntactically accepted (and can be passed to
//! proc-macros), but will be rejected after parsing." So `#[lang = stringify!(x)]` names the
//! lang item `x`: the call is expanded first and the attribute is read from the literal it
//! gives (library/core/src/panicking.rs declares every `panic_const_*` lang item so).
//!
//! Only the built-ins whose literal comes from their tokens alone are evaluated here:
//! `stringify!` and `concat!` (of literals, `true`/`false`, and nested `stringify!`/`concat!`).
//! Each is the expander's own code: `stringify!`'s text is [`crate::builtin::stringified`] and
//! `concat!`'s pieces [`crate::literal::concat_piece`], the two `builtin.rs` runs for a call,
//! so an attribute reads the same literal a call expands to. A macro that needs a file
//! (`include_str!`), the environment (`env!`) or name resolution (any other macro) is refused by
//! name ([`AttrLiteralError::NeedsContext`]): the attribute reader runs before names resolve.
//!
//! The reader takes the macro BY ITS WRITTEN NAME (bare, or under `core::`/`std::`): a crate
//! that shadows `stringify` or `concat` with its own `macro_rules!` and uses it in an
//! attribute's value is not told apart here (the reader runs before names resolve).
//!
//! No recursion: nested calls are a work list, each entry with its depth, bounded by
//! [`MOST_ATTR_VALUE_DEPTH`] and refused past it.

use blaze_own::cap::Vec;
use blaze_own::{Alloc, Bump};

use crate::builtin::stringified;
use crate::error::{ExpandError, LexError, StreamError, Table};
use crate::extent::{Prefix, Words};
use crate::guarded::guard;
use crate::literal::{Buf, concat_piece, string_value};
use crate::tokens::{Edition, LitKind, TokenKind, TokenStream, lex};

/// The most nested `concat!`/`stringify!` calls one attribute value is read through.
pub const MOST_ATTR_VALUE_DEPTH: u32 = 64;

/// Why an attribute's value did not read to a string literal.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AttrLiteralError<'a> {
    /// The value's text did not lex in the crate's edition.
    Lex(LexError),
    /// Expanding the value failed at the given input token.
    Expansion { index: u32, error: ExpandError },
    /// A call of `mac!`, which needs a file, the environment or name resolution to give its
    /// literal (`include_str!`, `env!`, any macro not built in): not evaluated where
    /// attributes are read.
    NeedsContext { mac: &'a str },
    /// A token where a literal, `true`/`false`, `stringify!(..)` or `concat!(..)` is wanted
    /// (the `index`th token of the value).
    NotALiteral { index: u32 },
    /// A literal the value cannot take: `message` is the expander's own (a byte string in a
    /// `concat!`, an integer where the whole value must be a string).
    Literal { message: &'static str },
    /// More than [`MOST_ATTR_VALUE_DEPTH`] nested calls.
    TooDeep,
    /// A call's `!` without a delimited group after it, or two commas with nothing between.
    Malformed { index: u32 },
}

impl core::fmt::Display for AttrLiteralError<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            AttrLiteralError::Lex(error) => write!(f, "lexing the attribute value: {error}"),
            AttrLiteralError::Expansion { index, error } => write!(f, "expanding the attribute value at token {index}: {error}"),
            AttrLiteralError::NeedsContext { mac } => write!(
                f,
                "`{mac}!` needs a file, the environment or name resolution to give its literal; only `stringify!` and `concat!` are read where attributes are read"
            ),
            AttrLiteralError::NotALiteral { index } => {
                write!(f, "token {index} of the value is not a literal, `stringify!(..)` or `concat!(..)`")
            }
            AttrLiteralError::Literal { message } => f.write_str(message),
            AttrLiteralError::TooDeep => write!(f, "more than {MOST_ATTR_VALUE_DEPTH} nested macro calls"),
            AttrLiteralError::Malformed { index } => write!(f, "a macro call or argument list is malformed at token {index}"),
        }
    }
}

/// One piece of the value left to read: the tokens `start..end` of the lexed value, at
/// `depth` nested calls; `top` for the whole value (a literal there must be a string).
#[derive(Clone, Copy)]
struct Piece {
    start: usize,
    end: usize,
    depth: u32,
    top: bool,
}

/// The string `expr` (an attribute's value as written: `stringify!(x)`,
/// `concat!("a", stringify!(b))`, `"plain"`) expands to, lexed in `edition`, in `bump`.
pub fn attr_literal<'a>(expr: &str, edition: Edition, bump: Bump<'a>) -> Result<&'a str, AttrLiteralError<'a>> {
    let alloc = bump.alloc();
    let stream = lex(expr, edition, alloc).map_err(AttrLiteralError::Lex)?;
    let mut value = Buf::new_in(alloc);
    // All nested calls share one parser word table for the original stream.
    let mut words = None;
    let mut work = guard(Vec::<Piece>::new(), alloc);
    with alloc = alloc {
        let root = Piece { start: 0, end: stream.len(), depth: 0, top: true };
        read_piece(&stream, root, &mut value, &mut work.0, &mut words, bump)?;
        while let Some(piece) = work.0.pop() {
            read_piece(&stream, piece, &mut value, &mut work.0, &mut words, bump)?;
        }
    }
    Ok(bump.alloc_str(value.as_str()))
}

/// Reads one piece: a literal or `true`/`false` is appended to `value`; a `stringify!` call's
/// text is appended; a `concat!` call's arguments are pushed on `work`, last first, so they are
/// read in the order written.
fn read_piece<'s, 'a>(
    stream: &'s TokenStream<'_>,
    piece: Piece,
    value: &mut Buf<'_>,
    work: &mut Vec<Piece>,
    words: &mut Option<Words<'s, 'a>>,
    bump: Bump<'a>,
) -> Result<(), AttrLiteralError<'a>> using alloc: Alloc<'a> {
    let tokens = stream.tokens();
    let Piece { start, end, depth, top } = piece;
    let at = |i: usize| u32::try_from(i).unwrap_or(u32::MAX);
    if start >= end || end > tokens.len() {
        return Err(AttrLiteralError::Malformed { index: at(start) });
    }
    // A literal, alone or after a `-` (`concat!(-1)`).
    let negative = end - start == 2 && matches!(tokens.get(start).ok_or(AttrLiteralError::Malformed { index: at(start) })?.kind, TokenKind::Punct { char: '-', .. });
    let lit_at = if negative { start + 1 } else { start };
    if end - lit_at == 1 {
        let token = *tokens.get(lit_at).ok_or(AttrLiteralError::Malformed { index: at(lit_at) })?;
        match token.kind {
            TokenKind::Literal { kind, suffix_len, .. } => {
                let text = stream.text_of(&token);
                let read = if top {
                    if negative {
                        return Err(AttrLiteralError::NotALiteral { index: at(start) });
                    }
                    string_value(kind, text, suffix_len, value)
                } else {
                    if negative && !matches!(kind, LitKind::Integer | LitKind::Float) {
                        return Err(AttrLiteralError::NotALiteral { index: at(start) });
                    }
                    concat_piece(kind, text, suffix_len, negative, value)
                };
                return read.map_err(|e| AttrLiteralError::Literal { message: e.message() });
            }
            TokenKind::Ident { .. } if !top && !negative => {
                let text = stream.text_of(&token);
                if !matches!(text, "true" | "false") {
                    return Err(AttrLiteralError::NotALiteral { index: at(lit_at) });
                }
                return value.push_output(text)
                    .map_err(|error| AttrLiteralError::Expansion { index: at(lit_at), error: error.into() });
            }
            TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Open(_) | TokenKind::Close(_) => {
                return Err(AttrLiteralError::NotALiteral { index: at(lit_at) });
            }
        }
    }
    // A call: a path, `!`, then one delimited group that ends the piece.
    let (name, bang, built_in) = call_path(stream, start, end).ok_or(AttrLiteralError::NotALiteral { index: at(start) })?;
    let open = bang + 1;
    if open >= end || !matches!(tokens.get(open).map(|t| t.kind), Some(TokenKind::Open(_))) || stream.close_of(open) != Some(end - 1) {
        return Err(AttrLiteralError::Malformed { index: at(bang) });
    }
    let inner = open + 1..end - 1;
    // Charge the call itself, including stringify! and concat! with no children.
    if depth >= MOST_ATTR_VALUE_DEPTH {
        return Err(AttrLiteralError::TooDeep);
    }
    match name {
        _ if !built_in => Err(AttrLiteralError::NeedsContext { mac: bump.alloc_str(name) }),
        "stringify" => {
            let failed = |error| AttrLiteralError::Expansion { index: at(open), error };
            let input = stream.copy_in(inner, alloc).map_err(|error| failed(error.into()))?;
            stringified(&input, alloc, value).map_err(failed)
        }
        "concat" => {
            // The arguments, each an expression: the parser's list (a trailing comma taken), so
            // a comma inside `f::<A, B>()` ends no argument.
            let words = words.get_or_insert_with(|| Words::new(stream, alloc));
            let args = words
                .list(Prefix::Expr, inner)
                .map_err(|error| AttrLiteralError::Malformed { index: error.token })?;

            let failed = |error: StreamError| AttrLiteralError::Expansion { index: at(open), error: error.into() };
            crate::limit::check_table::<Piece>(work.len(), args.0.len(), Table::Tokens).map_err(failed)?;
            work.try_reserve(args.0.len()).map_err(|_| failed(StreamError::TooLarge { table: Table::Tokens }))?;
            for arg in args.0.iter().rev() {
                work.push(Piece { start: arg.start, end: arg.end, depth: depth + 1, top: false });
            }

            Ok(())
        }
        other => Err(AttrLiteralError::NeedsContext { mac: bump.alloc_str(other) }),
    }
}

/// The last name of the call path at `start`, the index of its `!`, and whether the path can
/// name a built-in (bare, or `core::`/`std::` with an optional leading `::`); `None` when
/// `start..end` does not begin with a path and `!`.
fn call_path<'s>(stream: &'s TokenStream<'_>, start: usize, end: usize) -> Option<(&'s str, usize, bool)> {
    let tokens = stream.tokens();
    let colons = |i: usize| {
        i + 1 < end
            && matches!(tokens.get(i).map(|t| t.kind), Some(TokenKind::Punct { char: ':', .. }))
            && matches!(tokens.get(i + 1).map(|t| t.kind), Some(TokenKind::Punct { char: ':', .. }))
    };
    let mut i = start;
    let rooted = colons(i);
    if rooted {
        i += 2;
    }
    let mut segments = 0u32;
    let mut first = "";
    let mut last = "";
    loop {
        let token = tokens.get(i).filter(|_| i < end)?;
        if !matches!(token.kind, TokenKind::Ident { .. }) {
            return None;
        }
        last = stream.text_of(token);
        if segments == 0 {
            first = last;
        }
        segments += 1;
        i += 1;
        if colons(i) {
            i += 2;
            continue;
        }
        break;
    }
    if i >= end || !matches!(tokens.get(i).map(|t| t.kind), Some(TokenKind::Punct { char: '!', .. })) {
        return None;
    }
    // `core::stringify!` and `std::concat!` name the built-ins; any longer or other path
    // (`$crate::concat!`, `my::stringify!`) names a macro only resolution can tell.
    let built_in = (segments == 1 && !rooted) || (segments == 2 && matches!(first, "core" | "std"));
    Some((last, i, built_in))
}

#[cfg(test)]
#[test]
fn attribute_depth_includes_the_innermost_stringify() {
    let bump = blaze_own::testing::bump();
    let mut source = Buf::new_in(bump.alloc());
    for depth in [MOST_ATTR_VALUE_DEPTH, MOST_ATTR_VALUE_DEPTH + 1] {
        source.clear();
        for _ in 1..depth {
            source.push_str("concat!(");
        }
        source.push_str("stringify!(leaf)");
        for _ in 1..depth {
            source.push_char(')');
        }
        let expected = if depth == MOST_ATTR_VALUE_DEPTH { Ok("leaf") } else { Err(AttrLiteralError::TooDeep) };
        assert_eq!(attr_literal(source.as_str(), Edition::E2021, bump), expected);
    }
}
