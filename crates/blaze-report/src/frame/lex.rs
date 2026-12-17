//! Highlighting from blaze's own lexer: a small fixed set of [`Class`]es read from the tokens
//! and their neighbours (an identifier before `(` is a function, before `!` a macro), and the
//! header of the item a finding is in (`fn main`), for the frame's context.

use blaze_lex::{Cpu, FrontmatterAllowed, LiteralKind, TokenKind, tokenize};
use blaze_own::cap::Vec;
use blaze_own::Alloc;

use super::{frame_size, index_of};

/// What a piece of code is. The frame draws structure by brightness (draw.rs, `class_style`):
/// names, keys and keywords in the normal ink, punctuation, operators and comments dim, literals
/// in one soft tint; the classes stay apart so that rule can change in one place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Class {
    Plain,
    Keyword,
    Type,
    Function,
    Macro,
    Str,
    Number,
    Comment,
    Lifetime,
    Attribute,
    /// Punctuation and operators.
    Punct,
    /// A stand-in for a control character or a byte that is not UTF-8.
    Escape,
    /// In a message: code (between backticks), and the backticks themselves.
    Code,
    Tick,
}

const KEYWORDS: &[&str] = &[
    "Self", "as", "async", "await", "break", "const", "continue", "crate", "dyn", "else", "enum", "extern",
    "false", "fn", "for", "gen", "if", "impl", "in", "let", "loop", "match", "mod", "move", "mut", "pub", "ref",
    "return", "self", "static", "struct", "super", "trait", "true", "type", "union", "unsafe", "use", "where",
    "while", "yield",
];

const PRIMITIVES: &[&str] = &[
    "bool", "char", "f16", "f32", "f64", "f128", "i8", "i16", "i32", "i64", "i128", "isize", "str", "u8", "u16",
    "u32", "u64", "u128", "usize",
];

fn trivia(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. })
}

/// The longest UTF-8 prefix of `text`: what the lexer reads; the rest is drawn plain.
fn valid(text: &[u8]) -> &str {
    text.utf8_chunks().next().map_or("", |chunk| chunk.valid())
}

/// The classes of a file: sorted, disjoint `(start, end, class)` runs;
/// a byte in none is plain.
pub(crate) struct Classes {
    runs: Vec<(u32, u32, Class)>,
    // At each scope transition, the innermost header in force from this byte on.
    headers: Vec<(u32, Option<u32>)>,
}

/// A file kind's highlighting: the classes of a range of its bytes, and where the innermost
/// scope enclosing a byte is headed. A kind is a unit struct implementing this and a line in
/// [`highlighter`].
pub(crate) trait Highlighter {
    fn index(&self, text: &[u8], classes: &mut Classes) using alloc: Alloc<'_>;
}

/// Rust, from blaze-lex's tokens.
pub(crate) struct Rust;
/// TOML (a manifest), from a scan of its lines.
pub(crate) struct Toml;
/// Any other file: plain text in the same frame.
pub(crate) struct Plain;

/// The highlighter for the file shown as `path`, by its name.
pub(crate) fn highlighter(path: &str) -> &'static dyn Highlighter {
    let name = path.rsplit('/').next().unwrap_or(path);
    if name.ends_with(".rs") || name.ends_with(".bl") {
        &Rust
    } else if name.ends_with(".toml") || name == "Cargo.lock" {
        &Toml
    } else {
        &Plain
    }
}

impl Highlighter for Plain {
    fn index(&self, _: &[u8], _: &mut Classes) using alloc: Alloc<'_> {}
}

impl Highlighter for Toml {
    fn index(&self, text: &[u8], classes: &mut Classes) using alloc: Alloc<'_> {
        let runs = &mut classes.runs;
        let mut at = 0;
        let mut line = 0;
        // Whether the line so far is before its `=` (a key) or after it (a value).
        let mut key_side = true;
        let mut header = false;
        // A comma resumes the innermost container, even after a nested one or
        // a quoted bracket. Never rescan the whole array for each element.
        let mut containers: Vec<u8> = Vec::new();
        while let Some(tail) = text.get(at..) {
            let Some(&byte) = tail.first() else { break };
            let start = frame_size(at);
            let run = |runs: &mut Vec<(u32, u32, Class)>, end: usize, class: Class| {
                runs.push((start, frame_size(end), class));
                end
            };
            at = match byte {
                b'\n' => {
                    key_side = containers.last() != Some(&b'[');
                    header = false;
                    line = at + 1;
                    at + 1
                }
                b'#' => {
                    let end = tail.iter().position(|&b| b == b'\n').map_or(text.len(), |it| at + it);
                    run(runs, end, Class::Comment)
                }
                b'[' if key_side && containers.is_empty() && line_start(text, at) => {
                    // `[name]` or `[[name]]`: the brackets punctuation, the name a name.
                    header = true;
                    classes.headers.push((frame_size(line), Some(start)));
                    let Some(table) = tail.split(|&b| b == b'\n' || b == b'#').next() else { break };
                    let len = table.iter().rposition(|&b| b == b']').map_or(table.len(), |it| it + 1);
                    let Some(bracketed) = table.get(..len) else { break };
                    let close = at + len;
                    let open = at + bracketed.iter().take_while(|&&b| b == b'[').count();
                    let shut = close - bracketed.iter().rev().take_while(|&&b| b == b']').count();
                    runs.push((start, frame_size(open), Class::Punct));
                    if shut > open {
                        runs.push((frame_size(open), frame_size(shut), Class::Type));
                    }
                    if close > shut {
                        runs.push((frame_size(shut), frame_size(close), Class::Punct));
                    }
                    close
                }
                b'"' | b'\'' => {
                    let triple = tail.starts_with(if byte == b'"' { b"\"\"\"" } else { b"'''" });
                    let end = string_end(text, at, byte, triple);
                    run(runs, end, if key_side && !header { Class::Function } else { Class::Str })
                }
                b'=' => {
                    key_side = false;
                    run(runs, at + 1, Class::Punct)
                }
                b'[' | b'{' => {
                    containers.push(byte);
                    key_side = byte == b'{';
                    run(runs, at + 1, Class::Punct)
                }
                b']' | b'}' => {
                    containers.pop();
                    key_side = false;
                    run(runs, at + 1, Class::Punct)
                }
                b',' if !containers.is_empty() => {
                    // In an inline table, a key comes after a comma.
                    key_side = containers.last() == Some(&b'{');
                    run(runs, at + 1, Class::Punct)
                }
                _ if byte.is_ascii_alphanumeric() || byte == b'_' || byte == b'-' || byte == b'+' => {
                    let end = tail
                        .iter()
                        .position(|&b| !(b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'+' | b':') || (b == b'.' && !key_side)))
                        .map_or(text.len(), |it| at + it);
                    let Some(word) = text.get(at..end) else { break };
                    let class = if key_side {
                        Class::Function
                    } else if word == b"true" || word == b"false" {
                        Class::Keyword
                    } else if byte.is_ascii_digit() || byte == b'+' || byte == b'-' || word == b"inf" || word == b"nan" {
                        Class::Number
                    } else {
                        Class::Plain
                    };
                    if class == Class::Plain { end } else { run(runs, end, class) }
                }
                _ if byte.is_ascii_punctuation() => run(runs, at + 1, Class::Punct),
                _ => at + 1,
            };
        }
        containers.free();
    }
}

fn line_start(text: &[u8], at: usize) -> bool {
    text.get(..at).is_some_and(|prefix| {
        prefix.iter().rev().take_while(|&&b| b != b'\n').all(|&b| b == b' ' || b == b'\t')
    })
}

/// Past the string opening at `at` with `quote` (`"` with escapes, `'` literal).
fn string_end(text: &[u8], at: usize, quote: u8, triple: bool) -> usize {
    let open = if triple { 3 } else { 1 };
    let mut i = at + open;
    while let Some(tail) = text.get(i..) {
        let Some(&b) = tail.first() else { break };
        if quote == b'"' && b == b'\\' {
            i += 2;
            continue;
        }
        if !triple && b == b'\n' {
            return i;
        }
        if b == quote && (!triple || tail.starts_with(&[quote; 3])) {
            return i + open;
        }
        i += 1;
    }
    text.len()
}

impl Classes {
    pub(crate) fn of(kind: &dyn Highlighter, text: &[u8]) -> Classes using alloc: Alloc<'_> {
        let mut classes = Classes { runs: Vec::new(), headers: Vec::new() };
        kind.index(text.get(..index_of(u32::MAX)).unwrap_or(text), &mut classes);
        classes
    }

    pub(crate) fn free(self) using alloc: Alloc<'_> {
        self.runs.free();
        self.headers.free();
    }

    pub(crate) fn enclosing(&self, item: Option<u32>, byte: u32) -> Option<u32> {
        let at = self.headers.partition_point(|entry| entry.0 <= byte);
        let header = self.headers.get(at.checked_sub(1)?)?.1?;
        let from = item.filter(|&start| start <= byte).unwrap_or(0);
        (header >= from && header <= byte).then_some(header)
    }

    /// The class of the byte at `byte`.
    pub(crate) fn at(&self, byte: u32) -> Class {
        let at = self.runs.partition_point(|run| run.1 <= byte);
        self.runs.get(at).filter(|run| run.0 <= byte).map_or(Class::Plain, |run| run.2)
    }
}

impl Highlighter for Rust {
    fn index(&self, text: &[u8], classes: &mut Classes) using alloc: Alloc<'_> {
        let source = valid(text);
        let mut tokens: Vec<(u32, u32, TokenKind)> = Vec::new();
        let mut at = 0u32;
        for token in tokenize(source, FrontmatterAllowed::Yes, Cpu::BASELINE) {
            let Some(end) = at.checked_add(token.len) else { break };
            tokens.push((at, end, token.kind));
            at = end;
        }
        let next_significant = |from: usize| {
            tokens.iter().enumerate().skip(from).find_map(|(i, token)| (!trivia(token.2)).then_some((i, token.2)))
        };
        let mut attribute: Option<u32> = None;
        let mut macro_bang = usize::MAX;
        let mut after_fn = false;
        let mut stack: Vec<Option<u32>> = Vec::new();
        let mut header = None;
        let mut statement = None;
        let mut item = false;
        for (i, &(start, end, kind)) in tokens.iter().enumerate() {
            if let Some(depth) = attribute.as_mut() {
                if kind == TokenKind::OpenBracket {
                    *depth += 1;
                } else if kind == TokenKind::CloseBracket {
                    *depth = depth.saturating_sub(1);
                    if *depth == 0 {
                        attribute = None;
                    }
                }
                classes.runs.push((start, end, Class::Attribute));
                continue;
            }
            let class = if kind == TokenKind::Whitespace {
                continue;
            } else if trivia(kind) {
                Class::Comment
            } else if let TokenKind::Literal { kind, .. } = kind {
                if matches!(kind, LiteralKind::Int { .. } | LiteralKind::Float { .. }) {
                    Class::Number
                } else {
                    Class::Str
                }
            } else if matches!(kind, TokenKind::Lifetime { .. } | TokenKind::RawLifetime) {
                Class::Lifetime
            } else if kind == TokenKind::Pound {
                let mut next = next_significant(i + 1);
                if let Some((bang, TokenKind::Bang)) = next {
                    next = next_significant(bang + 1);
                }
                if matches!(next, Some((_, TokenKind::OpenBracket))) {
                    attribute = Some(0);
                    Class::Attribute
                } else {
                    Class::Punct
                }
            } else if kind == TokenKind::Bang && i == macro_bang {
                Class::Macro
            } else if matches!(kind, TokenKind::Ident | TokenKind::RawIdent) {
                let Some(word) = source.get(index_of(start)..index_of(end)) else { break };
                item |= kind == TokenKind::Ident && ITEMS.contains(&word);
                let next = next_significant(i + 1);
                let next_kind = next.map(|(_, kind)| kind);
                // `name!` but not `name != x`: the `!` with no `=` right after it.
                let bang = next_kind == Some(TokenKind::Bang)
                    && next.is_some_and(|(it, _)| tokens.get(it + 1).map_or(true, |after| after.2 != TokenKind::Eq));
                let class = if bang {
                    macro_bang = next.map_or(usize::MAX, |(it, _)| it);
                    Class::Macro
                } else if KEYWORDS.contains(&word) {
                    Class::Keyword
                } else if after_fn || next_kind == Some(TokenKind::OpenParen) {
                    Class::Function
                } else if word.starts_with(|c: char| c.is_ascii_uppercase()) || PRIMITIVES.contains(&word) {
                    Class::Type
                } else {
                    Class::Plain
                };
                after_fn = word == "fn";
                class
            } else {
                after_fn = false;
                Class::Punct
            };
            if class != Class::Plain {
                classes.runs.push((start, end, class));
            }
            // Save the current innermost item even for ordinary blocks. Leaving a
            // block then restores it in constant time regardless of nesting depth.
            if matches!(kind, TokenKind::OpenBrace | TokenKind::CloseBrace | TokenKind::Semi) {
                let previous = header;
                if kind == TokenKind::OpenBrace {
                    stack.push(header);
                    if item {
                        header = statement;
                    }
                } else if kind == TokenKind::CloseBrace {
                    header = stack.pop().flatten();
                }
                if previous != header {
                    classes.headers.push((end, header));
                }
                statement = None;
                item = false;
            } else if !trivia(kind) && class != Class::Attribute {
                statement = statement.or(Some(start));
            }
        }
        stack.free();
        tokens.free();
    }
}

/// The keywords that make a braced body an item's: the scopes the frame shows the header of.
const ITEMS: &[&str] = &["enum", "fn", "impl", "macro_rules", "mod", "static", "struct", "trait", "union"];

#[test]
fn headers_follow_nested_items_and_tables() {
    with alloc = blaze_own::testing::heap().alloc() {
        let source = "impl Thing { #[attr] fn inner() { { x } } y } z";
        let byte = |word| super::tests::at(source, word, 0);
        let (x, y, z) = (byte("x"), byte("y"), byte("z"));
        let classes = Classes::of(&Rust, source.as_bytes());
        let x_header = classes.enclosing(None, x);
        let y_header = classes.enclosing(None, y);
        let z_header = classes.enclosing(None, z);
        classes.free();
        assert_eq!(x_header, Some(byte("fn")));
        assert_eq!(y_header, Some(0));
        assert_eq!(z_header, None);

        let source = "[table]\na.b.c = { x = [1,2], y = true }\n[next]\nvalue = 2";
        let byte = |word| super::tests::at(source, word, 0);
        let (y, literal, value) = (byte("y"), byte("true"), byte("value"));
        let classes = Classes::of(&Toml, source.as_bytes());
        let key_class = classes.at(y);
        let literal_class = classes.at(literal);
        let literal_header = classes.enclosing(None, literal);
        let value_header = classes.enclosing(None, value);
        classes.free();
        assert_eq!(key_class, Class::Function);
        assert_eq!(literal_class, Class::Keyword);
        assert_eq!(literal_header, Some(0));
        assert_eq!(value_header, Some(byte("[next]")));
    }
}
