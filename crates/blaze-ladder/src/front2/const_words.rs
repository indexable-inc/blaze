//! The words of a constant expression's text: THE ONE scan the front end reads a constant
//! written in a type or a body by before it is lowered (what it names, whether its type is a
//! function of the text alone). Every caller asks this module; none walks the bytes itself.
//!
//! The text is lexed by the parser's own lexer ([`parser::LexedStr`]), so what is not a word
//! of the program is never one here: the Reference, "Tokens", "Literals": a character, string,
//! byte, byte string, C string or raw string literal is one token, so a word written inside one
//! (`"MAX"`) names nothing; "Lifetimes and loop labels": `'a` is one token; "Comments": a
//! comment is whitespace. An integer or float literal is one token with its suffix (`1usize`,
//! "Integer literals": "INTEGER_LITERAL : ( DEC_LITERAL | .. ) SUFFIX_NO_E?"), a
//! [`Word::Number`], never a name.
//!
//! A name is a PATH HEAD unless it follows `::` or a lone `.`: the Reference, "Paths", "Paths
//! in expressions": a path is segments joined by `::`, and only its first segment is looked
//! up in scope; each later one is a member of what the segments before it resolve to (`MAX`
//! in `usize::MAX` is the associated constant of `usize`, never a generic parameter named
//! `MAX`). "Field access expressions" and "Method-call expressions": the word after `.` is a
//! field, a tuple index or a method of the receiver, again no name in scope. A `..` (or
//! `..=`) is a range, after which a head starts (`0..N`). In a qualified path `<T as Tr>::K`
//! the type `T` is a head and `K` a tail. A global path's first segment (`::core` in
//! `::core::u8::MAX`) follows `::` too: "Paths", "Path qualifiers", "`::`": it is resolved
//! from the extern prelude, never from the generic parameters in scope, so it is a tail.

use parser::{Edition, LexedStr, SyntaxKind};

/// One word of a constant expression's text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Word<'t> {
    /// An identifier or keyword (`_` included) that starts a path, read in scope: `N` in
    /// `N + 1`, `T` in `<T as Tr>::K`, `usize` in `usize::MAX`, `Self` in `Self::BITS`. A raw
    /// identifier is its name without `r#` (the Reference, "Identifiers": "the raw identifier
    /// `r#foo` .. is the same as the identifier `foo`").
    Head(&'t str),
    /// An identifier or keyword after `::` or `.`: a member of what comes before it (`MAX` in
    /// `usize::MAX`, `len` in `x.len()`), never a name in scope.
    Tail(&'t str),
    /// An integer or float literal, its suffix included (`1`, `1usize`, `0x1F_u8`, a tuple
    /// index `0`).
    Number(&'t str),
}

impl<'t> Word<'t> {
    /// The word's text when it is an identifier, head or tail; `None` for a number.
    pub(super) fn name(self) -> Option<&'t str> {
        match self {
            Word::Head(w) | Word::Tail(w) => Some(w),
            Word::Number(_) => None,
        }
    }
}

/// Each word of the constant expression `text`, in order: names (heads and tails, per the
/// module's rules) and numbers. Nothing inside a literal, a lifetime or a comment.
pub(super) fn words(text: &str) -> impl Iterator<Item = Word<'_>> {
    let lexed = LexedStr::new(Edition::CURRENT, text);
    let mut i = 0;
    // Whether the significant token before is `::` or a lone `.`: the next name is a tail.
    let mut member = false;
    // The previous token when nothing came between: `::` and `..` are each two joint tokens.
    let mut joint: Option<SyntaxKind> = None;
    core::iter::from_fn(move || {
        while i < lexed.len() {
            let (kind, range) = (lexed.kind(i), lexed.text_range(i));
            i += 1;
            if kind.is_trivia() {
                joint = None;
                continue;
            }
            let prev = joint.replace(kind);
            let after_member = core::mem::replace(&mut member, false);
            match kind {
                // The second of two joint `:` (a third starts over).
                SyntaxKind::COLON => member = prev == Some(SyntaxKind::COLON) && !after_member,
                // A `.` joint to a `.` is a range (`..`, `..=`), after which a head starts.
                SyntaxKind::DOT => member = prev != Some(SyntaxKind::DOT),
                SyntaxKind::INT_NUMBER | SyntaxKind::FLOAT_NUMBER => return text.get(range).map(Word::Number),
                k if k == SyntaxKind::IDENT || k == SyntaxKind::UNDERSCORE || k.is_any_identifier() => {
                    let Some(w) = text.get(range) else { continue };
                    let w = w.strip_prefix("r#").unwrap_or(w);
                    return Some(if after_member { Word::Tail(w) } else { Word::Head(w) });
                }
                _ => {}
            }
        }
        None
    })
}

/// Every identifier of the constant expression `text`, head or tail: the words that may name
/// an item declared in a body (a superset: a tail is a member, but asking it costs nothing and
/// is never short of a name). Nothing inside a literal, a lifetime or a comment, and no number.
pub(super) fn identifiers(text: &str) -> impl Iterator<Item = &str> {
    words(text).filter_map(Word::name)
}

#[cfg(test)]
mod tests {
    use super::{Word, words};

    fn all(text: &str) -> Vec<Word<'_>> {
        words(text).collect()
    }

    /// The cause of indexable-inc/blaze#3043: unsynn 0.3.0's `const MAX: usize = { usize::MAX }`.
    /// `MAX` after `::` is a member of `usize`, not the parameter `MAX`.
    #[test]
    fn a_path_tail_is_no_head() {
        assert_eq!(all("usize::MAX"), [Word::Head("usize"), Word::Tail("MAX")]);
        assert_eq!(all(":: core :: u8 :: MAX as usize"), [Word::Tail("core"), Word::Tail("u8"), Word::Tail("MAX"), Word::Head("as"), Word::Head("usize")]);
        assert_eq!(all("a:::N"), [Word::Head("a"), Word::Head("N")], "a third joint `:` is no separator");
        assert_eq!(all("<T as Tr>::K"), [Word::Head("T"), Word::Head("as"), Word::Head("Tr"), Word::Tail("K")]);
        assert_eq!(all("Self::BITS"), [Word::Head("Self"), Word::Tail("BITS")]);
        assert_eq!(all("size_of::<N>()"), [Word::Head("size_of"), Word::Head("N")]);
    }

    /// A field, tuple index or method after a lone `.` is a tail; after a range's `..` the
    /// next word is a head again.
    #[test]
    fn a_dot_makes_a_tail_and_a_range_does_not() {
        assert_eq!(all("x.len()"), [Word::Head("x"), Word::Tail("len")]);
        assert_eq!(all("x . MAX"), [Word::Head("x"), Word::Tail("MAX")]);
        assert_eq!(all("t.0"), [Word::Head("t"), Word::Number("0")]);
        assert_eq!(all("0..N"), [Word::Number("0"), Word::Head("N")]);
        assert_eq!(all("0..=N"), [Word::Number("0"), Word::Head("N")]);
        assert_eq!(all("a: :N"), [Word::Head("a"), Word::Head("N")], "two colons apart are no path separator");
    }

    /// Literals, lifetimes and comments hold no words; a number keeps its suffix; a raw
    /// identifier is its name.
    #[test]
    fn literals_lifetimes_and_comments_hold_no_words() {
        let (len, as_, usize_) = (Word::Tail("len"), Word::Head("as"), Word::Head("usize"));
        assert_eq!(all(r##"N + "MAX".len() + r#"N"#.len() + b"N".len() + c"N".len() + 'N' as usize + b'N' as usize"##), [Word::Head("N"), len, len, len, len, as_, usize_, as_, usize_]);
        assert_eq!(all("'a: loop { break 'a 1 }"), [Word::Head("loop"), Word::Head("break"), Word::Number("1")]);
        assert_eq!(all("/* MAX */ 1usize // N"), [Word::Number("1usize")]);
        assert_eq!(all("r#MAX + 0x1F_u8"), [Word::Head("MAX"), Word::Number("0x1F_u8")]);
        assert_eq!(all("_"), [Word::Head("_")]);
    }
}
