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
//!
//! Inside a macro invocation's token tree (`pick!(usize::MAX)`, `pick![a.b]`, `pick!{ x::y }`),
//! punctuation is not guaranteed to be path or member syntax (a macro can pick `$b` out of
//! `$a:ident :: $b:ident` and emit it in scope), so every identifier inside a macro token tree
//! is classified conservatively as a [`Word::Head`].
//!
//! Callers pass the originating crate's [`Edition`] so edition-dependent tokens (such as `c"x"`
//! in 2015/2018 vs 2021+, or `try!(` in 2015) lex identically to the parser.

use blaze_id::ItemKey as LibKey;
use blaze_surface::Edition as SurfaceEdition;
use parser::{Edition, LexedStr, SyntaxKind};

/// Maps the front end's [`SurfaceEdition`] to [`parser::Edition`].
pub(super) const fn parser_edition(edition: SurfaceEdition) -> Edition {
    match edition {
        SurfaceEdition::E2015 => Edition::Edition2015,
        SurfaceEdition::E2018 => Edition::Edition2018,
        SurfaceEdition::E2021 => Edition::Edition2021,
        SurfaceEdition::E2024 => Edition::Edition2024,
    }
}

/// The parser [`Edition`] of `module`'s owning crate (falling back to [`Edition::CURRENT`] only
/// when a synthetic test source reports no crate edition).
pub(super) fn module_edition<'n, S: super::source::NamesSource<'n>>(names: S, module: LibKey) -> Edition {
    names.crate_of(module).and_then(|c| names.edition_of(c)).map_or(Edition::CURRENT, parser_edition)
}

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

/// Each word of the constant expression `text` lexed under `edition`, in order: names (heads
/// and tails, per the module's rules) and numbers. Nothing inside a literal, a lifetime or a
/// comment. Identifiers inside macro-invocation token trees are classified conservatively as
/// [`Word::Head`].
pub(super) fn words(edition: Edition, text: &str) -> impl Iterator<Item = Word<'_>> {
    words_with_macro(edition, text).map(|(w, _)| w)
}

/// Like [`words`], also reporting whether each yielded word lies inside a macro-invocation token
/// tree (`path!(...)`, `path![...]`, `path!{...}`).
pub(super) fn words_with_macro(edition: Edition, text: &str) -> impl Iterator<Item = (Word<'_>, bool)> {
    let lexed = LexedStr::new(edition, text);
    let mut i = 0;
    // Whether the significant token before is `::` or a lone `.`: the next name is a tail.
    let mut member = false;
    // The previous token when nothing came between: `::` and `..` are each two joint tokens.
    let mut joint: Option<SyntaxKind> = None;
    // Whether the previous significant token was an identifier that can end a macro path.
    let mut prev_ident = false;
    // Whether the previous significant token was `!` directly after such an identifier (`path!`).
    let mut after_macro_bang = false;
    // Nesting depth inside a macro invocation's token tree (`path!(...)`, `path![...]`,
    // `path!{...}`): punctuation inside a macro token tree need not be path/member syntax, so
    // identifiers inside are yielded conservatively as `Word::Head`.
    let mut macro_depth: u32 = 0;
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
            let was_ident = core::mem::replace(&mut prev_ident, false);
            let was_macro_bang = core::mem::replace(&mut after_macro_bang, false);
            if macro_depth > 0 {
                if kind.is_l_delimiter() {
                    macro_depth = macro_depth.saturating_add(1);
                } else if kind.is_r_delimiter() {
                    macro_depth -= 1;
                }
            } else if was_macro_bang && kind.is_l_delimiter() {
                macro_depth = 1;
            } else if kind == SyntaxKind::BANG && was_ident {
                after_macro_bang = true;
            }
            let in_macro = macro_depth > 0;
            // The second of two joint `:` (a third starts over).
            if kind == SyntaxKind::COLON && !in_macro {
                member = prev == Some(SyntaxKind::COLON) && !after_member;
            } else if kind == SyntaxKind::DOT && !in_macro {
                // A `.` joint to a `.` is a range (`..`, `..=`), after which a head starts.
                member = prev != Some(SyntaxKind::DOT);
            } else if matches!(kind, SyntaxKind::INT_NUMBER | SyntaxKind::FLOAT_NUMBER) {
                return text.get(range).map(|w| (Word::Number(w), in_macro));
            } else if kind == SyntaxKind::IDENT || kind == SyntaxKind::UNDERSCORE || kind.is_any_identifier() {
                prev_ident = kind == SyntaxKind::IDENT;
                let Some(w) = text.get(range) else { continue };
                let w = w.strip_prefix("r#").unwrap_or(w);
                return Some((if after_member && !in_macro { Word::Tail(w) } else { Word::Head(w) }, in_macro));
            }
        }
        None
    })
}

/// Every identifier of the constant expression `text` lexed under `edition`, head or tail: the
/// words that may name an item declared in a body (a superset: a tail is a member, but asking
/// it costs nothing and is never short of a name). Nothing inside a literal, a lifetime or a
/// comment, and no number.
pub(super) fn identifiers(edition: Edition, text: &str) -> impl Iterator<Item = &str> {
    words(edition, text).filter_map(Word::name)
}

#[cfg(test)]
mod tests {
    use parser::Edition;

    use super::{Word, words};

    fn all(text: &str) -> Vec<Word<'_>> {
        words(Edition::CURRENT, text).collect()
    }

    fn all_in(edition: Edition, text: &str) -> Vec<Word<'_>> {
        words(edition, text).collect()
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

    /// Regression for PR #3072 Codex review (P2): punctuation inside a macro invocation's token
    /// tree need not be path/member syntax (`pick!(usize::MAX)` can expand to `MAX`), so every
    /// identifier inside is classified conservatively as `Word::Head`, while non-macro `!`
    /// (`!(usize::MAX)`, `x != (usize::MAX)`, `if !(usize::MAX == 0)`) and code after the
    /// macro's closing delimiter still classify path/member tails accurately.
    #[test]
    fn macro_token_tree_identifiers_are_conservative_heads() {
        assert_eq!(all("pick!(usize::MAX)"), [Word::Head("pick"), Word::Head("usize"), Word::Head("MAX")]);
        assert_eq!(all("m::pick!(usize::MAX)"), [Word::Head("m"), Word::Tail("pick"), Word::Head("usize"), Word::Head("MAX")]);
        assert_eq!(all("pick![a.b]"), [Word::Head("pick"), Word::Head("a"), Word::Head("b")]);
        assert_eq!(all("pick! { x::y.z }"), [Word::Head("pick"), Word::Head("x"), Word::Head("y"), Word::Head("z")]);
        assert_eq!(
            all("pick!((usize::MAX), foo!(a::b)) + usize::MAX"),
            [Word::Head("pick"), Word::Head("usize"), Word::Head("MAX"), Word::Head("foo"), Word::Head("a"), Word::Head("b"), Word::Head("usize"), Word::Tail("MAX")],
        );
        assert_eq!(
            all("pick!(usize::MAX).len()"),
            [Word::Head("pick"), Word::Head("usize"), Word::Head("MAX"), Word::Tail("len")],
        );
        assert_eq!(all("!(usize::MAX)"), [Word::Head("usize"), Word::Tail("MAX")]);
        assert_eq!(all("x != (usize::MAX)"), [Word::Head("x"), Word::Head("usize"), Word::Tail("MAX")]);
        assert_eq!(
            all("if !(usize::MAX == 0)"),
            [Word::Head("if"), Word::Head("usize"), Word::Tail("MAX"), Word::Number("0")],
        );
    }

    /// Regression for PR #3072 Codex review (P2): `words` lexes using the originating crate's
    /// edition so edition-dependent tokens such as `c"x"` in 2015/2018 (split into identifier `c`
    /// plus string `"x"`) and `try!(...)` in 2015 match the parser's tokenization.
    #[test]
    fn source_edition_controls_c_string_and_try_lexing() {
        for old in [Edition::Edition2015, Edition::Edition2018] {
            assert_eq!(all_in(old, r#"pick!(c"x")"#), [Word::Head("pick"), Word::Head("c")]);
        }
        for modern in [Edition::Edition2021, Edition::Edition2024] {
            assert_eq!(all_in(modern, r#"pick!(c"x")"#), [Word::Head("pick")]);
        }
        assert_eq!(
            all_in(Edition::Edition2015, "try!(usize::MAX)"),
            [Word::Head("try"), Word::Head("usize"), Word::Head("MAX")],
        );
    }

    /// Raw identifiers in tails, chained/method turbofish, qualified `Self`, nested blocks,
    /// module qualifiers, and comments around `::` / `.` all classify path heads vs tails
    /// accurately, and `anon::named` / `anon::self_typed` agree with them.
    #[test]
    fn raw_tails_turbofish_self_and_nested_blocks() {
        use super::super::anon::{Named, named, self_typed};
        use blaze_typeck::Name;

        assert_eq!(all("usize::r#MAX"), [Word::Head("usize"), Word::Tail("MAX")]);
        assert_eq!(all("x.r#MAX"), [Word::Head("x"), Word::Tail("MAX")]);
        assert_eq!(all("Vec::<MAX>::new()"), [Word::Head("Vec"), Word::Head("MAX"), Word::Tail("new")]);
        assert_eq!(all("x.foo::<N>()"), [Word::Head("x"), Word::Tail("foo"), Word::Head("N")]);
        assert_eq!(all("foo::<{ N + 1 }>()"), [Word::Head("foo"), Word::Head("N"), Word::Number("1")]);
        assert_eq!(all("usize::/* c */MAX"), [Word::Head("usize"), Word::Tail("MAX")]);
        assert_eq!(all("x . /* c */ MAX"), [Word::Head("x"), Word::Tail("MAX")]);
        assert_eq!(all("a:/* c */:N"), [Word::Head("a"), Word::Head("N")]);
        assert_eq!(all("0..=usize::MAX"), [Word::Number("0"), Word::Head("usize"), Word::Tail("MAX")]);
        assert_eq!(all("1..MAX"), [Word::Number("1"), Word::Head("MAX")]);
        assert_eq!(all("self::MAX"), [Word::Head("self"), Word::Tail("MAX")]);
        assert_eq!(all("crate::MAX"), [Word::Head("crate"), Word::Tail("MAX")]);
        assert_eq!(all("super::MAX"), [Word::Head("super"), Word::Tail("MAX")]);

        let max_param = [(Name::of("MAX"), 0u32)];
        let ed = Edition::Edition2024;
        assert_eq!(named(ed, "usize::MAX", &max_param), Named { self_ty: false, param: false });
        assert_eq!(named(ed, "usize::r#MAX", &max_param), Named { self_ty: false, param: false });
        assert_eq!(named(ed, "r#MAX", &max_param), Named { self_ty: false, param: true });
        assert_eq!(named(ed, "Self::MAX", &max_param), Named { self_ty: true, param: false });
        assert_eq!(named(ed, "<Self as Tr>::MAX", &max_param), Named { self_ty: true, param: false });
        assert_eq!(named(ed, "Vec::<MAX>::new()", &max_param), Named { self_ty: false, param: true });
        assert_eq!(named(ed, "{ let x = 1; usize::MAX }", &max_param), Named { self_ty: false, param: false });
        assert_eq!(named(ed, "{ const A: usize = 1; A + MAX }", &max_param), Named { self_ty: false, param: true });

        assert!(self_typed(ed, r#""1".len()"#));
        assert!(self_typed(ed, "usize::MAX"));
        assert!(!self_typed(ed, "foo::<_>()"));
        assert!(!self_typed(ed, "1 + usize::MAX"));
    }

    #[test]
    fn named_by_macro_separates_direct_and_macro_arg_generic_params() {
        use super::super::anon::{Named, named, named_by_macro};
        use blaze_typeck::Name;

        let ed = Edition::Edition2024;
        let w_param = [(Name::of("W"), 0u32)];
        let zerocopy_expr = "crate::cryptocorrosion_derive_traits!(@struct_padding_check #[repr(transparent)] ([W; 4]))";
        let (outside, inside) = named_by_macro(ed, zerocopy_expr, &w_param);
        assert_eq!(outside, Named { self_ty: false, param: false }, "W only appears inside macro args");
        assert_eq!(inside, Named { self_ty: false, param: true }, "W is detected inside macro args");
        assert_eq!(named(ed, zerocopy_expr, &w_param), Named { self_ty: false, param: true });

        let direct_and_macro = "crate::pick!(0) + core::mem::size_of::<W>()";
        let (outside2, inside2) = named_by_macro(ed, direct_and_macro, &w_param);
        assert_eq!(outside2, Named { self_ty: false, param: true });
        assert_eq!(inside2, Named { self_ty: false, param: false });
    }
}
