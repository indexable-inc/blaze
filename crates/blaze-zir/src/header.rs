//! [`impl_header`]: an impl's header read from its tokens, the one reader of it.
//!
//! The header is the text of an `impl` item from its first modifier to the end of its
//! signature, the body not included (an outline's `Item::signature`, its outer attributes
//! left out). It is read by tokens, not by text, so a line break where a space was (`for`,
//! `where` on their own lines) and the forms of the pinned nightly read as the plain ones:
//! `const impl<T> Trait for T` and `impl<T> const Trait for T` are both a const impl.

use blaze_own::{Alloc, cap::Vec};
use crate::{Guarded, scratch::vector};
use blaze_surface::{Edition, ImplFlags};
use parser::SyntaxKind::{
    self, COMMA, CONST_KW, ENUM_KW, FOR_KW, IDENT, IMPL_KW, IN_KW, L_ANGLE, L_BRACK, L_CURLY, L_PAREN,
    LIFETIME_IDENT, MINUS, POUND, R_ANGLE, R_BRACK, R_CURLY, R_PAREN, SEMICOLON, STRUCT_KW,
    TRAIT_KW, TYPE_KW, UNION_KW, UNSAFE_KW, WHERE_KW,
};

use crate::syntax::parser_edition;

/// An impl's header: its flags, its type and const parameters' names, the trait it implements
/// (none for an inherent impl), its self type, and any `by <expr>` trait delegation target,
/// each a slice of the header's text, trimmed.
#[derive(Debug)]
pub struct ImplHeader<'t, 'a> {
    pub flags: ImplFlags,
    /// The generic parameters' names, in order; lifetimes left out.
    pub params: Guarded<'a, Vec<&'t str>>,
    /// The trait's path, without a negative impl's `!`.
    pub trait_: Option<&'t str>,
    pub self_ty: &'t str,
    /// Optional trait delegation expression (`impl Trait for Wrapper by self.inner`).
    pub delegate_expr: Option<&'t str>,
}

/// Why a header did not read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HeaderError {
    /// The lexer refused the text, a modifier was invalid, or the tokens did not fit in scratch.
    Lex,
    /// No `impl` keyword after the modifiers.
    NoImpl,
    /// A `<`, `(`, `[` or `{` the text does not close.
    Unclosed,
    /// Nothing after `impl` (and `for`) for the self type.
    NoSelfType,
}

impl core::fmt::Display for HeaderError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            HeaderError::Lex => "the impl header contains invalid tokens or modifiers",
            HeaderError::NoImpl => "no `impl` after the header's modifiers",
            HeaderError::Unclosed => "the impl header leaves a bracket open",
            HeaderError::NoSelfType => "the impl header names no self type",
        })
    }
}

impl core::error::Error for HeaderError {}

/// A token of the header: its kind and where its text is.
#[derive(Clone, Copy)]
struct Tok {
    kind: SyntaxKind,
    start: usize,
    end: usize,
}

/// Both the trait separator `for` and contextual `by` need a complete type or bound
/// before them. In `impl dyn for<'a> Trait<'a>`, the `for` starts a binder.
struct TopClauseState {
    prev_top_kind: SyntaxKind,
    in_for_binder: bool,
    bound_lifetime: bool,
}

impl TopClauseState {
    fn new() -> Self {
        Self { prev_top_kind: IMPL_KW, in_for_binder: false, bound_lifetime: false }
    }

    fn ends_type_or_bound(&self, in_where: bool) -> bool {
        use SyntaxKind::{BANG, SELF_TYPE_KW, UNDERSCORE};
        matches!(
            self.prev_top_kind,
            IDENT | SELF_TYPE_KW | R_ANGLE | R_PAREN | R_BRACK | UNDERSCORE | BANG
        ) || self.bound_lifetime || (in_where && self.prev_top_kind == COMMA)
    }

    fn on_step(&mut self, was_top: bool, is_top: bool, kind: SyntaxKind, d: Delim) {
        if was_top && !is_top && d == Delim::OpenAngle && self.prev_top_kind == FOR_KW {
            self.in_for_binder = true;
        }
        if is_top {
            if !was_top && d == Delim::CloseAngle && self.in_for_binder {
                self.in_for_binder = false;
                self.bound_lifetime = false;
                self.prev_top_kind = FOR_KW;
            } else {
                self.bound_lifetime = kind == LIFETIME_IDENT
                    && matches!(self.prev_top_kind, SyntaxKind::PLUS | SyntaxKind::COLON);
                self.prev_top_kind =
                    if d == Delim::Arrow { SyntaxKind::THIN_ARROW } else { kind };
            }
        }
    }
}

/// Read the suffix after contextual `by`. Outside a turbofish, `<` and `>` may be
/// comparisons. A top-level semicolon or `where` ends the expression.
fn delegation_target<'t>(
    text: &'t str,
    lexed: &parser::LexedStr<'_>,
    edition: Edition,
    after_comma: bool,
    mut suffix: impl Iterator<Item = Tok>,
) -> Result<Option<&'t str>, HeaderError> {
    use SyntaxKind::{COLON, COLON2, EQ, PLUS};
    let Some(first) = suffix.next() else { return Ok(None) };
    if matches!(first.kind, COMMA | PLUS | SEMICOLON | WHERE_KW | R_ANGLE | R_PAREN | R_BRACK)
        || (after_comma && first.kind == COLON2)
        || (first.kind == COLON && (after_comma || !text.get(first.start..).ok_or(HeaderError::Lex)?.starts_with("::")))
    {
        return Ok(None);
    }
    let mut depth = Brackets::default();
    let mut last = first;
    let mut path_separator = false;
    let mut needs_rhs = false;
    for tok in core::iter::once(first).chain(suffix) {
        if depth.group == 0 && matches!(tok.kind, WHERE_KW | SEMICOLON) {
            if depth.angle != 0 || needs_rhs {
                return Err(HeaderError::Unclosed);
            }
            return Ok(text.get(first.start..last.end));
        }
        // After a comma, `by<T>: Copy` is another predicate. A qualified
        // expression such as `<T as Tr>::get(self)` has a double colon.
        if depth.is_top() && after_comma && matches!(first.kind, L_ANGLE | L_PAREN)
            && tok.kind == COLON && !(last.kind == COLON && last.end == tok.start)
            && !text.get(tok.start..).ok_or(HeaderError::Lex)?.starts_with("::")
        {
            return Ok(None);
        }
        // LexedStr splits `::`, `>>` and arrows into their individual punctuation.
        // Within `::<...>`, use the same nested type walk as the impl header.
        let d = delim(tok.kind, matches!(last.kind, MINUS | EQ) && last.end == tok.start);
        // A `>` outside the turbofish is an operator and needs a right operand.
        needs_rhs = depth.is_top() && d == Delim::CloseAngle;
        if depth.angle != 0 || (path_separator && tok.kind == L_ANGLE) {
            depth.step(d)
        } else {
            depth.step_group(d)
        }
        .map_err(|()| HeaderError::Unclosed)?;
        path_separator = tok.kind == COLON2
            || (tok.kind == COLON && last.kind == COLON && last.end == tok.start);
        last = tok;
    }
    if !depth.is_top() || needs_rhs {
        return Err(HeaderError::Unclosed);
    }
    if last.kind != R_CURLY {
        return Ok(text.get(first.start..last.end));
    }

    // A header can end in a block expression, and a whole item can end in overrides.
    // Let the grammar's expr_no_struct distinguish the two in this ambiguous case.
    use parser::{Extensions, OutlineStrStep, StrStep, TopEntryPoint};
    let input = lexed.to_input(parser_edition(edition));
    // An isolated item has no crate attributes from which to detect its extensions.
    let tokens = input.tokens().with_extensions(Extensions::ALL_BLAZE);
    let output = TopEntryPoint::SourceFile.parse_outline(tokens);
    let mut offset = 0usize;
    let mut nesting = 0usize;
    let mut end = None;
    let mut recovered = false;
    let complete = lexed.intersperse_trivia_outline(&output, &mut |step| match step {
        OutlineStrStep::Step(StrStep::Enter { kind }) => {
            if nesting > 0 || (kind == SyntaxKind::IMPL_DELEGATE && offset < first.start) {
                if let Some(next) = nesting.checked_add(1) {
                    nesting = next;
                } else {
                    recovered = true;
                }
            }
        }
        OutlineStrStep::Step(StrStep::Exit) => {
            if nesting > 0 {
                nesting -= 1;
                if nesting == 0 {
                    end = Some(offset);
                }
            }
        }
        OutlineStrStep::Step(StrStep::Token { text, .. }) | OutlineStrStep::Lazy { text, .. } => {
            if let Some(next) = offset.checked_add(text.len()) {
                offset = next;
            } else {
                recovered = true;
            }
        }
        OutlineStrStep::Step(StrStep::Error { msg, pos }) => {
            // A signature alone can end with the delegate's closing brace. Only
            // the absent impl body at that boundary is expected.
            recovered |= pos != last.end || msg != "expected `{` or `;`";
        }
    });
    if !complete || recovered {
        return Err(HeaderError::Unclosed);
    }
    let target = end.and_then(|end| text.get(first.start..end)).filter(|s| !s.is_empty());
    target.map(Some).ok_or(HeaderError::Unclosed)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GenericStart {
    Other,
    Type,
    Variance,
    Const,
}

fn is_colon_pair(tok: Tok, mut tail: impl Iterator<Item = Tok>) -> bool {
    tok.kind == SyntaxKind::COLON
        && tail.next().is_some_and(|next| next.kind == SyntaxKind::COLON && tok.end == next.start)
}

/// Both impl readers count the same parameters. Contextual modifiers are ordinary
/// names unless followed by a name, and raw identifiers never modify a parameter.
fn generic_start(
    kind: SyntaxKind,
    word: &str,
    mut tail: impl Iterator<Item = Tok>,
) -> Result<GenericStart, GenericsError> {
    let next = tail.next();
    let (start, after_name) = if kind == LIFETIME_IDENT {
        (GenericStart::Other, next)
    } else if !matches!(kind, IDENT | IN_KW | CONST_KW) {
        return Err(GenericsError::Lex);
    } else if next.is_some_and(|tok| tok.kind == IDENT) {
        if matches!(word, "in" | "out" | "inv") {
            (GenericStart::Variance, tail.next())
        } else if kind == CONST_KW || word == "comptime" {
            (GenericStart::Const, tail.next())
        } else {
            return Err(GenericsError::Lex);
        }
    } else if kind == IDENT {
        (GenericStart::Type, next)
    } else {
        return Err(GenericsError::Lex);
    };
    let following = after_name.map(|tok| tok.kind);
    if after_name.is_some_and(|tok| tok.kind == SyntaxKind::COLON && !is_colon_pair(tok, tail))
        || (start != GenericStart::Const && matches!(following, None | Some(COMMA | R_ANGLE)))
        || (matches!(start, GenericStart::Type | GenericStart::Variance)
            && following == Some(SyntaxKind::EQ))
    {
        Ok(start)
    } else {
        Err(GenericsError::Lex)
    }
}

/// Like the parser's `not_a_qualified_path`, prefer generics in `impl<T> ::m::S<T>`.
/// For other prefixes, only a joint `::` after the matching `>` rules out a list.
fn starts_generic_list(mut prefix: impl Iterator<Item = Tok> + Clone) -> bool {
    if prefix.next().map(|tok| tok.kind) != Some(L_ANGLE) {
        return false;
    }
    let mut tail = prefix.clone();
    let first = tail.next().map(|tok| tok.kind);
    if matches!(first, None | Some(R_ANGLE | POUND | CONST_KW | IN_KW)) {
        return true;
    }
    if matches!(first, Some(IDENT | LIFETIME_IDENT)) {
        let mut after_name = tail.next();
        if first == Some(IDENT) && after_name.is_some_and(|tok| tok.kind == IDENT) {
            after_name = tail.next();
        }
        if matches!(after_name.map(|tok| tok.kind), None | Some(R_ANGLE | COMMA | SyntaxKind::EQ))
            || after_name.is_some_and(|tok| tok.kind == SyntaxKind::COLON && !is_colon_pair(tok, tail))
        {
            return true;
        }
    }
    let mut depth = Brackets { group: 0, angle: 1 };
    let mut prev = None;
    while let Some(tok) = prefix.next() {
        let d = delim(tok.kind, prev == Some((MINUS, tok.start)));
        if depth.step(d).is_err() {
            return true;
        }
        if depth.is_top() {
            return !prefix.next().is_some_and(|first| is_colon_pair(first, prefix));
        }
        prev = Some((tok.kind, tok.end));
    }
    true
}

/// The header `text` of an impl item read in `edition`, its parameter names in `alloc`.
pub fn impl_header<'t, 'a>(
    text: &'t str,
    edition: Edition,
) -> Result<ImplHeader<'t, 'a>, HeaderError> using alloc: Alloc<'a> {
    if u32::try_from(text.len()).is_err() {
        return Err(HeaderError::Lex);
    }
    let lexed = parser::LexedStr::new(parser_edition(edition), text);
    if lexed.errors().next().is_some() {
        return Err(HeaderError::Lex);
    }
    let mut toks = vector::<Tok>(alloc);
    let mut offset = 0usize;
    for i in 0..lexed.len() {
        let start = offset;
        offset = offset.checked_add(lexed.text_len(i)).ok_or(HeaderError::Lex)?;
        let kind = lexed.kind(i);
        if !kind.is_trivia() && toks.try_push(Tok { kind, start, end: offset }).is_err() {
            return Err(HeaderError::Lex);
        }
    }
    let word = |tok: &Tok| text.get(tok.start..tok.end).unwrap_or("");
    let mut flags = ImplFlags::NONE;
    let mut at = 0;
    // `default`, `unsafe` and `const` before `impl`, in any order rustc's parser takes.
    loop {
        match toks.get(at) {
            Some(tok) if tok.kind == UNSAFE_KW => flags = flags.union(ImplFlags::UNSAFE),
            Some(tok) if tok.kind == CONST_KW => flags = flags.union(ImplFlags::CONST),
            Some(tok) if tok.kind == IDENT && word(tok) == "default" => {
                flags = flags.union(ImplFlags::DEFAULT);
            }
            Some(_) | None => break,
        }
        at += 1;
    }
    if toks.get(at).map(|it| it.kind) != Some(IMPL_KW) {
        return Err(HeaderError::NoImpl);
    }
    at += 1;
    let mut params = vector::<&'t str>(alloc);
    if starts_generic_list(toks.iter().skip(at).copied()) {
        // Params tracks the inner delimiters, so its End is the list's own '>'.
        let mut walk = Params::new();
        at += 1;
        loop {
            let i = at;
            let tok = *toks.get(i).ok_or(HeaderError::Unclosed)?;
            at += 1;
            match walk.next(tok.kind, tok_delim(&toks, i, &tok)) {
                ParamTok::Start => {
                    let tail = toks.iter().skip(at).copied();
                    let start = generic_start(tok.kind, word(&tok), tail)
                        .map_err(|_| HeaderError::Lex)?;
                    let name = if matches!(start, GenericStart::Variance | GenericStart::Const) {
                        toks.get(i + 1).filter(|it| it.kind == IDENT).map(word)
                    } else {
                        (tok.kind == IDENT).then(|| word(&tok))
                    };
                    if let Some(name) = name {
                        if params.try_push(name).is_err() {
                            return Err(HeaderError::Lex);
                        }
                    }
                }
                ParamTok::Unclosed => return Err(HeaderError::Unclosed),
                ParamTok::Inside => {}
                ParamTok::End => break,
            }
        }
    }
    if toks.get(at).map(|it| it.kind) == Some(CONST_KW) {
        flags = flags.union(ImplFlags::CONST);
        at += 1;
    }
    // The trait ends at a depth-0 `for` after a complete type; the self type at contextual `by` (when a
    // trait impl already has a self type), `where`, `{`, or `;`.
    let mut depth = Brackets::default();
    let mut split = None;
    let mut end = toks.len();
    let mut delegate_expr = None;
    let mut in_where = false;
    let mut top_state = TopClauseState::new();
    for (i, tok) in toks.iter().enumerate().skip(at) {
        let kind = tok.kind;
        let was_top = depth.is_top();
        if was_top {
            if kind == FOR_KW && split.is_none() && i > at && top_state.ends_type_or_bound(false) {
                split = Some(i);
            } else if split.is_some()
                && kind == IDENT
                && word(tok) == "by"
                && top_state.ends_type_or_bound(in_where)
            {
                delegate_expr = delegation_target(
                    text, &lexed, edition, top_state.prev_top_kind == COMMA,
                    toks.get(i + 1..).ok_or(HeaderError::Lex)?.iter().copied(),
                )?;
                if delegate_expr.is_some() {
                    end = end.min(i);
                    break;
                }
            } else if kind == WHERE_KW && split.is_some() {
                end = end.min(i);
                in_where = true;
            } else if matches!(kind, WHERE_KW | L_CURLY | SEMICOLON) {
                end = end.min(i);
                break;
            }
        }
        let d = tok_delim(&toks, i, tok);
        depth.step(d).map_err(|()| HeaderError::Unclosed)?;
        top_state.on_step(was_top, depth.is_top(), kind, d);
    }
    if !depth.is_top() {
        return Err(HeaderError::Unclosed);
    }
    let span = |from: usize, to: usize| -> Option<&'t str> {
        let span = toks.get(from..to)?;
        text.get(span.first()?.start..span.last()?.end).map(str::trim)
    };
    let (trait_, self_ty) = match split {
        Some(split) => {
            // Only a trait before `for` can be negated. In `impl !`, the bang
            // itself is the self type, even when the outline ends there.
            let post_unsafe = toks.get(at).is_some_and(|tok| tok.kind == UNSAFE_KW);
            let bang = at + usize::from(post_unsafe);
            if bang + 1 < split && toks.get(bang).is_some_and(|tok| tok.kind == SyntaxKind::BANG) {
                if post_unsafe {
                    flags = flags.union(ImplFlags::UNSAFE);
                }
                flags = flags.union(ImplFlags::NEGATIVE);
                at = bang + 1;
            }
            (span(at, split), span(split + 1, end))
        }
        None => (None, span(at, end)),
    };
    let self_ty = self_ty.ok_or(HeaderError::NoSelfType)?;
    Ok(ImplHeader { flags, params: params.freeze(), trait_, self_ty, delegate_expr })
}

/// Extract the optional `by <expr>` trait delegation target from an
/// `impl` header or full `impl` item text.
///
/// Returns `None` immediately without lexing when `"by"` does not appear in `text`.
pub fn impl_delegate_expr<'t>(text: &'t str, edition: Edition) -> Option<&'t str> {
    if u32::try_from(text.len()).is_err() || !text.contains("by") {
        return None;
    }
    let lexed = parser::LexedStr::new(parser_edition(edition), text);
    if lexed.errors().next().is_some() {
        return None;
    }
    let mut offset = 0usize;
    let mut depth = Brackets::default();
    let mut prev: Option<(SyntaxKind, usize)> = None;
    let mut seen_impl = false;
    let mut seen_for = false;
    let mut in_where = false;
    let mut top_state = TopClauseState::new();

    for i in 0..lexed.len() {
        let start = offset;
        let len = lexed.text_len(i);
        offset = offset.checked_add(len)?;
        let kind = lexed.kind(i);
        if kind.is_trivia() {
            continue;
        }
        let d = delim(kind, prev == Some((MINUS, start)));
        prev = Some((kind, offset));
        let word = text.get(start..offset).unwrap_or("");
        let was_top = depth.is_top();
        if was_top {
            if !seen_impl {
                if kind == IMPL_KW {
                    seen_impl = true;
                }
            } else if !seen_for {
                if kind == FOR_KW && top_state.ends_type_or_bound(false) {
                    seen_for = true;
                } else if matches!(kind, WHERE_KW | L_CURLY | SEMICOLON) {
                    return None;
                }
            } else if kind == WHERE_KW {
                in_where = true;
            } else if matches!(kind, L_CURLY | SEMICOLON) {
                return None;
            } else if kind == IDENT && word == "by" && top_state.ends_type_or_bound(in_where) {
                let mut end = offset;
                let suffix = (i + 1..lexed.len()).filter_map(|j| {
                    let start = end;
                    end = end.checked_add(lexed.text_len(j))?;
                    let kind = lexed.kind(j);
                    (!kind.is_trivia()).then_some(Tok { kind, start, end })
                });
                match delegation_target(text, &lexed, edition, top_state.prev_top_kind == COMMA, suffix) {
                    Ok(Some(target)) => return Some(target),
                    Ok(None) => {}
                    Err(_) => return None,
                }
            }
        }
        if depth.step(d).is_err() {
            return None;
        }
        // A closing delimiter completes the type even when the opener was its first token.
        top_state.on_step(was_top, depth.is_top(), kind, d);
    }
    None
}

/// Why an item's generic parameters could not be read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum GenericsError {
    /// The lexer refused the text or a parameter modifier was invalid.
    Lex,
    /// A `<`, `(`, `[` or `{` the text does not close.
    Unclosed,
    /// No `struct`, `enum`, `union`, `trait` or `type` (and a name after it) at the item's
    /// own depth: not an item of a kind that declares generics here.
    NoKeyword,
    /// More lifetime parameters than a `u16` counts.
    TooMany,
}

impl core::fmt::Display for GenericsError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            GenericsError::Lex => "the item contains invalid tokens or parameter modifiers",
            GenericsError::Unclosed => "the item's text leaves a bracket open",
            GenericsError::NoKeyword => {
                "no `struct`, `enum`, `union`, `trait` or `type` and a name in the item's text"
            }
            GenericsError::TooMany => {
                "an item declaring more lifetime parameters than a u16 counts"
            }
        })
    }
}

impl core::error::Error for GenericsError {}

/// How many lifetime parameters the generics of the struct, enum, union, trait, trait alias,
/// type alias or associated type whose whole text (attributes included: an outline's
/// `Item::range`, a member's text, an expansion's tokens alike) is `text` declare (D155): the
/// `'a` of `<'a, 'b: 'a, T, const N: usize>`, two. Read by tokens, as [`impl_header`] reads an
/// impl's: outer attributes skipped, the first item keyword at depth 0 (a visibility's
/// `pub(crate)` is a bracket and skipped), its name, then each parameter of the `<..>` right
/// after the name that starts with a lifetime. A lifetime in a default (`T = Foo<'static>`),
/// a bound (`T: 'a`), a where clause or a `for<'x>` binder is no parameter: it is not at the
/// start of one. A parameter's own outer attributes are before its start
/// (`#[rustc_assert_variance(covariant)] 'a`: std's `MutexGuard`; `#[may_dangle] 'a`), so the
/// walk is still at a parameter's start after each (the one walk of a generics list,
/// [`Params`], as [`impl_header`] reads its names). No `<` after the name: zero. One pass over
/// the tokens as the lexer gives them, nothing kept (rule 11): the walk stops at the generics'
/// closing `>`.
pub fn declared_lifetimes(text: &str, edition: Edition) -> Result<u16, GenericsError> {
    /// Where the walk is.
    #[derive(Clone, Copy)]
    enum At {
        /// Before the item keyword, `group` token-tree brackets in (an attribute's, a visibility's).
        /// Angle brackets `<` / `>` never count while seeking the item keyword.
        Seek { group: usize },
        /// After the keyword: its name next. `union`: the keyword was the contextual
        /// `union`, which an identifier after it confirms (else it was a name, and the walk
        /// goes on seeking).
        Name { union: bool },
        /// After the name: its `<`, or no generics.
        Open,
        /// In the generics: the list's own walk is `params` ([`Params`]).
        In,
    }
    if u32::try_from(text.len()).is_err() {
        return Err(GenericsError::Lex);
    }
    let lexed = parser::LexedStr::new(parser_edition(edition), text);
    if lexed.errors().next().is_some() {
        return Err(GenericsError::Lex);
    }
    let mut state = At::Seek { group: 0 };
    let mut params = Params::new();
    let mut count = 0u16;
    // The token before, for a `->`'s `>` (no bracket: [`delim`]'s rule).
    let mut prev: Option<(SyntaxKind, usize)> = None;
    let mut offset = 0usize;
    for i in 0..lexed.len() {
        let (start, kind) = (offset, lexed.kind(i));
        offset = offset.checked_add(lexed.text_len(i)).ok_or(GenericsError::Lex)?;
        if kind.is_trivia() {
            continue;
        }
        let d = delim(kind, prev == Some((MINUS, start)));
        prev = Some((kind, offset));
        let word = text.get(start..offset).unwrap_or("");
        state = match state {
            At::Name { .. } if kind == IDENT => At::Open,
            At::Name { union: false } => return Err(GenericsError::NoKeyword),
            // `union` was a name: this token is seeked over like any other.
            At::Name { union: true } | At::Seek { .. } => {
                let mut brackets = Brackets {
                    group: match state {
                        At::Seek { group } => group,
                        At::Name { .. } | At::Open | At::In => 0,
                    },
                    angle: 0,
                };
                if brackets.group == 0
                    && matches!(kind, STRUCT_KW | ENUM_KW | TRAIT_KW | TYPE_KW | UNION_KW)
                {
                    At::Name { union: false }
                } else if brackets.group == 0 && kind == IDENT && word == "union" {
                    At::Name { union: true }
                } else {
                    brackets.step_group(d).map_err(|()| GenericsError::Unclosed)?;
                    At::Seek { group: brackets.group }
                }
            }
            At::Open if kind == L_ANGLE => At::In,
            At::Open => return Ok(0),
            At::In => {
                match params.next(kind, d) {
                    ParamTok::Start if kind == LIFETIME_IDENT => {
                        count = count.checked_add(1).ok_or(GenericsError::TooMany)?
                    }
                    ParamTok::End => return Ok(count),
                    ParamTok::Unclosed => return Err(GenericsError::Unclosed),
                    ParamTok::Start | ParamTok::Inside => {}
                }
                At::In
            }
        };
    }
    match state {
        At::Open => Ok(0),
        At::In => Err(GenericsError::Unclosed),
        At::Seek { group } if group > 0 => Err(GenericsError::Unclosed),
        At::Seek { .. } | At::Name { .. } => Err(GenericsError::NoKeyword),
    }
}

/// Bitmask of an `impl` item's type/const generic parameter indices (`0..64`, lifetimes omitted,
/// matching `impl_header`'s `params` / `PNode::Param(p)` numbering) marked `#[may_dangle]`
/// (RFC 1327, e.g. `unsafe impl<#[may_dangle] T: ?Sized, A: Allocator> Drop for Arc<T, A>` ->
/// bit 0 set). Only an unsafe impl can opt out of strict drop checking.
pub fn impl_may_dangle_params(text: &str, edition: Edition) -> Result<u64, GenericsError> {
    #[derive(Clone, Copy)]
    enum At {
        Seek { group: usize },
        Open,
        In,
    }
    if u32::try_from(text.len()).is_err() {
        return Err(GenericsError::Lex);
    }
    let lexed = parser::LexedStr::new(parser_edition(edition), text);
    if lexed.errors().next().is_some() {
        return Err(GenericsError::Lex);
    }
    let mut state = At::Seek { group: 0 };
    let mut params = Params::new();
    let tokens_from = |start| {
        (start..lexed.len()).filter(|&j| !lexed.kind(j).is_trivia()).map(|j| {
            let range = lexed.text_range(j);
            Tok { kind: lexed.kind(j), start: range.start, end: range.end }
        })
    };
    let mut mask = 0u64;
    let mut param_idx = 0u32;
    let mut unsafe_impl = false;
    let mut has_may_dangle = false;
    let mut prev: Option<(SyntaxKind, usize)> = None;
    let mut offset = 0usize;
    for i in 0..lexed.len() {
        let (start, kind) = (offset, lexed.kind(i));
        offset = offset.checked_add(lexed.text_len(i)).ok_or(GenericsError::Lex)?;
        if kind.is_trivia() {
            continue;
        }
        let d = delim(kind, prev == Some((MINUS, start)));
        prev = Some((kind, offset));
        let word = text.get(start..offset).unwrap_or("");
        state = match state {
            At::Seek { group } => {
                if group == 0 && kind == IMPL_KW {
                    At::Open
                } else {
                    if group == 0 {
                        unsafe_impl = kind == UNSAFE_KW
                            || (unsafe_impl && (kind == CONST_KW || (kind == IDENT && word == "default")));
                    }
                    let mut brackets = Brackets { group, angle: 0 };
                    brackets.step_group(d).map_err(|()| GenericsError::Unclosed)?;
                    At::Seek { group: brackets.group }
                }
            }
            At::Open => {
                if !starts_generic_list(tokens_from(i)) {
                    return Ok(0);
                }
                At::In
            }
            At::In => {
                // Inspect the entire attribute at its own opening bracket. The next
                // two non-trivia tokens must be exactly the bare name and the close.
                if unsafe_impl && params.pound && kind == L_BRACK {
                    let mut tail = (i + 1..lexed.len()).filter(|&j| !lexed.kind(j).is_trivia());
                    if let Some(name) = tail.next() {
                        has_may_dangle |= lexed.kind(name) == IDENT
                            && lexed.text(name) == "may_dangle"
                            && tail.next().is_some_and(|j| lexed.kind(j) == R_BRACK);
                    }
                } else if kind == COMMA && params.depth.is_top() {
                    has_may_dangle = false;
                }
                match params.next(kind, d) {
                    ParamTok::End => return Ok(mask),
                    ParamTok::Unclosed => return Err(GenericsError::Unclosed),
                    ParamTok::Start => {
                        let start = generic_start(kind, word, tokens_from(i + 1))?;
                        if matches!(start, GenericStart::Type | GenericStart::Variance)
                            && has_may_dangle && param_idx < 64
                        {
                            mask |= 1u64 << param_idx;
                        }
                        if start != GenericStart::Other {
                            param_idx = param_idx.saturating_add(1);
                        }
                        has_may_dangle = false;
                        At::In
                    }
                    ParamTok::Inside => At::In,
                }
            }
        };
    }
    match state {
        At::Seek { group } if group > 0 => Err(GenericsError::Unclosed),
        At::Seek { .. } => Err(GenericsError::NoKeyword),
        At::Open => Ok(0),
        At::In => Err(GenericsError::Unclosed),
    }
}

/// Balanced delimiter depth (rule 30: the one counter every reader in this file shares).
///
/// `group` counts Rust token-tree delimiters `( ) [ ] { }`, which are always balanced — inside
/// outer attributes (`#[debug("..", match x { A => 1 })]`), visibilities (`pub(...)`), const
/// generic expressions (`{ if a > b { 1 } else { 0 } }`), and parenthesized types alike.
/// `angle` counts `< >` strictly at `group == 0`: comparisons, shifts, fat arrows (`=>`), and
/// nested generics inside any `( ) [ ] { }` group never open or close an outer angle bracket.
#[derive(Clone, Copy, Default)]
struct Brackets {
    group: usize,
    angle: usize,
}

impl Brackets {
    fn is_top(&self) -> bool {
        self.group == 0 && self.angle == 0
    }

    /// Updates only token-tree group depth (`( ) [ ] { }`), ignoring `<`, `>`, and `->`.
    fn step_group(&mut self, d: Delim) -> Result<(), ()> {
        match d {
            Delim::OpenGroup => self.group = self.group.checked_add(1).ok_or(())?,
            Delim::CloseGroup => self.group = self.group.checked_sub(1).ok_or(())?,
            Delim::OpenAngle | Delim::CloseAngle | Delim::Arrow | Delim::Other => {}
        }
        Ok(())
    }

    /// Updates group depth everywhere and angle depth strictly when `group == 0`.
    fn step(&mut self, d: Delim) -> Result<(), ()> {
        match d {
            Delim::OpenGroup => self.group = self.group.checked_add(1).ok_or(())?,
            Delim::CloseGroup => self.group = self.group.checked_sub(1).ok_or(())?,
            Delim::OpenAngle if self.group == 0 => self.angle = self.angle.checked_add(1).ok_or(())?,
            Delim::CloseAngle if self.group == 0 => {
                self.angle = self.angle.checked_sub(1).ok_or(())?
            }
            Delim::OpenAngle | Delim::CloseAngle | Delim::Arrow | Delim::Other => {}
        }
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Delim {
    OpenGroup,
    CloseGroup,
    OpenAngle,
    CloseAngle,
    /// The `>` of a `->` or `=>`: no bracket.
    Arrow,
    Other,
}

fn delim(kind: SyntaxKind, arrow_prefix: bool) -> Delim {
    if matches!(kind, L_PAREN | L_BRACK | L_CURLY) {
        Delim::OpenGroup
    } else if matches!(kind, R_PAREN | R_BRACK | R_CURLY) {
        Delim::CloseGroup
    } else if kind == L_ANGLE {
        Delim::OpenAngle
    } else if kind == R_ANGLE && arrow_prefix {
        Delim::Arrow
    } else if kind == R_ANGLE {
        Delim::CloseAngle
    } else {
        Delim::Other
    }
}

/// What token `i` does to the delimiter depth: `(` `[` `{` open groups, `<` opens an angle at
/// `group == 0`, their pairs close, and a `>` right after a `-` is an arrow.
fn tok_delim(toks: &[Tok], i: usize, tok: &Tok) -> Delim {
    let prev_minus_adjacent = i.checked_sub(1).and_then(|j| toks.get(j))
        .is_some_and(|prev| prev.kind == MINUS && prev.end == tok.start);
    delim(tok.kind, prev_minus_adjacent)
}

/// What one token of a generics list is to its parameters ([`Params::next`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ParamTok {
    /// The first token of a parameter, after its own outer attributes: a lifetime, a type
    /// parameter's name, a const parameter's `const`.
    Start,
    /// Any other token inside the list: a parameter's own attribute, its bounds, its default,
    /// a comma.
    Inside,
    /// The list's closing `>`.
    End,
    /// A closing group delimiter with no matching opener inside the list.
    Unclosed,
}

/// THE ONE WALK of a generics list's parameters (rule 30), used by every reader of one in this
/// file ([`impl_header`]'s names, [`declared_lifetimes`]'s count, [`impl_may_dangle_params`]):
/// which token starts a parameter. A parameter starts after the list's `<` or a comma at the
/// list's own depth, and its own outer attributes are before its start, stepped over (std's
/// `unsafe impl<#[may_dangle] T, A: Allocator> Drop for Vec<T, A>`, `MutexGuard<
/// #[rustc_assert_variance(covariant)] 'a, ..>`; several, and brackets or `=>` inside one,
/// alike). Fed every non-trivia token after the `<`, with its [`Delim`]; nothing kept but the
/// depths.
struct Params {
    /// Delimiters open inside the list (`group` for `() [] {}`, `angle` for `< >` at `group == 0`).
    depth: Brackets,
    /// The next token starts a parameter (or its attributes).
    first: bool,
    /// Saw `#` at a parameter's start; an immediate `[` enters an outer attribute.
    pound: bool,
    /// Inside a parameter's own attribute: its `[..]` is open (`depth.group` counts its brackets).
    attr: bool,
}

impl Params {
    /// The walk right after the list's `<`.
    fn new() -> Params {
        Params { depth: Brackets::default(), first: true, pound: false, attr: false }
    }

    /// What the token of `kind`, doing `d` to the delimiter depth, is to the parameters.
    fn next(&mut self, kind: SyntaxKind, d: Delim) -> ParamTok {
        if self.attr {
            if self.depth.step_group(d).is_err() {
                return ParamTok::Unclosed;
            }
            if self.depth.group == 0 {
                // The attribute's `]`: the parameter still starts next.
                self.attr = false;
            }
            return ParamTok::Inside;
        }
        if self.depth.is_top() && d == Delim::CloseAngle {
            return ParamTok::End;
        }
        if self.first && self.depth.is_top() && kind == POUND {
            self.pound = true;
            return ParamTok::Inside;
        }
        if self.first && self.pound && self.depth.is_top() && kind == L_BRACK {
            self.pound = false;
            self.depth.group = 1;
            self.attr = true;
            return ParamTok::Inside;
        }
        self.pound = false;
        let start = self.first && kind != COMMA;
        self.first = false;
        if self.depth.step(d).is_err() {
            return ParamTok::Unclosed;
        }
        if kind == COMMA && self.depth.is_top() {
            self.first = true;
        }
        if start { ParamTok::Start } else { ParamTok::Inside }
    }
}

#[cfg(test)]
mod tests {
    use super::{
        Edition, GenericsError, HeaderError, impl_delegate_expr, impl_header, impl_may_dangle_params,
    };

    #[test]
    fn may_dangle_skips_qualified_self_types() {
        for src in ["impl <T as Tr>::Assoc {}", "unsafe impl Drop for <T as Tr>::Assoc {}"] {
            assert_eq!(impl_may_dangle_params(src, Edition::E2024), Ok(0), "{src}");
        }
    }

    #[test]
    fn refined_qualified_self_type_is_not_a_generic_list() -> Result<(), HeaderError> {
        let alloc = blaze_own::testing::heap().alloc();
        for (src, ty) in [
            ("impl <T as Tr>::Assoc {}", "<T as Tr>::Assoc"),
            ("impl <fn() -> Vec<T> as Tr>::Assoc {}", "<fn() -> Vec<T> as Tr>::Assoc"),
            ("impl <u8 is 1 as Tr>::Assoc {}", "<u8 is 1 as Tr>::Assoc"),
            ("impl <u8 is ::m::LIMIT as Tr>::Assoc {}", "<u8 is ::m::LIMIT as Tr>::Assoc"),
        ] {
            let header = with alloc = alloc { impl_header(src, Edition::E2024)? };
            assert!(header.params.is_empty(), "{src}");
            assert_eq!(header.self_ty, ty, "{src}");
            assert_eq!(impl_may_dangle_params(src, Edition::E2024), Ok(0), "{src}");
        }
        Ok(())
    }

    #[test]
    fn impl_generics_precede_absolute_paths() -> Result<(), HeaderError> {
        let alloc = blaze_own::testing::heap().alloc();
        for (src, trait_path, self_ty, mask) in [
            ("impl<T> ::m::Holder<T> {}", None, "::m::Holder<T>", 0),
            ("unsafe impl<#[may_dangle] T> ::m::Drop for S<T>", Some("::m::Drop"), "S<T>", 1),
        ] {
            let header = with alloc = alloc { impl_header(src, Edition::E2024)? };
            assert_eq!(header.params.as_slice(), &["T"], "{src}");
            assert_eq!(header.trait_, trait_path, "{src}");
            assert_eq!(header.self_ty, self_ty, "{src}");
            assert_eq!(impl_may_dangle_params(src, Edition::E2024), Ok(mask), "{src}");
        }
        Ok(())
    }

    #[test]
    fn generic_bound_can_start_with_an_absolute_path() -> Result<(), HeaderError> {
        let alloc = blaze_own::testing::heap().alloc();
        for src in ["impl<T: ::m::Tr> Holder<T>", "impl<out T: ::m::Tr> Holder<T>"] {
            let header = with alloc = alloc { impl_header(src, Edition::E2024)? };
            assert_eq!(header.params.as_slice(), &["T"], "{src}");
            assert_eq!(header.self_ty, "Holder<T>", "{src}");
        }
        Ok(())
    }

    #[test]
    fn impl_readers_reject_truncated_generic_lists() {
        let alloc = blaze_own::testing::heap().alloc();
        for src in ["impl<", "impl<T", "impl<'a", "impl<out T"] {
            let header = with alloc = alloc { impl_header(src, Edition::E2024) };
            assert_eq!(header.err(), Some(HeaderError::Unclosed), "{src}");
            assert_eq!(
                impl_may_dangle_params(src, Edition::E2024),
                Err(GenericsError::Unclosed),
                "{src}",
            );
        }
    }

    #[test]
    fn may_dangle_validates_modifiers_before_granting_exemptions() {
        let alloc = blaze_own::testing::heap().alloc();
        for src in [
            "impl<foo T> Holder<T>",
            "impl<out inv T> Holder<T>",
            "impl<fn() -> T>",
            "impl<T as Tr>: :Assoc {}",
            "unsafe impl<'a = 'b> Drop for S<'a>",
            "unsafe impl<#[may_dangle] foo T> Drop for S<T>",
            "unsafe impl<#[may_dangle] r#inv T> Drop for S<T>",
            "unsafe impl<#[may_dangle] out inv T> Drop for S<T>",
            "unsafe impl<#[may_dangle] out in T> Drop for S<T>",
            "unsafe impl<#[may_dangle] out T::Assoc> Drop for S<T>",
            "unsafe impl<#[may_dangle] T::Assoc> Drop for S<T>",
            "unsafe impl<#[may_dangle] T, 'a::b> Drop for S<T>",
            "unsafe impl<#[may_dangle] comptime T> Drop for S<T>",
            "unsafe impl<#[may_dangle] T, foo U> Drop for S<T, U>",
            "unsafe impl<#[may_dangle] T, mut U> Drop for S<T, U>",
            "unsafe impl<#[may_dangle] T, 'a foo U> Drop for S<T, U>",
        ] {
            let header = with alloc = alloc { impl_header(src, Edition::E2024) };
            assert_eq!(header.err(), Some(HeaderError::Lex), "{src}");
            assert_eq!(impl_may_dangle_params(src, Edition::E2024), Err(GenericsError::Lex), "{src}");
        }
        for src in [
            "unsafe impl<#[may_dangle] out T> Drop for S<T>",
            "unsafe impl<#[may_dangle] inv T> Drop for S<T>",
            "unsafe impl<#[may_dangle] T: ::m::Bound> Drop for S<T>",
            "unsafe impl<#[may_dangle] out T: ::m::Bound> Drop for S<T>",
        ] {
            let header = with alloc = alloc { impl_header(src, Edition::E2024) };
            assert!(header.is_ok(), "{src}");
            assert_eq!(impl_may_dangle_params(src, Edition::E2024), Ok(1), "{src}");
        }
    }

    #[test]
    fn may_dangle_requires_unsafe_and_a_bare_attribute() {
        let mask = |src: &str| impl_may_dangle_params(src, Edition::E2024);
        for src in [
            "impl<#[may_dangle] T> Drop for S<T>",
            "#[attr(unsafe)] impl<#[may_dangle] T> Drop for S<T>",
            "unsafe impl<#[rustfmt::may_dangle] T> Drop for S<T>",
            "unsafe impl<#[foo::may_dangle] T> Drop for S<T>",
            "unsafe impl<#[::may_dangle] T> Drop for S<T>",
            "unsafe impl<#[may_dangle::x] T> Drop for S<T>",
            "unsafe impl<#[may_dangle(x)] T> Drop for S<T>",
            "unsafe impl<#[may_dangle = true] T> Drop for S<T>",
            "unsafe impl<#[cfg_attr(x, may_dangle)] T> Drop for S<T>",
        ] {
            assert_eq!(mask(src), Ok(0), "{src}");
        }
        assert_eq!(
            mask("unsafe impl<#[may_dangle] comptime N: Align, #[may_dangle] in T, \
                  #[may_dangle] comptime: Trait> Drop for S<N, T, comptime>"),
            Ok(0b110),
        );
        assert_eq!(
            mask("#[outer] const unsafe impl<#[may_dangle] 'a, T, const N: usize, \
                  #[a] #[ /* x */ may_dangle /* y */ ] #[b] U, V> Drop for S<'a, T, N, U, V>"),
            Ok(0b100),
        );
    }

    #[test]
    fn delegation_rejects_unclosed_turbofish_and_recovered_expressions() {
        let alloc = blaze_own::testing::heap().alloc();
        for src in [
            "impl Tr for S by self.get::<T;",
            "impl Tr for S by self.get::<T>>;",
            "impl Tr for S by self.get::<T>> where T: Copy;",
            "impl Tr for S by self.get::<T>>",
            "impl Tr for S by self.get::<Vec<T>();",
            "impl Tr for S by self.get::<fn() -> T;",
            "impl Tr for S by self.inner unexpected {}",
        ] {
            let result = with alloc = alloc { impl_header(src, Edition::E2024) };
            assert_eq!(result.err(), Some(HeaderError::Unclosed), "{src}");
            assert_eq!(impl_delegate_expr(src, Edition::E2024), None, "{src}");
        }
    }

    #[test]
    fn higher_ranked_binders_do_not_split_impl_headers() -> Result<(), HeaderError> {
        let alloc = blaze_own::testing::heap().alloc();
        for (src, trait_, ty) in [
            ("impl dyn for<'a> Trait<'a> {}", None, "dyn for<'a> Trait<'a>"),
            ("impl Tr for for<'a> fn(&'a str) {}", Some("Tr"), "for<'a> fn(&'a str)"),
            ("impl Tr for dyn for<'a> Trait<'a> {}", Some("Tr"), "dyn for<'a> Trait<'a>"),
        ] {
            let header = with alloc = alloc { impl_header(src, Edition::E2024)? };
            assert_eq!(header.trait_, trait_, "{src}");
            assert_eq!(header.self_ty, ty, "{src}");
        }
        Ok(())
    }

    #[test]
    fn delegation_requires_a_complete_type_or_bound() -> Result<(), HeaderError> {
        let alloc = blaze_own::testing::heap().alloc();
        for (src, ty, target) in [
            ("impl Tr for crate::by::S {}", "crate::by::S", None),
            ("impl Tr for ::by::S {}", "::by::S", None),
            ("impl Tr for Foo::by {}", "Foo::by", None),
            ("impl Tr for Foo::by<T> {}", "Foo::by<T>", None),
            ("impl Tr for &by {}", "&by", None),
            ("impl Tr for &mut by {}", "&mut by", None),
            ("impl Tr for &'a by {}", "&'a by", None),
            ("impl Tr for *const by {}", "*const by", None),
            ("impl Tr for dyn by {}", "dyn by", None),
            ("impl Tr for fn() -> by<T> {}", "fn() -> by<T>", None),
            ("impl Tr for S where T: crate::by::Bound {}", "S", None),
            ("impl Tr for S where T: crate::by<U> {}", "S", None),
            ("impl Tr for S where T: Clone, by: Copy {}", "S", None),
            ("impl Tr for S where T: Clone, by::Tr: Copy {}", "S", None),
            ("impl<'a, T: 'a> Tr for W<'a, T> where &'a by<T>: Copy {}", "W<'a, T>", None),
            ("impl Tr for S where &mut 'a by<T>: Copy {}", "S", None),
            ("impl Tr for S where &'a mut by<T>: Copy {}", "S", None),
            ("impl Tr for S where by<T>: Copy {}", "S", None),
            ("impl Tr for S where T: Clone, by<T>: Copy {}", "S", None),
            ("impl Tr for S where T: for<'a> by<'a> {}", "S", None),
            ("impl Tr for dyn for<'a> by<'a> {}", "dyn for<'a> by<'a>", None),
            ("impl Tr for S by self.inner {}", "S", Some("self.inner")),
            (
                "impl Tr for S by with numeric(acc = f32) { self.inner } {}",
                "S",
                Some("with numeric(acc = f32) { self.inner }"),
            ),
            (
                "impl Tr for S by self.get::<fn() -> Vec<T>>();",
                "S",
                Some("self.get::<fn() -> Vec<T>>()"),
            ),
            ("impl Tr for S by a < b;", "S", Some("a < b")),
            ("impl Tr for S by self.get::<A<B>>();", "S", Some("self.get::<A<B>>()")),
            ("impl Tr for S by self.get::<T>> 1;", "S", Some("self.get::<T>> 1")),
            ("impl Tr for S by self.get::<T>() >> 1;", "S", Some("self.get::<T>() >> 1")),
            ("impl Tr for S by self.a >> 1;", "S", Some("self.a >> 1")),
            ("impl Tr for S by ::module::get(self) {}", "S", Some("::module::get(self)")),
            ("impl Tr for dyn Trait + 'static by self.0 {}", "dyn Trait + 'static", Some("self.0")),
            ("impl Tr for Wrap<T> by self.0 {}", "Wrap<T>", Some("self.0")),
            ("impl Tr for crate::by::S by self.inner {}", "crate::by::S", Some("self.inner")),
            ("impl Tr for ! by self.0 {}", "!", Some("self.0")),
            ("impl Tr for (A, B) by self.0 {}", "(A, B)", Some("self.0")),
            ("impl Tr for [T] by self.0 {}", "[T]", Some("self.0")),
            ("impl Tr for S where T: Clone by self.0 {}", "S", Some("self.0")),
            ("impl Tr for S where T: Clone, by self.0 {}", "S", Some("self.0")),
            ("impl Tr for S where T: 'a by self.0;", "S", Some("self.0")),
            ("impl Tr for S where T: Clone, by <T as Tr>::get(self);", "S", Some("<T as Tr>::get(self)")),
            ("impl Tr for S by { let v = self.0; v };", "S", Some("{ let v = self.0; v }")),
            ("impl Tr for S by { self.0 }", "S", Some("{ self.0 }")),
            ("impl Tr for S by { self.0 } { fn f() {} }", "S", Some("{ self.0 }")),
            (
                "impl Read for Wrapper by if self.flag { self.left } else { self.right };",
                "Wrapper",
                Some("if self.flag { self.left } else { self.right }"),
            ),
            (
                "impl Tr for S where T: Clone by if self.n < 2 { self.x } else { self.y }",
                "S",
                Some("if self.n < 2 { self.x } else { self.y }"),
            ),
        ] {
            let header = with alloc = alloc { impl_header(src, Edition::E2024)? };
            assert_eq!(header.self_ty, ty, "{src}");
            assert_eq!(header.delegate_expr, target, "{src}");
            assert_eq!(impl_delegate_expr(src, Edition::E2024), target, "{src}");
        }
        Ok(())
    }
}
