//! A cfg predicate's outcome, read from its tokens (`unix`, `feature = "x"`, `any(..)`,
//! `all(..)`, `not(..)`), each atom asked of the caller's cfg set: what an [`crate::ExpandCx`]
//! answers `cfg!` and `#[cfg]` with. Sans-IO, no recursion (an explicit stack of the groups
//! open), every atom asked once in source order, the way the Reference's "Conditional
//! compilation" chapter evaluates one.

use core::fmt;
use core::ops::Range;

use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;
use crate::atoms::wide;
use crate::guarded::{Guarded, GuardedVec, guard};

use crate::literal::{Buf, string_value};
use crate::tokens::{Delim, Ident, Raw, TokenKind, TokenStream};

/// Why a predicate has no outcome.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CfgPredicateError<E> {
    /// The tokens are no predicate: the token at this index is where it stops.
    Malformed { token: u32 },
    /// `not(..)` holds no predicate, or more than one, at this token.
    NotTakesOne { token: u32 },
    /// `version(..)` was written without `#![feature(cfg_version)]` enabled in the crate root.
    UnstableCfgVersion { token: u32 },
    /// The cfg set could not answer an atom.
    Atom(E),
}

impl<E: fmt::Debug> fmt::Display for CfgPredicateError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CfgPredicateError::Malformed { token } => write!(f, "no cfg predicate: it stops at token {token}"),
            CfgPredicateError::NotTakesOne { token } => write!(f, "`not(..)` takes one predicate (token {token})"),
            CfgPredicateError::UnstableCfgVersion { token } => {
                write!(f, "`cfg(version(..))` is unstable and requires `#![feature(cfg_version)]` (token {token})")
            }
            CfgPredicateError::Atom(e) => write!(f, "a cfg atom has no answer: {e:?}"),
        }
    }
}

/// Decodes one unsuffixed Rust string literal token (`"..."` or `r#"..."#`, including escapes and
/// line continuations) and tests the decoded version against the pinned compiler version.
/// Valid literals evaluate to false when the `pins` feature is disabled.
/// Returns `None` if `token_text` is not a valid unsuffixed string literal or has a fatal escape.
/// One home for every cfg evaluator (`blaze-expand`, `blaze-zir`, `blaze-scope`).
pub fn eval_cfg_version_literal(token_text: &str) -> Option<bool> {
    let (kind, body) = crate::literal::str_literal_parts(token_text)?;
    eval_version(kind, body)
}

fn eval_version(kind: crate::tokens::LitKind, body: &str) -> Option<bool> {
    // Same grammar as blaze_pins::parse_cfg_version. Only the numeric value of
    // each component is bounded. Finish decoding even after an invalid version
    // so a later fatal escape still makes the literal malformed.
    let mut parts = [0u16; 3];
    let mut part = 0usize;
    let mut digits = false;
    let mut valid = true;
    if crate::literal::string_chars(kind, body, |ch| {
        if ch == '.' && digits && part < 2 {
            part += 1;
            digits = false;
        } else if ch.is_ascii_digit() {
            let Some(slot) = parts.get_mut(part) else {
                valid = false;
                return;
            };
            let digit = u16::try_from(u32::from(ch) - u32::from(b'0')).unwrap_or(u16::MAX);
            match slot.checked_mul(10).and_then(|n| n.checked_add(digit)) {
                Some(n) => *slot = n,
                None => valid = false,
            }
            digits = true;
        } else {
            valid = false;
        }
    }).is_err() {
        return None;
    }
    #[cfg(feature = "pins")]
    let release = Some(blaze_pins::RUSTC_RELEASE_TRIPLE);
    #[cfg(not(feature = "pins"))]
    let release: Option<(u16, u16, u16)> = None;
    let [major, minor, patch] = parts;
    Some(valid && digits && part >= 1 && matches!(release, Some(v) if v >= (major, minor, patch)))
}

#[cfg(test)]
#[test]
fn cfg_boolean_literals_skip_atom_reads_and_allow_one_trailing_comma() {
    let alloc = blaze_own::testing::heap().alloc();
    let lex = |text: &str| crate::ok(crate::lex(text, crate::Edition::E2021, alloc));
    assert_eq!(cfg_predicate(&lex("all(true, not(false)),"), alloc, &mut |_, _| Err(())), Ok(true));
    for raw in ["r#true", "r#false"] {
        assert_eq!(cfg_predicate(&lex(raw), alloc, &mut |_, _| Err(())), Err(CfgPredicateError::Atom(())));
    }
    assert_eq!(cfg_predicate(&lex("false,,"), alloc, &mut |_, _| Err(())), Err(CfgPredicateError::Malformed { token: 1 }));
}

#[cfg(test)]
#[test]
fn cfg_rejects_crossed_groups_before_asking_for_an_atom() {
    let alloc = blaze_own::testing::heap().alloc();
    let ctx = crate::Ctx::root(crate::Edition::E2021);
    let mut stream = TokenStream::new_in(alloc);
    crate::ok(stream.ident("all", ctx));
    crate::ok(stream.open(Delim::Paren, ctx));
    crate::ok(stream.open(Delim::Invisible, ctx));
    crate::ok(stream.ident("on", ctx));
    crate::ok(stream.close(Delim::Paren, ctx));
    crate::ok(stream.close(Delim::Invisible, ctx));
    assert_eq!(cfg_predicate(&stream, alloc, &mut |_, _| Err(())), Err(CfgPredicateError::Malformed { token: 4 }));
}

#[cfg(test)]
#[test]
fn deep_cfg_attr_visits_each_predicate_once_and_keeps_one_leaf() {
    let alloc = blaze_own::testing::heap().alloc();
    let depth = if cfg!(miri) { 16 } else { 2048 };
    let mut input = Buf::new_in(alloc);
    input.push_str("#[");
    for _ in 0..depth {
        input.push_str("cfg_attr(on,");
    }
    input.push_str("leaf");
    for _ in 0..depth {
        input.push_char(')');
    }
    input.push_char(']');
    let attr = crate::ok(crate::lex(input.as_str(), crate::Edition::E2018, alloc));
    let mut visits = 0;
    let metas = crate::ok(cfg_attr_metas_with_version(&attr, false, alloc, &mut |name, _| {
        visits += 1;
        Ok::<bool, ()>(name == "on")
    }));
    assert_eq!(visits, depth);
    assert_eq!(metas.len(), 1);
    let leaf = crate::some(metas.first());
    assert_eq!(leaf.end - leaf.start, 1);
    assert_eq!(attr.text_at(wide(leaf.start)), "leaf");
}

#[cfg(test)]
#[test]
fn cfg_attr_does_not_cut_a_forwarded_group_at_an_inner_comma() {
    let alloc = blaze_own::testing::heap().alloc();
    let edition = crate::Edition::E2021;
    let ctx = crate::Ctx::root(edition);
    let source = crate::ok(crate::lex("#[cfg_attr(on, a, b)]", edition, alloc));
    let mut attr = TokenStream::new_in(alloc);
    for at in 0..source.len() {
        if source.text_at(at) == "a" {
            crate::ok(attr.open(Delim::Invisible, ctx));
        }
        crate::ok(attr.push_from(&source, at));
        if source.text_at(at) == "b" {
            crate::ok(attr.close(Delim::Invisible, ctx));
        }
    }
    let metas = crate::ok(cfg_attr_metas_with_version(&attr, false, alloc, &mut |_, _| Ok::<bool, ()>(true)));
    assert_eq!(metas.len(), 1);
    assert_eq!(metas[0], 6..11);
}

#[cfg(test)]
#[test]
fn version_literals_and_predicates_agree_past_sixty_four_bytes() {
    let alloc = blaze_own::testing::heap().alloc();
    for (predicate, expected) in [
        (r#"version("00000000000000000000000000000000000000000000000000000000000000000001.\x37\x36")"#, cfg!(feature = "pins")),
        (r#"version(r"0.00000000000000000000000000000000000000000000000000000000000000000000.0")"#, cfg!(feature = "pins")),
        (r#"version("0.65536")"#, false),
        (r#"version("0..0")"#, false),
        (r#"version("0.0.")"#, false),
        (r#"version("0.0.0.0")"#, false),
    ] {
        let stream = crate::ok(crate::lex(predicate, crate::Edition::E2021, alloc));
        let source = crate::some(predicate.strip_prefix("version(").and_then(|s| s.strip_suffix(')')));
        assert_eq!(eval_cfg_version_literal(source), Some(expected));
        assert_eq!(cfg_predicate_with_version(&stream, true, alloc, &mut |_, _| Err(())), Ok(expected));
    }
    assert_eq!(eval_cfg_version_literal(r#""bad\q""#), None);
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Op {
    Any,
    All,
    Not,
}

/// A group open: its operator, the outcome so far, and how many predicates it holds.
#[derive(Clone, Copy)]
struct Open<V> {
    op: Op,
    acc: V,
    count: u32,
    at: u32,
}

/// A predicate's outcome as it is folded: two-valued (`bool`: the build's answer, every atom
/// known) or Kleene's three values ([`Tri`]: what is known before the cfg set is whole). ONE
/// parser reads both ([`predicate_in`], rule 30), so the two never read a predicate apart.
trait Truth: Copy {
    fn of(value: bool) -> Self;
    fn or(self, other: Self) -> Self;
    fn and(self, other: Self) -> Self;
    fn not(self) -> Self;
}

impl Truth for bool {
    fn of(value: bool) -> bool {
        value
    }
    fn or(self, other: bool) -> bool {
        self | other
    }
    fn and(self, other: bool) -> bool {
        self & other
    }
    fn not(self) -> bool {
        !self
    }
}

/// A predicate's outcome when some atoms are not known yet (Kleene's strong three-valued
/// logic): `Yes` and `No` are what every completion of the unknown atoms gives, so a `No` is
/// never wrong; `Unknown` is any outcome some completion could move ([`cfg_predicate_tri`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tri {
    No,
    Yes,
    Unknown,
}

impl Tri {
    /// A known value.
    pub fn of(value: bool) -> Tri {
        if value { Tri::Yes } else { Tri::No }
    }

    /// The two-valued outcome, when it is known.
    pub fn known(self) -> Option<bool> {
        match self {
            Tri::No => Some(false),
            Tri::Yes => Some(true),
            Tri::Unknown => None,
        }
    }

    /// Both hold (Kleene's `and`): `No` when either is, `Yes` when both are.
    pub fn and(self, other: Tri) -> Tri {
        match (self, other) {
            (Tri::No, _) | (_, Tri::No) => Tri::No,
            (Tri::Yes, Tri::Yes) => Tri::Yes,
            (Tri::Unknown, Tri::Yes | Tri::Unknown) | (Tri::Yes, Tri::Unknown) => Tri::Unknown,
        }
    }
}

impl Truth for Tri {
    fn of(value: bool) -> Tri {
        Tri::of(value)
    }
    fn or(self, other: Tri) -> Tri {
        match (self, other) {
            (Tri::Yes, _) | (_, Tri::Yes) => Tri::Yes,
            (Tri::No, Tri::No) => Tri::No,
            (Tri::Unknown, Tri::No | Tri::Unknown) | (Tri::No, Tri::Unknown) => Tri::Unknown,
        }
    }
    fn and(self, other: Tri) -> Tri {
        Tri::and(self, other)
    }
    fn not(self) -> Tri {
        match self {
            Tri::No => Tri::Yes,
            Tri::Yes => Tri::No,
            Tri::Unknown => Tri::Unknown,
        }
    }
}

/// The outcome of the predicate `tokens`, asking `atom(name, value)` for each atom (`name` is NFC, `value` is
/// a `name = "value"` atom's string, unescaped). Trailing commas are taken; an empty `any()` is
/// false and an empty `all()` true. Unstable `version(..)` is rejected unless
/// [`cfg_predicate_with_version`] is called with `cfg_version = true`.
pub fn cfg_predicate<E>(
    tokens: &TokenStream<'_>,
    alloc: Alloc<'_>,
    atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>,
) -> Result<bool, CfgPredicateError<E>> {
    cfg_predicate_with_version(tokens, false, alloc, atom)
}

/// Like [`cfg_predicate`], allowing RFC 2523 `version(..)` when `cfg_version` is true
/// (`#![feature(cfg_version)]` active in the crate root).
pub fn cfg_predicate_with_version<E>(
    tokens: &TokenStream<'_>,
    cfg_version: bool,
    alloc: Alloc<'_>,
    atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>,
) -> Result<bool, CfgPredicateError<E>> {
    cfg_predicate_at_with_version(tokens, 0..tokens.tokens().len(), cfg_version, alloc, atom)
}

/// [`cfg_predicate`] of the tokens `range` of `tokens` (a `cfg_attr`'s first argument); token
/// indices in its errors are `tokens`'.
pub fn cfg_predicate_at<E>(
    tokens: &TokenStream<'_>,
    range: Range<usize>,
    alloc: Alloc<'_>,
    atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>,
) -> Result<bool, CfgPredicateError<E>> {
    cfg_predicate_at_with_version(tokens, range, false, alloc, atom)
}

/// Like [`cfg_predicate_at`], allowing RFC 2523 `version(..)` when `cfg_version` is true.
pub fn cfg_predicate_at_with_version<E>(
    tokens: &TokenStream<'_>,
    range: Range<usize>,
    cfg_version: bool,
    alloc: Alloc<'_>,
    atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>,
) -> Result<bool, CfgPredicateError<E>> {
    with alloc = alloc {
        predicate_in::<bool, E>(tokens, range, TrailingComma::Allow, cfg_version,
            &mut |name, _, value| atom(name, value), &mut || {})
    }
}

/// Only an argument list owns an optional comma after the complete predicate.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum TrailingComma {
    Allow,
    Deny,
}

/// Preserve raw spelling for recorded atoms and report reads of the `cfg_version` gate.
pub(crate) fn cfg_predicate_with_version_hook<E>(
    tokens: &TokenStream<'_>,
    range: Range<usize>,
    trailing: TrailingComma,
    cfg_version: bool,
    alloc: Alloc<'_>,
    atom: &mut dyn FnMut(&str, Raw, Option<&str>) -> Result<bool, E>,
    on_cfg_version: &mut dyn FnMut(),
) -> Result<bool, CfgPredicateError<E>> {
    with alloc = alloc {
        predicate_in::<bool, E>(tokens, range, trailing, cfg_version, atom, on_cfg_version)
    }
}

/// [`cfg_predicate_at`] in Kleene's three values: `atom` answers [`Tri::Unknown`] for an atom not
/// known yet (plan time knows a unit's `test` before its whole cfg set), and the outcome is
/// `No` only when every answer the unknown atoms could have gives `false`. The same parser as the
/// two-valued outcome ([`predicate_in`]): where every atom is known, the two agree.
pub fn cfg_predicate_tri(
    tokens: &TokenStream<'_>,
    range: Range<usize>,
    alloc: Alloc<'_>,
    atom: &mut dyn FnMut(&str, Option<&str>) -> Tri,
) -> Result<Tri, CfgPredicateError<core::convert::Infallible>> {
    with alloc = alloc {
        predicate_in::<Tri, core::convert::Infallible>(tokens, range, TrailingComma::Allow, false,
            &mut |name, _, value| Ok(atom(name, value)), &mut || {})
    }
}

/// THE ONE READING of a cfg predicate (the module doc), folded in `V`.
fn predicate_in<V: Truth, E>(
    tokens: &TokenStream<'_>,
    range: Range<usize>,
    trailing: TrailingComma,
    cfg_version: bool,
    atom: &mut dyn FnMut(&str, Raw, Option<&str>) -> Result<V, E>,
    on_cfg_version: &mut dyn FnMut(),
) -> Result<V, CfgPredicateError<E>> using alloc: Alloc<'_> {
    let list = tokens.tokens();
    let Some(selected) = list.get(range.clone()) else {
        return Err(CfgPredicateError::Malformed { token: u32::try_from(range.end).unwrap_or(u32::MAX) });
    };
    // Macro-by-example captures (`$s:expr`, `$m:meta`, `$l:literal`) wrap substituted tokens in
    // invisible `Delim::Invisible` groups (e.g. `#[cfg(all(feature = $algo_s))]`); skip them while
    // preserving original token indices for error reporting.
    let mut real = guard(CapVec::<usize>::new(), alloc);
    for (i, token) in range.clone().zip(selected.iter()) {
        if !matches!(token.kind, TokenKind::Open(Delim::Invisible) | TokenKind::Close(Delim::Invisible)) {
            real.0.push(i);
        }
    }
    // Removing the markers must not turn a crossed group into a valid predicate.
    if real.0.len() != range.len() {
        if let Some(token) = tokens.unbalanced_range(range.clone()) {
            return Err(CfgPredicateError::Malformed { token });
        }
    }
    let raw = |pos: usize| real.0.get(pos).copied().unwrap_or(range.end);
    let tok = |pos: usize| real.0.get(pos).and_then(|&i| list.get(i));
    let malformed = |pos: usize| CfgPredicateError::Malformed { token: u32::try_from(raw(pos)).unwrap_or(u32::MAX) };
    let mut stack = guard(CapVec::<Open<V>>::new(), alloc);
    let mut value_buf = Buf::new_in(alloc);
    let mut name_buf = Buf::new_in(alloc);
    let mut pos = 0usize;
    loop {
        // A predicate starts here: a group opens, or an atom gives a value.
        let token = tok(pos).ok_or(malformed(pos))?;
        let TokenKind::Ident { raw: spelling, .. } = token.kind else { return Err(malformed(pos)) };
        let name = Ident(tokens.text_of(token)).nfc(&mut name_buf).map_err(|_| malformed(pos))?;
        let next = tok(pos + 1).map(|t| t.kind);
        let op = match name {
            "any" => Some(Op::Any),
            "all" => Some(Op::All),
            "not" => Some(Op::Not),
            _ => None,
        };
        let mut value = match (op, next) {
            (None, _) if spelling == Raw::No && matches!(name, "true" | "false") => {
                pos += 1;
                Some(V::of(name == "true"))
            }
            (Some(op), Some(TokenKind::Open(Delim::Paren))) => {
                let acc = V::of(op == Op::All);
                stack.0.push(Open { op, acc, count: 0, at: u32::try_from(raw(pos)).unwrap_or(u32::MAX) });
                pos += 2;
                // An empty group closes at once.
                if matches!(tok(pos).map(|t| t.kind), Some(TokenKind::Close(Delim::Paren))) {
                    None
                } else {
                    continue;
                }
            }
            (None, Some(TokenKind::Open(Delim::Paren))) if name == "version" => {
                let start_token = u32::try_from(raw(pos)).unwrap_or(u32::MAX);
                let lit = tok(pos + 2).ok_or(malformed(pos + 2))?;
                let TokenKind::Literal { kind, suffix_len: 0, .. } = lit.kind else { return Err(malformed(pos + 2)) };
                let holds = eval_version(kind, tokens.text_of(lit)).ok_or(malformed(pos + 2))?;
                pos += 3;
                if matches!(tok(pos).map(|t| t.kind), Some(TokenKind::Punct { char: ',', .. })) {
                    pos += 1;
                }
                let Some(TokenKind::Close(Delim::Paren)) = tok(pos).map(|t| t.kind) else { return Err(malformed(pos)) };
                pos += 1;
                on_cfg_version();
                if !cfg_version {
                    return Err(CfgPredicateError::UnstableCfgVersion { token: start_token });
                }
                Some(V::of(holds))
            }
            (None, Some(TokenKind::Open(Delim::Paren))) => return Err(malformed(pos)),
            (_, Some(TokenKind::Punct { char: '=', .. })) => {
                let lit = tok(pos + 2).ok_or(malformed(pos + 2))?;
                let TokenKind::Literal { kind, suffix_len, .. } = lit.kind else { return Err(malformed(pos + 2)) };
                value_buf.clear();
                string_value(kind, tokens.text_of(lit), suffix_len, &mut value_buf).map_err(|_| malformed(pos + 2))?;
                pos += 3;
                Some(atom(name, spelling, Some(value_buf.as_str())).map_err(CfgPredicateError::Atom)?)
            }
            (_, None | Some(TokenKind::Open(Delim::Brace | Delim::Bracket | Delim::Invisible)
                | TokenKind::Close(_) | TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. })) => {
                pos += 1;
                Some(atom(name, spelling, None).map_err(CfgPredicateError::Atom)?)
            }
        };
        // Fold values into the groups open, closing each group its `)` ends.
        loop {
            let Some(top) = stack.0.last_mut() else {
                // Only one trailing comma may follow the whole predicate.
                return match (value, tok(pos)) {
                    (Some(v), None) => Ok(v),
                    (Some(v), Some(token)) if trailing == TrailingComma::Allow
                        && matches!(token.kind, TokenKind::Punct { char: ',', .. })
                        && tok(pos + 1).is_none() => Ok(v),
                    (None, _) | (Some(_), Some(_)) => Err(malformed(pos)),
                };
            };
            if let Some(v) = value.take() {
                match top.op {
                    Op::Any => top.acc = top.acc.or(v),
                    Op::All => top.acc = top.acc.and(v),
                    Op::Not => {
                        if top.count > 0 {
                            return Err(CfgPredicateError::NotTakesOne { token: top.at });
                        }
                        top.acc = v.not();
                    }
                }
                top.count += 1;
                match tok(pos).map(|t| t.kind) {
                    // astlog-ignore: expand-hand-extent (the separator after a predicate this fold read whole; the cfg grammar holds no generics)
                    Some(TokenKind::Punct { char: ',', .. }) => {
                        pos += 1;
                        if !matches!(tok(pos).map(|t| t.kind), Some(TokenKind::Close(Delim::Paren))) {
                            break;
                        }
                    }
                    Some(TokenKind::Close(Delim::Paren)) => {}
                    None | Some(TokenKind::Open(_) | TokenKind::Close(Delim::Brace | Delim::Bracket | Delim::Invisible)
                        | TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. }) => {
                        return Err(malformed(pos));
                    }
                }
            }
            // At the group's `)`.
            let Some(TokenKind::Close(Delim::Paren)) = tok(pos).map(|t| t.kind) else { return Err(malformed(pos)) };
            let done = stack.0.pop().ok_or(malformed(pos))?;
            if done.op == Op::Not && done.count != 1 {
                return Err(CfgPredicateError::NotTakesOne { token: done.at });
            }
            pos += 1;
            value = Some(done.acc);
        }
    }
}

/// Why a `#[cfg_attr(..)]` leaves no answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CfgAttrError<E> {
    /// The tokens are not `#[cfg_attr(..)]`.
    NotCfgAttr,
    /// A `cfg_attr(..)` with no predicate before its first `,`, at this token.
    NoPredicate { token: u32 },
    /// Its predicate has no outcome.
    Predicate(CfgPredicateError<E>),
}

/// The attributes `#[cfg_attr(pred, a, b(..), ..)]` (`attr`'s tokens, from the `#`) leaves under
/// the cfg set `atom` answers, in order, each one's meta (`a`, `b(..)`) as a token range of
/// `attr`: none when `pred` is false. A `cfg_attr(..)` among them is applied in its place, as
/// the Reference's "Conditional compilation" chapter orders it (a stack of the metas left, no
/// recursion). An empty meta between commas is skipped, as a trailing comma is.
pub fn cfg_attr_metas<'a, E>(
    attr: &TokenStream<'_>,
    atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>,
) -> Result<GuardedVec<'a, Range<u32>>, CfgAttrError<E>> using alloc: Alloc<'a> {
    cfg_attr_ranges(attr, false, atom).map(GuardedVec::new)
}

pub(crate) fn cfg_attr_ranges<'a, E>(
    attr: &TokenStream<'_>,
    cfg_version: bool,
    atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>,
) -> Result<Guarded<'a, CapVec<Range<u32>>>, CfgAttrError<E>> using alloc: Alloc<'a> {
    let mut out = guard(CapVec::<Range<u32>>::new(), alloc);
    cfg_attr_metas_in(attr, cfg_version, atom, |range| out.0.push(range))?;
    Ok(out)
}

/// Like [`cfg_attr_metas`], allowing RFC 2523 `version(..)` when `cfg_version` is true.
pub fn cfg_attr_metas_with_version<'a, E>(
    attr: &TokenStream<'_>,
    cfg_version: bool,
    alloc: Alloc<'a>,
    atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>,
) -> Result<GuardedVec<'a, Range<u32>>, CfgAttrError<E>> {
    with alloc = alloc {
        cfg_attr_ranges(attr, cfg_version, atom).map(GuardedVec::new)
    }
}

fn cfg_attr_metas_in<E>(
    attr: &TokenStream<'_>,
    cfg_version: bool,
    atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>,
    mut emit: impl FnMut(Range<u32>),
) -> Result<(), CfgAttrError<E>> using alloc: Alloc<'_> {
    let list = attr.tokens();
    let is_hash = matches!(list.first().map(|t| t.kind), Some(TokenKind::Punct { char: '#', .. }));
    let is_bracket = matches!(list.get(1).map(|t| t.kind), Some(TokenKind::Open(Delim::Bracket)));
    if !is_hash || !is_bracket {
        return Err(CfgAttrError::NotCfgAttr);
    }
    let index = |at: usize| u32::try_from(at).unwrap_or(u32::MAX);
    // Validate once. Re-scanning every nested cfg_attr group would allocate
    // a fresh delimiter stack for every suffix on the caller's arena.
    let mut close = guard(CapVec::from_elem(u32::MAX, list.len()), alloc);
    let mut invalid_open = false;
    if attr.check_groups(|open, end| match close.0.get_mut(wide(open)) {
        Some(slot) => *slot = end,
        None => invalid_open = true,
    }).is_some() || invalid_open
        || close.0.get(1).copied() != Some(index(list.len() - 1))
    {
        return Err(CfgAttrError::NotCfgAttr);
    }
    // `name(..)` at `m`: the range inside its parentheses when `name` is `cfg_attr`.
    let cfg_attr_inside = |m: &Range<usize>| -> Option<Range<usize>> {
        let mut r = m.clone();
        while r.len() >= 2 && list.get(r.start)?.kind == TokenKind::Open(Delim::Invisible)
            && *close.0.get(r.start)? == index(r.end - 1)
        {
            r.start += 1;
            r.end -= 1;
        }
        if r.len() < 3 {
            return None;
        }
        let is_name = matches!(list.get(r.start).map(|t| t.kind), Some(TokenKind::Ident { .. })) && attr.text_at(r.start) == "cfg_attr";
        let is_paren = matches!(list.get(r.start + 1).map(|t| t.kind), Some(TokenKind::Open(Delim::Paren)));
        (is_name && is_paren && *close.0.get(r.start + 1)? == index(r.end - 1)).then(|| r.start + 2..r.end - 1)
    };
    let whole = 2..list.len() - 1;
    if cfg_attr_inside(&whole).is_none() {
        return Err(CfgAttrError::NotCfgAttr);
    }
    // The metas left to read, the next one last.
    let mut left_storage = guard(CapVec::<Range<usize>>::new(), alloc);
    let mut piece_storage = guard(CapVec::<Range<usize>>::new(), alloc);
    let left = &mut left_storage.0;
    let pieces = &mut piece_storage.0;
    left.push(whole);
    while let Some(meta) = left.pop() {
        let Some(inside) = cfg_attr_inside(&meta) else {
            emit(index(meta.start)..index(meta.end));
            continue;
        };
        // Its arguments, split at the commas outside any group.
        pieces.clear();
        let mut start = inside.start;
        let mut at = start;
        while at < inside.end {
            match list.get(at).ok_or(CfgAttrError::NotCfgAttr)?.kind {
                TokenKind::Open(_) => at = wide(*close.0.get(at).ok_or(CfgAttrError::NotCfgAttr)?),
                TokenKind::Close(_) => return Err(CfgAttrError::NotCfgAttr),
                // astlog-ignore: expand-hand-extent (LEFT: cfg_attr's metas by depth-0 commas; to move onto the MetaItem tree's CFG_ATTR_META with a CfgAttrError variant and blaze-ladder foreign_locals.rs in one batch)
                TokenKind::Punct { char: ',', .. } => {
                    pieces.push(start..at);
                    start = at + 1;
                }
                TokenKind::Ident { .. } | TokenKind::Literal { .. } | TokenKind::Punct { .. } => {}
            }
            at += 1;
        }
        pieces.push(start..inside.end);
        let (predicate, rest) = pieces.split_first().ok_or(CfgAttrError::NotCfgAttr)?;
        if predicate.is_empty() {
            return Err(CfgAttrError::NoPredicate { token: index(meta.start) });
        }
        if cfg_predicate_at_with_version(attr, predicate.clone(), cfg_version, alloc, atom).map_err(CfgAttrError::Predicate)? {
            left.extend_from_iter(rest.iter().rev().filter(|p| !p.is_empty()).cloned());
        }
    }
    Ok(())
}
