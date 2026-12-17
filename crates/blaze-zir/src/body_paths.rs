//! The paths a body's text writes, read by tokens for D189's surface pass (blaze-scope
//! `surface`): a macro call's path ([`call_path`]), what its input holds ([`input_mark`]), a
//! block `use`'s or `extern crate`'s bindings ([`use_bindings`]), a block item's name
//! ([`item_name`]) and a block `macro_rules!`'s name and rules ([`macro_rules_parts`]). No tree,
//! no lowering: each is one read of the item's or call's tokens, and a form it does not read is
//! answered `None` (or `false`), never guessed (rule 3): the surface pass then takes the call to
//! be able to do anything.

use blaze_lex::{Cpu, FrontmatterAllowed, TokenKind, tokenize};
use blaze_own::{Alloc, cap::Vec};
use blaze_surface::{PathKind, Range};

use crate::nested::{ITEM_WORDS, NestedCall, NestedKind, inert_attr, not_a_macro};
use crate::scratch::{Guarded, vector};

/// The most segments a path read here holds (rule 18): a longer path is not read.
pub const MAX_SEGMENTS: usize = 16;

/// A path as written: where its first segment is read ([`PathKind`]: never `DollarCrate`, which
/// no hand-written text holds) and its segments after `crate`, `self`, the `super`s or `::`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WrittenPath<'t> {
    pub kind: PathKind,
    segments: [&'t str; MAX_SEGMENTS],
    len: usize,
}

impl<'t> WrittenPath<'t> {
    /// No segment yet, read from `kind`.
    pub const fn empty(kind: PathKind) -> WrittenPath<'t> {
        WrittenPath { kind, segments: [""; MAX_SEGMENTS], len: 0 }
    }

    pub fn segments(&self) -> &[&'t str] {
        self.segments.get(..self.len).unwrap_or(&[])
    }

    fn push_super(&mut self) -> Option<()> {
        self.kind = match self.kind {
            PathKind::Plain => PathKind::Super(1),
            PathKind::Super(n) => PathKind::Super(n.checked_add(1)?),
            PathKind::Crate | PathKind::SelfMod | PathKind::Abs | PathKind::DollarCrate(_) => return None,
        };
        Some(())
    }

    /// Appends `segment`; `false` (nothing changed) past [`MAX_SEGMENTS`].
    #[must_use]
    pub fn push(&mut self, segment: &'t str) -> bool {
        match self.segments.get_mut(self.len) {
            Some(slot) => {
                *slot = segment;
                self.len += 1;
                true
            }
            None => false,
        }
    }

    /// This path with its first segment replaced by `by`'s whole path (a block `use` that binds
    /// it): `None` past [`MAX_SEGMENTS`].
    pub fn through(&self, by: &WrittenPath<'t>) -> Option<WrittenPath<'t>> {
        let mut out = *by;
        for &s in self.segments().get(1..).unwrap_or(&[]) {
            if !out.push(s) {
                return None;
            }
        }
        Some(out)
    }
}

/// A significant token of a text: its kind and its text.
#[derive(Clone, Copy)]
struct Tok<'t> {
    kind: TokenKind,
    text: &'t str,
    /// Its offset in the text read.
    at: u32,
}

fn tokens<'t, 'a>(text: &'t str) -> Option<Guarded<'a, Vec<Tok<'t>>>> using alloc: Alloc<'a> {
    if u32::try_from(text.len()).is_err() {
        return None;
    }
    let mut out = vector::<Tok<'t>>(alloc);
    let mut at = 0usize;
    for token in tokenize(text, FrontmatterAllowed::No, Cpu::BASELINE) {
        let start = at;
        let Ok(len) = usize::try_from(token.len) else { return None };
        if len == 0 {
            return None;
        }
        at = at.checked_add(len)?;
        let t = text.get(start..at)?;
        if matches!(
            token.kind,
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. }
        ) {
            continue;
        }
        let Ok(offset) = u32::try_from(start) else { return None };
        if out.try_push(Tok { kind: token.kind, text: t, at: offset }).is_err() {
            return None;
        }
    }
    (at == text.len()).then_some(out)
}

fn is_word(t: Option<&Tok<'_>>) -> bool {
    t.is_some_and(|t| matches!(t.kind, TokenKind::Ident | TokenKind::RawIdent))
}

/// `t` when it is a word.
fn word<'a, 't>(t: Option<&'a Tok<'t>>) -> Option<&'a Tok<'t>> {
    t.filter(|w| matches!(w.kind, TokenKind::Ident | TokenKind::RawIdent))
}

fn word_is(t: Option<&Tok<'_>>, w: &str) -> bool {
    t.is_some_and(|t| t.kind == TokenKind::Ident && t.text == w)
}

fn kind_is(t: Option<&Tok<'_>>, k: TokenKind) -> bool {
    t.is_some_and(|t| t.kind == k)
}

/// Whether a `::` starts at `at`.
fn sep_at(t: &[Tok<'_>], at: usize) -> bool {
    kind_is(t.get(at), TokenKind::Colon) && kind_is(t.get(at + 1), TokenKind::Colon)
}

/// The token distinctions used to scan groups, macro paths and use trees.
enum PathToken {
    OpenBrace,
    Open,
    Close,
    Word,
    Colon,
    Pound,
    Dollar,
    Star,
    Other,
}

fn path_token(kind: TokenKind) -> PathToken {
    use blaze_lex::TokenKind as T;
    match kind {
        T::OpenBrace => PathToken::OpenBrace,
        T::OpenParen | T::OpenBracket => PathToken::Open,
        T::CloseParen | T::CloseBracket | T::CloseBrace => PathToken::Close,
        T::Ident | T::RawIdent => PathToken::Word,
        T::Colon => PathToken::Colon,
        T::Pound => PathToken::Pound,
        T::Dollar => PathToken::Dollar,
        T::Star => PathToken::Star,
        T::LineComment { .. } | T::BlockComment { .. } | T::Whitespace | T::Frontmatter { .. }
        | T::InvalidIdent | T::ForcedKeywordIdent | T::UnknownPrefix | T::UnknownPrefixLifetime
        | T::RawLifetime | T::GuardedStrPrefix | T::Literal { .. } | T::Lifetime { .. }
        | T::Semi | T::Comma | T::Dot | T::At | T::Tilde | T::Question | T::Eq | T::Bang
        | T::Lt | T::Gt | T::Minus | T::And | T::Or | T::Plus | T::Slash | T::Caret
        | T::Percent | T::Unknown | T::Eof => PathToken::Other,
    }
}

/// The index after the bracket group that opens at `at` (`t[at]` an open bracket); `None` when
/// it does not close.
fn group_end(t: &[Tok<'_>], at: usize) -> Option<usize> {
    let mut depth = 0u32;
    for (i, tok) in t.iter().enumerate().skip(at) {
        match path_token(tok.kind) {
            PathToken::Open | PathToken::OpenBrace => depth = depth.checked_add(1)?,
            PathToken::Close => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return Some(i + 1);
                }
            }
            PathToken::Word | PathToken::Colon | PathToken::Pound | PathToken::Dollar
            | PathToken::Star | PathToken::Other => {}
        }
    }
    None
}

/// The outer attributes at `at`: the index after them, and whether each is inert
/// (`nested::INERT_ATTRS`, a tool's); `None` for a `#` that does not start a whole `#[..]`.
fn skip_attrs(t: &[Tok<'_>], mut at: usize) -> Option<(usize, bool)> {
    let mut inert = true;
    while kind_is(t.get(at), TokenKind::Pound) {
        if !kind_is(t.get(at + 1), TokenKind::OpenBracket) {
            return None;
        }
        let end = group_end(t, at + 1)?;
        let first = word(t.get(at + 2))?;
        let mut segments = 1u32;
        let mut i = at + 3;
        while sep_at(t, i) && is_word(t.get(i + 2)) {
            segments = segments.checked_add(1)?;
            i += 3;
        }
        inert &= inert_attr(first.text, segments);
        at = end;
    }
    Some((at, inert))
}

/// The index after a visibility at `at` (`pub`, `pub(crate)`, `pub(in a::b)`), or `at`.
fn skip_vis(t: &[Tok<'_>], at: usize) -> Option<usize> {
    if !word_is(t.get(at), "pub") {
        return Some(at);
    }
    if kind_is(t.get(at + 1), TokenKind::OpenParen) { group_end(t, at + 1) } else { Some(at + 1) }
}

/// A path at `at`: `::`, then `crate`, `self` or `super`s, then words joined by `::`. Returns
/// it and the index after it; `None` for a form that is no path read here.
fn path_at<'t>(t: &[Tok<'t>], mut at: usize) -> Option<(WrittenPath<'t>, usize)> {
    let mut path = WrittenPath::empty(PathKind::Plain);
    if sep_at(t, at) {
        path.kind = PathKind::Abs;
        at += 2;
    }
    loop {
        let tok = word(t.get(at))?;
        at += 1;
        let head = path.len == 0;
        match tok.text {
            "crate" if head && path.kind == PathKind::Plain => path.kind = PathKind::Crate,
            "self" if head && path.kind == PathKind::Plain => path.kind = PathKind::SelfMod,
            "super" if head => path.push_super()?,
            "crate" | "self" | "super" | "Self" => return None,
            w => {
                if !path.push(w) {
                    return None;
                }
            }
        }
        if !sep_at(t, at) {
            return (path.len > 0).then_some((path, at));
        }
        at += 2;
    }
}

/// The path of `call`, a call [`crate::nested::scan`] listed in `text`, after the outer
/// attributes written before it, and whether those are all inert (`#[cfg(..)]`, `#[allow(..)]`:
/// an attribute macro on a statement call is not). `None` for a path not read here (a `$m`, a
/// path longer than [`MAX_SEGMENTS`], a `Self::m`).
pub fn call_path<'t>(
    text: &'t str,
    call: &NestedCall,
    alloc: Alloc<'_>,
) -> Option<(WrittenPath<'t>, bool)> {
    let own = Range::new(call.range.start, call.path.end).get(text)?;
    let t = with alloc = alloc { tokens(own)? };
    let (at, inert) = skip_attrs(&t, 0)?;
    let (path, end) = path_at(&t, at)?;
    (end == t.len()).then_some((path, inert))
}

/// What in a call's input may make the body it is in a surface body (D189, point 4): the
/// caller's tokens a transcriber may place as items. A superset: never `None` for an input
/// that holds one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputMark<'t> {
    /// A token that begins an item (`nested::ITEM_WORDS`; `union` only before a name).
    ItemWord(&'t str),
    /// A `#`: an attribute (inert or not: a transcriber may place it on an item it writes).
    Attribute,
    /// A call in the input that `nested` did not prove safe, at its range in the text.
    Call(Range),
    /// A form not read: a `$`, or a call path not read here.
    Unread,
}

/// Record group ends once, on the first nested call. Only words and colons can
/// start paths, so openers' offsets are free to hold their closing byte ends.
/// As in group_end, count all delimiters alike. Unclosed groups reach EOF.
fn index_group_ends(t: &mut [Tok<'_>], eof: u32) -> bool using alloc: Alloc<'_> {
    let mut ends = vector::<u32>(alloc);
    for token in t.iter_mut().rev() {
        match path_token(token.kind) {
            PathToken::Close => {
                if ends.try_push(token.at.saturating_add(1)).is_err() {
                    return false;
                }
            }
            PathToken::Open | PathToken::OpenBrace => {
                token.at = ends.pop().unwrap_or(eof);
            }
            PathToken::Word | PathToken::Colon | PathToken::Pound | PathToken::Dollar
            | PathToken::Star | PathToken::Other => {}
        }
    }
    true
}

/// The first [`InputMark`] of `call`'s input (the text after its path through its range's
/// end), `None` when it holds none. Each nested call's path is handed to `nested` with its
/// range in `text`; `nested` answers whether the call is proven safe (its definition neither
/// emits surface nor binds at top). A nested call's own input is read in the same pass of the
/// tokens: an item word in it is the outer input's too.
pub fn input_mark<'t>(
    text: &'t str,
    call: &NestedCall,
    nested: &mut dyn FnMut(WrittenPath<'t>, Range) -> bool,
    alloc: Alloc<'_>,
) -> Option<InputMark<'t>> {
    let Some(own) = Range::new(call.path.end, call.range.end).get(text) else {
        return Some(InputMark::Unread);
    };
    let base = call.path.end;
    let scanned = with alloc = alloc { tokens(own) };
    let Some(mut t) = scanned else { return Some(InputMark::Unread) };
    // `t[0]` is the call's `!`; its input starts after it.
    if !kind_is(t.first(), TokenKind::Bang) {
        return Some(InputMark::Unread);
    }
    let mut indexed = false;
    let mut i = 1usize;
    while let Some(&tok) = t.get(i) {
        let candidate = match path_token(tok.kind) {
            PathToken::Pound => return Some(InputMark::Attribute),
            PathToken::Dollar => return Some(InputMark::Unread),
            PathToken::Word => {
                let w = tok.text;
                if w == "union" {
                    if is_word(t.get(i + 1)) {
                        return Some(InputMark::ItemWord(w));
                    }
                } else if ITEM_WORDS.contains(&w) {
                    return Some(InputMark::ItemWord(w));
                }
                // A path's first word (not after a `.`: a method or field is no macro's path):
                // read it whole, and a `!` and a bracket after it make it a call.
                let after_dot = i > 0 && kind_is(t.get(i - 1), TokenKind::Dot);
                let after_sep = i >= 2 && sep_at(&t, i - 2);
                !after_dot && !after_sep && !not_a_macro(w)
            }
            PathToken::Colon => sep_at(&t, i) && !is_word(i.checked_sub(1).and_then(|p| t.get(p))),
            PathToken::Open | PathToken::OpenBrace | PathToken::Close | PathToken::Star
            | PathToken::Other => false,
        };
        let path = if candidate { path_at(&t, i) } else { None };
        if let Some((path, end)) = path.filter(|&(_, end)| {
            kind_is(t.get(end), TokenKind::Bang)
                && t.get(end + 1).is_some_and(|b| {
                    matches!(b.kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace)
                })
        }) {
            if !indexed {
                let Ok(eof) = u32::try_from(own.len()) else { return Some(InputMark::Unread) };
                let Some(group) = t.get_mut(end + 1..) else { return Some(InputMark::Unread) };
                indexed = with alloc = alloc { index_group_ends(group, eof) };
                if !indexed {
                    return Some(InputMark::Unread);
                }
            }
            let Some(open) = t.get(end + 1) else { return Some(InputMark::Unread) };
            let range = Range::new(base.saturating_add(tok.at), base.saturating_add(open.at));
            if !nested(path, range) {
                return Some(InputMark::Call(range));
            }
            // The input's own tokens are read on, in this pass.
            i = end + 2;
            continue;
        }
        i += 1;
    }
    None
}

/// One name a block `use` or `extern crate` binds: the path it binds and the name (`None`: a
/// glob, which binds every public name of its path's module, below the block's own names).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UseBinding<'t> {
    pub path: WrittenPath<'t>,
    pub binds: Option<&'t str>,
}

/// Each name the item statement `item` binds when it is a `use` or an `extern crate` (the
/// Reference, "Use declarations", "Extern crate declarations"), handed to `each`: `use a::b;`
/// binds `b` to `a::b`, `use a::b as c;` binds `c`, `use a::{self, d};` binds `a` and `d`,
/// `use a::*;` is a glob, `extern crate a as b;` binds `b` to `::a` and `extern crate self as
/// s;` binds `s` to `crate`. `false` when the item is not read whole (the caller then takes
/// any name to be bound).
pub fn use_bindings<'t>(
    item: &'t str,
    kind: NestedKind,
    alloc: Alloc<'_>,
    each: &mut dyn FnMut(UseBinding<'t>),
) -> bool {
    let scanned = with alloc = alloc { tokens(item) };
    let Some(t) = scanned else { return false };
    let Some((at, _)) = skip_attrs(&t, 0) else { return false };
    let Some(at) = skip_vis(&t, at) else { return false };
    match kind {
        NestedKind::Use => {
            if !word_is(t.get(at), "use") {
                return false;
            }
            let mut i = at + 1;
            tree(&t, &mut i, WrittenPath::empty(PathKind::Plain), each).is_some()
                && kind_is(t.get(i), TokenKind::Semi)
        }
        NestedKind::ExternCrate => {
            if !word_is(t.get(at), "extern") || !word_is(t.get(at + 1), "crate") {
                return false;
            }
            let Some(name) = word(t.get(at + 2)) else { return false };
            let (binds, end) = if word_is(t.get(at + 3), "as") {
                match word(t.get(at + 4)) {
                    Some(alias) => (alias.text, at + 5),
                    None => return false,
                }
            } else {
                (name.text, at + 3)
            };
            let path = if name.text == "self" {
                WrittenPath::empty(PathKind::Crate)
            } else {
                let mut p = WrittenPath::empty(PathKind::Abs);
                if !p.push(name.text) {
                    return false;
                }
                p
            };
            each(UseBinding { path, binds: Some(binds) });
            kind_is(t.get(end), TokenKind::Semi)
        }
        NestedKind::Impl | NestedKind::Fn | NestedKind::Const | NestedKind::Static
        | NestedKind::Struct | NestedKind::Enum | NestedKind::Union | NestedKind::Trait
        | NestedKind::TypeAlias | NestedKind::Mod | NestedKind::MacroRules | NestedKind::Macro
        | NestedKind::ExternBlock => false,
    }
}

/// How many use-tree groups deep [`tree`] reads (rule 18).
const MAX_TREE_DEPTH: usize = 16;

/// One use tree at `*at` under `prefix`.
fn tree<'t>(
    t: &[Tok<'t>],
    at: &mut usize,
    prefix: WrittenPath<'t>,
    each: &mut dyn FnMut(UseBinding<'t>),
) -> Option<()> {
    let mut stack = [WrittenPath::empty(PathKind::Plain); MAX_TREE_DEPTH];
    let mut depth: usize = 0;
    let mut path = prefix;
    'child: loop {
        if path.len == 0 && path.kind == PathKind::Plain && sep_at(t, *at) {
            path.kind = PathKind::Abs;
            *at += 2;
        }
        loop {
            let tok = t.get(*at)?;
            match path_token(tok.kind) {
                PathToken::Star => {
                    *at += 1;
                    each(UseBinding { path, binds: None });
                    break;
                }
                PathToken::OpenBrace => {
                    *at += 1;
                    if kind_is(t.get(*at), TokenKind::CloseBrace) {
                        *at += 1;
                        break;
                    }
                    let Some(slot) = stack.get_mut(depth) else {
                        return None;
                    };
                    *slot = path;
                    depth += 1;
                    continue 'child;
                }
                PathToken::Word => {
                    *at += 1;
                    let head = path.len == 0;
                    let mut last = None;
                    match tok.text {
                        "crate" if head && path.kind == PathKind::Plain => path.kind = PathKind::Crate,
                        "self" if head && path.kind == PathKind::Plain && sep_at(t, *at) => {
                            path.kind = PathKind::SelfMod
                        }
                        "super" if head => path.push_super()?,
                        // `a::{self}`: binds the prefix's own last name.
                        "self" if !head => last = Some(*path.segments().last()?),
                        "self" | "crate" | "super" => return None,
                        w => {
                            if !path.push(w) {
                                return None;
                            }
                            last = Some(w);
                        }
                    }
                    if last.is_none() || sep_at(t, *at) {
                        if !sep_at(t, *at) {
                            return None;
                        }
                        *at += 2;
                        continue;
                    }
                    let binds = if word_is(t.get(*at), "as") {
                        let alias = word(t.get(*at + 1))?;
                        *at += 2;
                        alias.text
                    } else {
                        last?
                    };
                    each(UseBinding { path, binds: Some(binds) });
                    break;
                }
                PathToken::Open | PathToken::Close | PathToken::Colon | PathToken::Pound
                | PathToken::Dollar | PathToken::Other => return None,
            }
        }
        loop {
            if depth == 0 {
                return Some(());
            }
            if kind_is(t.get(*at), TokenKind::Comma) {
                *at += 1;
                if kind_is(t.get(*at), TokenKind::CloseBrace) {
                    *at += 1;
                    depth -= 1;
                    continue;
                }
                path = *stack.get(depth - 1)?;
                continue 'child;
            }
            if kind_is(t.get(*at), TokenKind::CloseBrace) {
                *at += 1;
                depth -= 1;
                continue;
            }
            return None;
        }
    }
}

/// The name a block item statement declares, after its attributes, visibility and qualifiers
/// (`unsafe`, `async`, `const fn`, `extern "C" fn`, ...): the first word after its kind's
/// keyword. `None` for a kind with no name (`impl`, an extern block, a `use`) or a text not read.
pub fn item_name<'t>(item: &'t str, kind: NestedKind, alloc: Alloc<'_>) -> Option<&'t str> {
    let keyword = match kind {
        NestedKind::Fn => "fn",
        NestedKind::Const => "const",
        NestedKind::Static => "static",
        NestedKind::Struct => "struct",
        NestedKind::Enum => "enum",
        NestedKind::Union => "union",
        NestedKind::Trait => "trait",
        NestedKind::TypeAlias => "type",
        NestedKind::Mod => "mod",
        NestedKind::Macro => "macro",
        NestedKind::MacroRules => return macro_rules_parts(item, alloc).map(|(name, _)| name),
        NestedKind::Impl | NestedKind::Use | NestedKind::ExternCrate | NestedKind::ExternBlock => {
            return None;
        }
    };
    let t = with alloc = alloc { tokens(item)? };
    let (at, _) = skip_attrs(&t, 0)?;
    let at = skip_vis(&t, at)?;
    // The keyword is the first word that is the kind's own (`const fn f`: `fn`'s, then `f`).
    let mut i = at;
    while let Some(tok) = t.get(i) {
        i += 1;
        if tok.kind == TokenKind::Ident && tok.text == keyword {
            // `const fn`: the fn's keyword is the kind's when the kind is a fn.
            if kind == NestedKind::Const && word_is(t.get(i), "fn") {
                return None;
            }
            // `static mut X`.
            if word_is(t.get(i), "mut") {
                i += 1;
            }
            return word(t.get(i)).map(|w| w.text);
        }
        if !matches!(tok.kind, TokenKind::Ident | TokenKind::Literal { .. }) {
            return None;
        }
    }
    None
}

/// A `macro_rules!` item statement's name and its rules (the text from the bracket after the
/// name to the item's end), after its attributes; `None` for a text not of that form.
pub fn macro_rules_parts<'t>(item: &'t str, alloc: Alloc<'_>) -> Option<(&'t str, &'t str)> {
    let t = with alloc = alloc { tokens(item)? };
    let (at, _) = skip_attrs(&t, 0)?;
    if !word_is(t.get(at), "macro_rules") || !kind_is(t.get(at + 1), TokenKind::Bang) {
        return None;
    }
    let name = word(t.get(at + 2))?;
    let open = t.get(at + 3).filter(|b| {
        matches!(b.kind, TokenKind::OpenParen | TokenKind::OpenBracket | TokenKind::OpenBrace)
    })?;
    let Ok(start) = usize::try_from(open.at) else { return None };
    Some((name.text, item.get(start..)?))
}
