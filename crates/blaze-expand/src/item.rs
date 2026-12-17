//! Item position, the one home of what an item's outer attributes ask the expander for, in the
//! Reference's order ("Attributes", "Procedural macros"; rustc's `take_first_attr`): each outer
//! attribute in turn, a `#[cfg_attr(..)]` replaced in place by what it leaves under the unit's
//! cfg set and read again, a `#[cfg(..)]` removed when true and the item gone when false; the
//! first attribute whose path names an attribute macro takes the item without that attribute
//! ([`ItemAttrs::attr_call`]), later attributes as written; when none does, the derives in
//! order, each on the item as a derive sees it ([`ItemAttrs::derives`]).
//!
//! Which path names an attribute macro, and which definition a derive path names, is the
//! caller's to answer (it resolves names); everything else is here, shared by item resolution
//! and body lowering. A cfg atom is asked of the caller's `atom`
//! (`Err` when the cfg set cannot answer it yet), each attribute read once, no recursion.

use core::{fmt, ops::Range};

use blaze_own::Alloc;
use blaze_own::cap::Vec as CapVec;
use parser::SyntaxKind;

use crate::atoms::wide;
use crate::{
    call::{AlsoCopy, CallSite, Constness, DeriveFacts},
    cfg::{CfgAttrError, CfgPredicateError, cfg_attr_ranges, cfg_predicate_at_with_version},
    derive::{attr_call, derive_meta},
    error::{StreamError, Table},
    extent::ExtentError,
    guarded::{Guarded, GuardedVec, guard},
    tokens::{Ctx, Delim, Edition, Ident, TokenKind, TokenStream, index},
};

/// Why an item's attributes leave no answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ItemAttrsError<E> {
    /// The walk encountered a malformed group or could not build a stream.
    Stream(StreamError),
    /// The `#[cfg_attr(..)]` at this token of the item (as it stood then) has no answer.
    CfgAttr { token: u32, error: CfgAttrError<E> },
    /// The `#[cfg(..)]` at this token of the item (as it stood then) has no answer.
    Cfg { token: u32, error: CfgPredicateError<E> },
    /// The item a derive sees does not parse: the element and the token it stops at
    /// (extent.rs, the one reading of an element's extent).
    Syntax(ExtentError),
    /// An inner `#![cfg]` or `#![cfg_attr]` at this token, inside the item a derive sees:
    /// refused, not applied (what it would remove is the block around it, which rustc refuses
    /// in most positions too).
    InnerCfg { token: u32 },
}

impl<E> From<StreamError> for ItemAttrsError<E> {
    fn from(error: StreamError) -> Self {
        ItemAttrsError::Stream(error)
    }
}

impl<E: fmt::Debug> fmt::Display for ItemAttrsError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ItemAttrsError::Stream(e) => write!(f, "an item's attributes: {e}"),
            ItemAttrsError::CfgAttr { token, error } => write!(f, "the `#[cfg_attr]` at token {token} of an item: {error:?}"),
            ItemAttrsError::Cfg { token, error } => write!(f, "the `#[cfg]` at token {token} of an item: {error}"),
            ItemAttrsError::Syntax(error) => write!(f, "the item a derive sees: {error}"),
            ItemAttrsError::InnerCfg { token } => {
                write!(f, "an inner `#![cfg]` or `#![cfg_attr]` at token {token} of the item a derive sees: not applied, refused")
            }
        }
    }
}

/// The next outer attribute of an item that may be an attribute macro.
#[derive(Debug)]
pub enum NextAttr<'a> {
    /// `#[path]` or `#[path(args)]` (any delimiter), the attribute the tokens `attr` of
    /// [`ItemAttrs::item`]: an attribute macro when `path` (NFC names, `::` kept, no spaces)
    /// resolves to one; then [`ItemAttrs::attr_call`] is its call.
    Call { path: crate::GuardedString<'a>, attr: Range<u32> },
    /// A `#[cfg(..)]` of the item is false: the item is gone, nothing of it expands.
    Removed,
    /// No outer attribute is left.
    End,
}

/// An attribute macro's call: its arguments (inside their delimiters) and the item without
/// the attribute and without the derives written before it, for [`crate::Call::attr`].
pub struct AttrCall<'a> {
    pub args: Option<TokenStream<'a>>,
    pub item: TokenStream<'a>,
    /// How many derive paths the `#[derive(..)]`/`#[derive_const(..)]`s cut from `item` hold:
    /// they are the first `derives_taken` of [`ItemAttrs::derives`]' uses on the same item, in
    /// order, and run before the macro (its caller runs them; the macro never sees them).
    pub derives_taken: usize,
    /// The context of the attribute's path, imported into [`AttrCall::item`] (`None` for
    /// [`ItemAttrs::implicit_call`], where no attribute in the item names the call).
    pub site_ctx: Option<Ctx>,
}

impl AttrCall<'_> {
    /// The [`CallSite`] of this attribute call, with `ctx` in [`AttrCall::item`].
    pub fn call_site(&self, fallback_edition: Edition) -> CallSite {
        match self.site_ctx {
            Some(ctx) => {
                let edition = self.item.edition_of(ctx);
                CallSite { edition, panic_edition: edition, ctx }
            }
            None => CallSite::root(fallback_edition),
        }
    }
}

/// One path of a `#[derive(..)]` or `#[derive_const(..)]`, in order.
#[derive(Debug)]
pub struct DeriveUse<'a> {
    /// As written, `::` kept, no spaces.
    pub path: crate::GuardedString<'a>,
    /// The path's tokens: what a call of this derive is found by ([`crate::same_path`]).
    pub tokens: TokenStream<'a>,
    pub constness: Constness,
}

/// An item's derives and the item as each sees it, for [`crate::Call::derive`].
pub struct Derives<'a> {
    pub uses: GuardedVec<'a, DeriveUse<'a>>,
    /// The item as rustc hands it to a derive: every `#[derive]` gone, each `#[cfg_attr]`
    /// replaced by what it leaves, each `#[cfg]` gone, and a field or variant whose `#[cfg]` is
    /// false gone with its comma.
    pub input: TokenStream<'a>,
    copy: AlsoCopy,
}

impl Derives<'_> {
    /// The facts of the derive `u`: whether the item also derives `Copy`, and its constness.
    pub fn facts(&self, u: &DeriveUse<'_>) -> DeriveFacts {
        DeriveFacts { copy: self.copy, constness: u.constness }
    }

    /// The [`CallSite`] of the derive at `use_index` in [`Derives::uses`], with its path's
    /// context imported into [`Derives::input`].
    pub fn call_site(&mut self, use_index: usize, fallback_edition: Edition) -> Result<CallSite, StreamError> {
        let Some(used) = self.uses.get(use_index) else {
            return Ok(CallSite::root(fallback_edition));
        };
        CallSite::from_path(&used.tokens, 0..used.tokens.len(), &mut self.input, fallback_edition)
    }
}

/// An item's tokens, walked attribute by attribute.
pub struct ItemAttrs<'a> {
    item: TokenStream<'a>,
    /// The token the next outer attribute starts at.
    at: usize,
    cfg_version: bool,
    /// Once a candidate has been offered, every later cfg_attr was expanded
    /// for its input. Advancing the cursor can only remove attributes.
    later_applied: bool,
}

impl<'a> ItemAttrs<'a> {
    /// The walk of `item`: an item's tokens from its first outer attribute.
    pub fn new(item: TokenStream<'a>) -> ItemAttrs<'a> {
        ItemAttrs { item, at: 0, cfg_version: false, later_applied: false }
    }

    /// Enables RFC 2523 `#[cfg(version("..."))]` predicates when `#![feature(cfg_version)]` is active.
    pub fn with_cfg_version(mut self, enabled: bool) -> ItemAttrs<'a> {
        self.cfg_version = enabled;
        self
    }

    /// The item as the walk has left it: the `#[cfg_attr]`s met applied, the true `#[cfg]`s
    /// gone.
    pub fn item(&self) -> &TokenStream<'a> {
        &self.item
    }

    /// The next outer attribute that may be an attribute macro, each `#[cfg_attr]` and
    /// `#[cfg]` before it applied. Derive attributes and `#[name = value]` ones (doc comments)
    /// are passed over.
    pub fn next<E>(&mut self, atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>) -> Result<NextAttr<'a>, ItemAttrsError<E>> {
        let alloc = self.item.allocator();
        loop {
            let at = self.at;
            let Some(close) = outer_attr(&self.item, at)? else { return Ok(NextAttr::End) };
            let meta = meta_at(&self.item, at + 1, close);
            match meta_name(&self.item, &meta) {
                "cfg_attr" => {
                    let attr = attr_copy(&self.item, at, close, meta)?;
                    let metas = with alloc = alloc {
                        cfg_attr_ranges(&attr, self.cfg_version, atom)
                            .map_err(|error| ItemAttrsError::CfgAttr { token: index(at), error })?
                    };
                    self.item = splice(&self.item, at..close + 1, &attr, &metas.0)?;
                }
                "cfg" => {
                    // Remove a run of true predicates with one copy. Commit the
                    // prefix even when the next predicate fails or removes the item.
                    let mut end = at;
                    let outcome = loop {
                        let last = match outer_attr(&self.item, end) {
                            Ok(Some(last)) => last,
                            Ok(None) => break Ok(true),
                            Err(mut error) => {
                                // The malformed group follows the prefix we are about to cut.
                                if let StreamError::MalformedAttribute { token } = &mut error {
                                    *token = index(at);
                                }
                                break Err(ItemAttrsError::Stream(error));
                            }
                        };
                        let inner = meta_at(&self.item, end + 1, last);
                        if meta_name(&self.item, &inner) != "cfg" {
                            break Ok(true);
                        }
                        match cfg_holds(&self.item, at, inner, self.cfg_version, alloc, atom) {
                            Ok(true) => end = last + 1,
                            Ok(false) => break Ok(false),
                            Err(ItemAttrsError::Cfg { token, mut error }) => {
                                // The predicate parser reports source offsets. The
                                // caller sees the item after the true prefix is gone.
                                match &mut error {
                                    CfgPredicateError::Malformed { token }
                                    | CfgPredicateError::NotTakesOne { token }
                                    | CfgPredicateError::UnstableCfgVersion { token } => *token -= index(end - at),
                                    CfgPredicateError::Atom(_) => {}
                                }
                                break Err(ItemAttrsError::Cfg { token, error });
                            }
                            Err(error) => break Err(error),
                        }
                    };
                    if end > at {
                        self.item = splice(&self.item, at..end, &self.item, &[])?;
                    }
                    if !outcome? {
                        return Ok(NextAttr::Removed);
                    }
                }
                _ => {
                    let attr = attr_copy(&self.item, at, close, meta)?;
                    let is_derive = with alloc = alloc {
                        derive_meta(&attr, 2..index(attr.len() - 1)).is_some()
                    };
                    if is_derive {
                        self.at = close + 1;
                        continue;
                    }
                    if let Some((path, _)) = attr_call(&attr) {
                        // The Reference, "Conditional compilation": `cfg_attr` expands to its
                        // attributes; an attribute macro receives the item with the remaining
                        // attributes, so each later `cfg_attr` is applied before it sees them
                        // (icu_collections: `#[zerovec::make_varule(..)] .. #[cfg_attr(p,
                        // zerovec::skip_derive(..))]`, a helper the macro consumes only as such).
                        // A later predicate may be unresolved. Keep this candidate
                        // pending until its input is ready, including across retries.
                        let path = path_text(&attr, path, alloc)?;
                        self.apply_later_cfg_attrs(close + 1, atom)?;
                        self.at = close + 1;
                        return Ok(NextAttr::Call { path, attr: index(at)..index(close + 1) });
                    }
                    self.at = close + 1;
                }
            }
        }
    }

    /// The call of an attribute macro that no attribute in the item names (D104: a blaze
    /// edition binary's root `fn main` is `std::main`'s input unasked, blaze-scope
    /// `IMPLICIT_MAIN`). It stands outermost, before every written attribute, so, as for a
    /// written first attribute ([`ItemAttrs::next`]), each `#[cfg_attr]` is applied before the
    /// macro sees the item, and every other attribute (a `#[cfg]`, a doc, `#[inline]`) stays in
    /// it. No arguments, and no derive is taken (a derive on a fn is refused by the macro's own
    /// expansion, as written).
    pub fn implicit_call<E>(mut self, atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>) -> Result<AttrCall<'a>, ItemAttrsError<E>> {
        self.apply_later_cfg_attrs(0, atom)?;
        Ok(AttrCall { args: None, item: self.item, derives_taken: 0, site_ctx: None })
    }

    /// Each `#[cfg_attr(..)]` among the outer attributes from token `from` on replaced in place
    /// by what it leaves (nested ones applied by [`cfg_attr_metas`]); a loop, read once each.
    fn apply_later_cfg_attrs<E>(&mut self, from: usize, atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>) -> Result<(), ItemAttrsError<E>> {
        if self.later_applied {
            return Ok(());
        }
        let alloc = self.item.allocator();
        let mut out = TokenStream::new_in(alloc);
        let mut copied = 0;
        let mut at = from;
        let mut outcome = Ok(());
        loop {
            let close = match outer_attr(&self.item, at) {
                Ok(Some(close)) => close,
                Ok(None) => break,
                Err(mut error) => {
                    if let StreamError::MalformedAttribute { token } = &mut error {
                        *token = index(out.len() + (at - copied));
                    }
                    outcome = Err(ItemAttrsError::Stream(error));
                    break;
                }
            };
            let meta = meta_at(&self.item, at + 1, close);
            if meta_name(&self.item, &meta) != "cfg_attr" {
                at = close + 1;
                continue;
            }
            for t in copied..at {
                out.push_from(&self.item, t)?;
            }
            let attr = attr_copy(&self.item, at, close, meta)?;
            let ranges = with alloc = alloc { cfg_attr_ranges(&attr, self.cfg_version, atom) };
            let metas = match ranges {
                Ok(metas) => metas,
                Err(error) => {
                    if copied != 0 {
                        copied = at;
                    }
                    outcome = Err(ItemAttrsError::CfgAttr { token: index(out.len()), error });
                    break;
                }
            };
            for range in metas.0.iter() {
                // A nested cfg_attr survives cfg_attr_ranges only if malformed.
                // Materialize the full replacement before reporting its error.
                let inner = attr.peel_invisible(wide(range.start)..wide(range.end));
                if outcome.is_ok() && meta_name(&attr, &inner) == "cfg_attr" {
                    outcome = Err(ItemAttrsError::CfgAttr { token: index(out.len()), error: CfgAttrError::NotCfgAttr });
                }
                push_attr(&mut out, &attr, range.clone())?;
            }
            at = close + 1;
            copied = at;
            if outcome.is_err() {
                break;
            }
        }
        if copied != 0 {
            for t in copied..self.item.len() {
                out.push_from(&self.item, t)?;
            }
            self.item = out;
        }
        outcome?;
        self.later_applied = true;
        Ok(())
    }

    /// The call of the attribute macro at `attr` (a [`NextAttr::Call`]'s): its arguments, and
    /// the item without it and without each `#[derive(..)]`/`#[derive_const(..)]` written
    /// before it; every other attribute before it (a derive's helper, `#[inline]`, a doc) and
    /// everything after it stay as written. The Reference, "Attributes": "active attributes
    /// remove themselves from the form they are on while inert attributes stay on"; "Attribute
    /// macros": "The second TokenStream is the rest of the item, including other attributes on
    /// the item"; "Derive macro helper attributes": a helper is in scope "for attributes that
    /// are applied to that item and are applied lexically after the derive macro invocation".
    /// A derive written first is expanded first (rustc_expand `take_first_attr`), so it is not
    /// in the macro's input; [`AttrCall::derives_taken`] counts its paths for the caller.
    pub fn attr_call(&self, attr: Range<u32>) -> Result<AttrCall<'a>, StreamError> {
        let alloc = self.item.allocator();
        let (start, end) = (wide(attr.start), wide(attr.end));
        if start >= end || outer_attr(&self.item, start)? != Some(end - 1) {
            return Err(StreamError::MalformedAttribute { token: attr.start });
        }
        let tokens = attr_copy(&self.item, start, end - 1, meta_at(&self.item, start + 1, end - 1))?;
        let (path_range, args) = match attr_call(&tokens) {
            Some((path, Some(r))) => (Some(path), Some(tokens.copy_in(wide(r.start)..wide(r.end), alloc)?)),
            Some((path, None)) => (Some(path), None),
            None => (None, None),
        };
        let mut item = TokenStream::new_in(alloc);
        let mut derives_taken = 0;
        let mut at = 0;
        // The outer attributes before the call, each read once: a derive is cut, the rest kept.
        while at < start {
            let Some(close) = outer_attr(&self.item, at)?.filter(|&close| close < start) else {
                return Err(StreamError::MalformedAttribute { token: attr.start });
            };
            let written = attr_copy(&self.item, at, close, meta_at(&self.item, at + 1, close))?;
            let derive = with alloc = alloc {
                derive_meta(&written, 2..index(written.len() - 1))
            };
            match derive {
                Some((_, paths)) => derives_taken += paths.len(),
                None => {
                    for t in at..close + 1 {
                        item.push_from(&self.item, t)?;
                    }
                }
            }
            at = close + 1;
        }
        for t in (at..start).chain(end..self.item.len()) {
            item.push_from(&self.item, t)?;
        }
        let site_ctx = match path_range {
            Some(path) => match usize::try_from(path.start).ok().zip(usize::try_from(path.end).ok()) {
                Some((s, e)) => match crate::call::path_ctx_in(&tokens, s..e) {
                    Some(ctx) => Some(item.import_ctx(&tokens, ctx)?),
                    None => None,
                },
                None => None,
            },
            None => None,
        };
        Ok(AttrCall { args, item, derives_taken, site_ctx })
    }

    /// Whether the attribute `attr` (a [`NextAttr::Call`]'s, tokens of [`ItemAttrs::item`]) is
    /// written with the path `path` (a stream holding one path): equal word by word
    /// ([`crate::same_path`]), so an item of a file's text and one an expansion wrote are found
    /// alike, a `$crate` head held as one token, as a `$` then `crate`, or rendered `crate`.
    pub fn attr_is(&self, attr: Range<u32>, path: &TokenStream<'_>) -> bool {
        if wide(attr.end) > self.item.len() || attr.end.saturating_sub(attr.start) < 3 {
            return false;
        }
        // `#`, `[`, then the path (inside the invisible groups that are all of a `$m:meta`).
        let meta = meta_at(&self.item, wide(attr.start) + 1, wide(attr.end) - 1);
        let start = meta.start;
        match crate::attr_path::path_end(&self.item, start) {
            Some(end) if end <= meta.end => crate::attr_path::same_path(&self.item, start..end, path, 0..path.len()),
            Some(_) | None => false,
        }
    }

    /// When no attribute macro took the item: the rest of its outer attributes applied, then its
    /// derives in order and the item as they see it. `None` when a `#[cfg]` of the item is
    /// false.
    pub fn derives<E>(mut self, atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>) -> Result<Option<Derives<'a>>, ItemAttrsError<E>> {
        loop {
            match self.next(atom)? {
                NextAttr::End => break,
                NextAttr::Removed => return Ok(None),
                NextAttr::Call { .. } => {}
            }
        }
        let alloc = self.item.allocator();
        let mut uses = with alloc = alloc { GuardedVec::empty() };
        let mut at = 0;
        while let Some(close) = outer_attr(&self.item, at)? {
            let attr = attr_copy(&self.item, at, close, meta_at(&self.item, at + 1, close))?;
            let derive = with alloc = alloc {
                derive_meta(&attr, 2..index(attr.len() - 1))
            };
            if let Some((constness, paths)) = derive {
                for p in paths.iter() {
                    uses.try_reserve(1, Table::Tokens)?;
                    let tokens = attr.copy_in(wide(p.start)..wide(p.end), alloc)?;
                    uses.push(DeriveUse { path: path_text(&attr, p.clone(), alloc)?, tokens, constness });
                }
            }
            at = close + 1;
        }
        let copy = match uses.iter().any(|u| u.path.rsplit(':').next() == Some("Copy")) {
            true => AlsoCopy::Yes,
            false => AlsoCopy::No,
        };
        let input = with alloc = alloc {
            derive_input(&self.item, self.cfg_version, atom)
        };
        let Some(mut input) = input? else { return Ok(None) };
        // The stripped item need not contain the paths' marks. Assign their context
        // indices in source order, even when callers resolve only a subset of derives.
        for used in uses.iter() {
            if let Some(ctx) = crate::call::path_ctx_in(&used.tokens, 0..used.tokens.len()) {
                input.import_ctx(&used.tokens, ctx)?;
            }
        }
        Ok(Some(Derives { uses, input, copy }))
    }
}

/// The `]` of the attribute `#[..]` at `at` of `item`, when one starts there.
fn outer_attr(item: &TokenStream<'_>, at: usize) -> Result<Option<usize>, StreamError> {
    let list = item.tokens();
    let hash = matches!(list.get(at).map(|t| t.kind), Some(TokenKind::Punct { char: '#', .. }));
    let bracket = matches!(list.get(at + 1).map(|t| t.kind), Some(TokenKind::Open(Delim::Bracket)));
    if !hash || !bracket {
        return Ok(None);
    }
    item.close_of(at + 1).map(Some).ok_or(StreamError::MalformedAttribute { token: index(at) })
}

/// The meta of the attribute whose `[` is at `open` and `]` at `close` (`cfg(x)` of
/// `#[cfg(x)]`): its tokens without the invisible groups that are all of it, as `#[$attr]`
/// writes a `$attr:meta` fragment (libc's `s!`, pin-project-lite).
fn meta_at(item: &TokenStream<'_>, open: usize, close: usize) -> Range<usize> {
    item.peel_invisible(open + 1..close)
}

#[cfg(test)]
#[test]
fn missing_attribute_close_is_not_the_end_of_the_walk() {
    let alloc = blaze_own::testing::heap().alloc();
    for source in ["#[bad]", "#[first] #[bad]", "#[cfg(enabled)] #[bad]"] {
        let stream = crate::lex(source, Edition::E2021, alloc).expect("attributes");
        let mut walk = ItemAttrs::new(stream.copy_in(0..stream.len() - 1, alloc).expect("truncated stream"));
        let mut atom = |_: &str, _: Option<&str>| Ok::<bool, ()>(true);
        let token = if source.starts_with("#[first]") { 4 } else { 0 };
        assert_eq!(walk.next(&mut atom).expect_err("unclosed attribute"),
            ItemAttrsError::Stream(StreamError::MalformedAttribute { token }));
    }
}

#[cfg(test)]
#[test]
fn missing_close_after_cfg_attr_keeps_the_replacement_and_rebases_the_error() {
    let alloc = blaze_own::testing::heap().alloc();
    let item = crate::lex("#[first] #[cfg_attr(all(), second)] #[third] #[bad]", Edition::E2021, alloc).unwrap();
    let mut walk = ItemAttrs::new(item.copy_in(0..item.len() - 1, alloc).unwrap());
    assert_eq!(walk.next(&mut |_, _| Ok::<bool, ()>(true)).expect_err("unclosed attribute"),
        ItemAttrsError::Stream(StreamError::MalformedAttribute { token: 12 }));
    let words = walk.item().tokens().iter()
        .filter(|token| matches!(token.kind, TokenKind::Ident { .. }))
        .map(|token| walk.item().text_of(token));
    assert!(words.eq(["first", "second", "third", "bad"]));
}

#[cfg(test)]
#[test]
fn attr_is_rejects_ranges_outside_the_item() {
    let alloc = blaze_own::testing::heap().alloc();
    let item = ItemAttrs::new(crate::lex("#[a] struct S;", Edition::E2021, alloc).expect("item"));
    let path = crate::lex("a", Edition::E2021, alloc).expect("path");
    assert!(item.attr_is(0..4, &path));
    assert!(!item.attr_is(0..0, &path));
    assert!(!item.attr_is(0..u32::MAX, &path));
}

/// Whether the `#[cfg(pred)]` at `at` holds, `meta` its `cfg(pred)`.
fn cfg_holds<E>(
    item: &TokenStream<'_>,
    at: usize,
    meta: Range<usize>,
    cfg_version: bool,
    alloc: Alloc<'_>,
    atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>,
) -> Result<bool, ItemAttrsError<E>> {
    let open = meta.start + 1;
    let inside = match item.close_of(open) {
        Some(end) if end + 1 == meta.end
            && item.tokens().get(open).map(|t| t.kind) == Some(TokenKind::Open(Delim::Paren))
            && item.tokens().get(end).map(|t| t.kind) == Some(TokenKind::Close(Delim::Paren)) => open + 1..end,
        Some(_) | None => open..open,
    };
    cfg_predicate_at_with_version(item, inside, cfg_version, alloc, atom).map_err(|error| ItemAttrsError::Cfg { token: index(at), error })
}

/// The first name of the meta `meta` (`cfg` of `cfg(..)`), or `""`.
fn meta_name<'s>(item: &'s TokenStream<'_>, meta: &Range<usize>) -> &'s str {
    if meta.start < meta.end && matches!(item.tokens().get(meta.start).map(|t| t.kind), Some(TokenKind::Ident { .. })) {
        item.text_at(meta.start)
    } else {
        ""
    }
}

/// The attribute `#[meta]` at `at`..=`close` as a stream of its own, `meta` its meta's
/// tokens: the item's tokens copied, the invisible groups that were all of the meta (a
/// `$attr:meta` fragment's) left out, so cfg.rs reads `#[cfg_attr(..)]` as written.
fn attr_copy<'a>(item: &TokenStream<'a>, at: usize, close: usize, meta: Range<usize>) -> Result<TokenStream<'a>, StreamError> {
    let alloc = item.allocator();
    if meta.start == at + 2 && meta.end == close {
        return item.copy_in(at..close + 1, alloc);
    }
    let mut out = TokenStream::new_in(alloc);
    out.push_from(item, at)?;
    out.push_from(item, at + 1)?;
    for t in meta {
        out.push_from(item, t)?;
    }
    out.push_from(item, close)?;
    Ok(out)
}

/// A path for resolution, with NFC names, `::` kept and no spaces (a `$` then `crate` as `$crate`).
fn path_text<'a>(attr: &TokenStream<'_>, path: Range<u32>, alloc: Alloc<'a>) -> Result<crate::GuardedString<'a>, StreamError> {
    let mut out = crate::GuardedString::new_in(alloc);
    let mut scratch = crate::GuardedString::new_in(alloc);
    for at in path {
        let token = attr.tokens().get(wide(at)).ok_or(StreamError::MalformedAttribute { token: at })?;
        match token.kind {
            TokenKind::Punct { char, .. } => {
                out.check_output(char.len_utf8())?;
                out.push_char(char);
            }
            TokenKind::Ident { .. } => out.push_output(Ident(attr.text_of(token)).nfc(&mut scratch)?)?,
            TokenKind::Literal { .. } | TokenKind::Open(_) | TokenKind::Close(_) => {
                out.push_output(attr.text_of(token))?;
            }
        }
    }
    Ok(out)
}

fn push_attr(out: &mut TokenStream<'_>, attr: &TokenStream<'_>, meta: Range<u32>) -> Result<(), StreamError> {
    out.push_from(attr, 0)?;
    out.push_from(attr, 1)?;
    for m in meta {
        out.push_from(attr, wide(m))?;
    }
    out.push_from(attr, attr.len() - 1)
}

/// `item` with the tokens `cut` replaced by `#[meta]` for each meta range of `attr` (an
/// attribute's tokens, from its `#`).
fn splice<'a>(item: &TokenStream<'a>, cut: Range<usize>, attr: &TokenStream<'_>, metas: &[Range<u32>]) -> Result<TokenStream<'a>, StreamError> {
    let mut out = TokenStream::new_in(item.allocator());
    for t in 0..cut.start {
        out.push_from(item, t)?;
    }
    for meta in metas {
        push_attr(&mut out, attr, meta.clone())?;
    }
    for t in cut.end..item.len() {
        out.push_from(item, t)?;
    }
    Ok(out)
}

/// One change [`derive_input`] makes to the item: the tokens `cut` go, and in their place, when
/// `with` holds what a `#[cfg_attr]` leaves (its tokens from the `#`, and each meta it leaves
/// as a range of them), each meta written as `#[meta]`.
struct Edit<'a> {
    cut: Range<usize>,
    with: Option<(TokenStream<'a>, Guarded<'a, CapVec<Range<u32>>>)>,
}

/// The item a derive sees ([`Derives::input`]), from `item` with its own outer attributes
/// applied; `None` when a false `cfg` of the item itself removes it.
///
/// The Reference, "Conditional compilation": a false `cfg` removes the thing it is on, and a
/// derive's input is the item after `cfg` and `cfg_attr` are applied (rustc's `cfg_eval`, every
/// node of it). The item is parsed once (extent.rs) and an attribute's element is the parser's
/// node it is an attribute of: a field, a variant, a generic parameter, a statement, an arm,
/// an expression. A false `cfg` removes that node whole, with the comma that ends it and WITH
/// EVERY ATTRIBUTE IT CARRIES, the ones written before the `cfg` too
/// (`#[command(flatten)] #[cfg(feature = "x")] f: F,`; a doc comment is a `#[doc]` of the same
/// field). Each attribute is read once, in order, and nothing of an element after its first
/// false `cfg` is asked. No comma or `<`/`>` is counted here: reth-ethereum-forks'
/// `ChainHardforks` (`map: BTreeMap<&'static str, ForkCondition>,` under a false `cfg`,
/// tempo-chainspec t1545) had a walk that did cut the field at its type's comma.
fn derive_input<'a, E>(
    item: &TokenStream<'a>,
    cfg_version: bool,
    atom: &mut dyn FnMut(&str, Option<&str>) -> Result<bool, E>,
) -> Result<Option<TokenStream<'a>>, ItemAttrsError<E>> using alloc: Alloc<'a> {
    let tree = crate::extent::item(item, alloc).map_err(ItemAttrsError::Syntax)?;
    let list = item.tokens();
    let mut edit_storage = guard(CapVec::<Edit<'a>>::new(), alloc);
    let edits = &mut edit_storage.0;
    let mut node = 0;
    while node < tree.len() {
        if tree.kind(node) != SyntaxKind::ATTR {
            node += 1;
            continue;
        }
        let this = node;
        let attr = tree.range(this);
        // From its `#` to its `]`: the range is the whole node, with an invisible group that
        // is all of the attribute.
        let at = tree.token(this);
        let malformed = || StreamError::MalformedAttribute { token: index(at) };
        let mut close = attr.end.checked_sub(1).ok_or_else(malformed)?;
        while close > at && list.get(close).ok_or_else(malformed)?.kind == TokenKind::Close(Delim::Invisible) {
            close -= 1;
        }
        node = tree.past(this);
        let meta = crate::extent::meta_of(item, &tree, this);
        if matches!(list.get(at + 1).map(|t| t.kind), Some(TokenKind::Punct { char: '!', .. })) {
            // An inner attribute (`{ #![cfg(x)] .. }` in a default's block).
            if matches!(meta_name(item, &meta), "cfg" | "cfg_attr") {
                return Err(ItemAttrsError::InnerCfg { token: index(at) });
            }
            continue;
        }
        // Each attribute contributes at most one edit, including owner removal.
        crate::limit::check_table::<Edit<'a>>(edits.len(), 1, Table::Tokens)?;
        edits.try_reserve(1).map_err(|_| StreamError::TooLarge { table: Table::Tokens })?;
        // A derive by any path (libc writes `::core::prelude::v1::derive(..)`) goes.
        if derive_meta(item, index(meta.start)..index(meta.end)).is_some() {
            edits.push(Edit { cut: attr, with: None });
            continue;
        }
        let owner_goes = match meta_name(item, &meta) {
            "cfg" => {
                let holds = cfg_holds(item, at, meta, cfg_version, alloc, atom)?;
                if holds {
                    edits.push(Edit { cut: attr, with: None });
                }
                !holds
            }
            "cfg_attr" => {
                let copy = attr_copy(item, at, close, meta)?;
                let mut metas = cfg_attr_ranges(&copy, cfg_version, atom)
                    .map_err(|error| ItemAttrsError::CfgAttr { token: index(at), error })?;
                // What it leaves, with any derive it leaves gone and a `cfg` it leaves applied.
                let mut kept = 0;
                let mut removed = false;
                for i in 0..metas.0.len() {
                    let meta = metas.0.get(i).ok_or_else(malformed)?;
                    // Read a forwarded `$m:meta` inside its wrappers. Keep the
                    // original range, including wrappers, for inert attributes.
                    let inner = copy.peel_invisible(wide(meta.start)..wide(meta.end));
                    if derive_meta(&copy, index(inner.start)..index(inner.end)).is_some() {
                        continue;
                    }
                    if meta_name(&copy, &inner) == "cfg" {
                        removed = !cfg_holds(&copy, at, inner, cfg_version, alloc, atom)?;
                        if removed {
                            break;
                        }
                        continue;
                    }
                    metas.0.swap(i, kept);
                    kept += 1;
                }
                if !removed {
                    metas.0.truncate(kept);
                    edits.push(Edit { cut: attr, with: Some((copy, metas)) });
                }
                removed
            }
            _ => false,
        };
        if owner_goes {
            // The element the attribute is on; the item's own (node 0) removes the item.
            let owner = match tree.parent(this) {
                None | Some(0) => return Ok(None),
                Some(owner) => owner,
            };
            let cut = tree.removal(owner);
            // What was changed inside it goes with it: its attributes before this one too.
            // Edits are in source order. Each superseded edit is popped only once.
            while matches!(edits.last(), Some(e) if e.cut.start >= cut.start) {
                let _ = edits.pop();
            }
            edits.push(Edit { cut, with: None });
            node = node.max(tree.past(owner));
        }
    }
    let mut out = TokenStream::new_in(alloc);
    let mut at = 0;
    for edit in edits.iter() {
        for t in at..edit.cut.start {
            out.push_from(item, t)?;
        }
        if let Some((attr, metas)) = &edit.with {
            for meta in metas.0.iter() {
                push_attr(&mut out, attr, meta.clone())?;
            }
        }
        at = edit.cut.end;
    }
    for t in at..item.len() {
        out.push_from(item, t)?;
    }
    Ok(Some(out))
}

#[cfg(test)]
#[test]
fn cfg_cannot_silently_discard_trailing_tokens() {
    let alloc = blaze_own::testing::heap().alloc();
    let item = crate::lex("#[cfg(on) extra] struct S;", Edition::E2021, alloc).expect("item");
    let mut walk = ItemAttrs::new(item);
    assert!(matches!(walk.next(&mut |_, _| Ok::<bool, ()>(true)),
        Err(ItemAttrsError::Cfg { error: CfgPredicateError::Malformed { .. }, .. })));
}

#[cfg(test)]
#[test]
fn resolution_normalizes_names_but_keeps_cfg_strings_and_input_spelling() {
    let alloc = blaze_own::testing::heap().alloc();
    let item = crate::lex(
        "#[cfg(cafe\u{301} = \"e\u{301}\")] #[a::r#e\u{301}] struct S;",
        Edition::E2021,
        alloc,
    ).expect("item");
    let mut walk = ItemAttrs::new(item);
    let next = walk.next(&mut |name, value| {
        assert_eq!((name, value), ("café", Some("e\u{301}")));
        Ok::<bool, ()>(true)
    }).expect("attribute");
    let NextAttr::Call { path, .. } = next else { panic!("missing attribute") };
    assert_eq!(path.as_str(), "a::é");
    assert_eq!(walk.item().text_at(5), "e\u{301}");
}

#[cfg(test)]
#[test]
fn outer_cfg_runs_keep_the_first_unresolved_predicate_and_its_coordinates() {
    let alloc = blaze_own::testing::heap().alloc();
    let item = crate::lex(
        "#[cfg(all())] #[cfg(on)] #[cfg(not())] #[cfg(later)] struct S;",
        Edition::E2021,
        alloc,
    ).expect("item");
    let mut walk = ItemAttrs::new(item);
    let result = walk.next(&mut |name, _| {
        assert_eq!(name, "on");
        Ok::<bool, ()>(true)
    });
    assert!(matches!(result, Err(ItemAttrsError::Cfg {
        token: 0,
        error: CfgPredicateError::NotTakesOne { token: 4 },
    })));
    assert_eq!(walk.item().text_at(4), "not");
}

#[cfg(test)]
#[test]
fn outer_cfg_attr_batch_expands_once_before_later_cfg_checks() {
    let alloc = blaze_own::testing::heap().alloc();
    let item = crate::lex(
        "#[first] #[cfg_attr(a, second, cfg(b))] #[cfg_attr(c, gone)] #[last] struct S;",
        Edition::E2021,
        alloc,
    ).expect("item");
    let mut walk = ItemAttrs::new(item);
    let mut asked = ["a", "c", "b"].into_iter();
    let mut atom = |name: &str, _: Option<&str>| {
        assert_eq!(asked.next(), Some(name));
        Ok::<bool, ()>(name != "c")
    };
    for (name, start) in [("first", 0), ("second", 4), ("last", 8)] {
        let NextAttr::Call { path, attr } = walk.next(&mut atom).expect("attribute") else {
            panic!("missing attribute");
        };
        assert_eq!(path.as_str(), name);
        assert_eq!(attr, start..start + 4);
    }
    assert!(matches!(walk.next(&mut atom), Ok(NextAttr::End)));
    assert_eq!(asked.next(), None);
}

#[cfg(test)]
#[test]
fn later_cfg_attr_error_keeps_prior_replacements_and_the_unread_tail() {
    let alloc = blaze_own::testing::heap().alloc();
    let item = crate::lex(
        "#[first] #[cfg_attr(all(), second)] #[third] #[cfg_attr(, bad)] #[last] struct S;",
        Edition::E2021,
        alloc,
    ).expect("item");
    let mut walk = ItemAttrs::new(item);
    assert!(matches!(walk.next(&mut |_, _| Ok::<bool, ()>(true)), Err(ItemAttrsError::CfgAttr {
        token: 12, error: CfgAttrError::NoPredicate { .. },
    })));
    let words = walk.item().tokens().iter()
        .filter(|token| matches!(token.kind, TokenKind::Ident { .. }))
        .map(|token| walk.item().text_of(token));
    assert!(words.eq(["first", "second", "third", "cfg_attr", "bad", "last", "struct", "S"]));
}

#[cfg(test)]
#[test]
fn unresolved_later_cfg_attr_does_not_skip_the_pending_call() {
    let alloc = blaze_own::testing::heap().alloc();
    let item = crate::lex(
        "#[first] #[cfg_attr(a, second)] #[cfg_attr(b, third)] struct S;",
        Edition::E2021,
        alloc,
    ).expect("item");
    let mut walk = ItemAttrs::new(item);
    assert!(matches!(walk.next(&mut |name, _| if name == "a" { Ok(true) } else { Err(()) }),
        Err(ItemAttrsError::CfgAttr { token: 8, error: CfgAttrError::Predicate(CfgPredicateError::Atom(())) })));
    let NextAttr::Call { path, attr } = walk.next(&mut |name, _| {
        assert_eq!(name, "b");
        Ok::<bool, ()>(true)
    }).expect("resolved") else {
        panic!("missing first attribute");
    };
    assert_eq!(path.as_str(), "first");
    assert_eq!(attr, 0..4);
    assert_eq!(walk.item().text_at(10), "third");
}

#[cfg(test)]
#[test]
fn field_cfg_keeps_meta_order_and_discards_superseded_edits() {
    let alloc = blaze_own::testing::heap().alloc();
    let item = crate::lex(
        "struct S {
            #[cfg_attr(on, first, cfg(on), second, derive(Clone), third)] x: u8,
            #[cfg_attr(on, gone)] #[cfg(off)] y: u8,
            #[cfg_attr(on, last)] z: u8,
        }",
        Edition::E2021,
        alloc,
    ).expect("item");
    let derives = ItemAttrs::new(item)
        .derives(&mut |name, _| Ok::<bool, ()>(name == "on"))
        .expect("attributes apply")
        .expect("the struct stays");
    let input = &derives.input;
    let words = input.tokens().iter()
        .filter(|token| matches!(token.kind, TokenKind::Ident { .. }))
        .map(|token| input.text_of(token));
    assert!(words.eq(["struct", "S", "first", "second", "third", "x", "u8", "last", "z", "u8"]));
}

#[cfg(test)]
#[test]
fn field_cfg_attr_applies_forwarded_metas() {
    let alloc = blaze_own::testing::heap().alloc();
    let edition = Edition::E2021;
    let ctx = Ctx::root(edition);
    let template = crate::lex("struct S { #[cfg_attr(on, fragment)] x: u8, y: u8 }", edition, alloc)
        .expect("item");
    for (meta, keep) in [("cfg(off)", false), ("cfg(on)", true), ("derive(Clone)", true)] {
        let mut item = TokenStream::new_in(alloc);
        for at in 0..template.len() {
            if template.text_at(at) == "fragment" {
                let fragment = crate::lex(meta, edition, alloc).expect("meta");
                item.open(Delim::Invisible, ctx).expect("open");
                for i in 0..fragment.len() {
                    item.push_from(&fragment, i).expect("copy meta");
                }
                item.close(Delim::Invisible, ctx).expect("close");
            } else {
                item.push_from(&template, at).expect("copy item");
            }
        }
        let derives = ItemAttrs::new(item)
            .derives(&mut |name, _| Ok::<bool, ()>(name == "on"))
            .expect("attributes apply")
            .expect("the struct stays");
        let input = &derives.input;
        let has = |name: &str| input.tokens().iter().any(|token| input.text_of(token) == name);
        assert_eq!(has("x"), keep);
        assert!(has("y"));
        assert!(!has("cfg_attr") && !has("cfg") && !has("derive"));
    }
}
