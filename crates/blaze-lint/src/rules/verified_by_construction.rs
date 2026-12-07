#![blaze::spelling_table = "verified_by attribute and Verified* proof-token constructor spellings checked by verified-by-construction"]
//! `verified-by-construction` (`blaze::verified_by_construction`, deny-by-default, Rule 74):
//! enforces `#[blaze::verified_by(verifier_fn)]` proof-token invariants at item grain:
//!
//! 1. Refuses malformed `#[blaze::verified_by]` attributes (missing or invalid verifier function).
//! 2. Refuses `pub` fields on `#[blaze::verified_by(verifier_fn)]` structs (which would allow
//!    unverified struct-literal construction outside `verifier_fn`).
//! 3. Refuses constructing `Verified<Upper>... { ... }` proof structs directly inside functions
//!    that are not named as verifiers (`verify_*`, `check_*`, `validate_*`, `decode_verified*`,
//!    `from_verified*`), pointing to `#[blaze::verified_by(verifier_fn)]`.
//!
//! Strictly item-local (`whole == split`), `#![no_std]`, `#![forbid(unsafe_code)]`, zero `as` casts.

use blaze_own::{Alloc, DropWith, cap::Vec};

use crate::engine::K;
use crate::rules::scope_track::{is_locally_allowed, matching_angle_close};
use crate::rules::{Kind, Module, Sink, View, find_fn_parts, nested_item_end};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::VerifiedByConstruction,
    template: Template::VerifiedByConstruction,
    name: "verified-by-construction",
    lint: "verified_by_construction",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "malformed-verified-by",
            message: "`#[blaze::verified_by(verifier_fn)]` must name a single verifier function path \
                      (Rule 74 verify-once)",
        },
        Kind {
            name: "pub-field-in-verified-by",
            message: "`#[blaze::verified_by(..)]` proof struct exposes a `pub` field, permitting \
                      unverified struct-literal construction outside its verifier function: keep \
                      fields private and expose read-only getters (Rule 74)",
        },
        Kind {
            name: "unchecked-verified-ctor",
            message: "constructing a `Verified*` proof struct directly outside its designated \
                      `#[blaze::verified_by(verifier_fn)]` verifier function bypasses Rule-74 \
                      verification: mint it exclusively through its verifier function",
        },
    ],
};

const MALFORMED_ATTR: u8 = 0;
const PUB_FIELD: u8 = 1;
const UNCHECKED_CTOR: u8 = 2;

struct Frame {
    open: usize,
    close: usize,
    skip_to: usize,
}

pub(crate) struct Stream {
    ctors: Vec<Frame>,
    fields: Vec<Frame>,
}

impl Stream {
    pub(crate) fn new() -> Self {
        Self { ctors: Vec::new(), fields: Vec::new() }
    }

    pub(crate) fn finish(self, alloc: Alloc<'_>) {
        self.ctors.drop_with(alloc);
        self.fields.drop_with(alloc);
    }

    pub(crate) fn token(&mut self, view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
        while self.ctors.last().is_some_and(|frame| i >= frame.close) {
            self.ctors.pop();
        }
        while self.fields.last().is_some_and(|frame| i >= frame.close) {
            self.fields.pop();
        }
        if let Some(frame) = self.fields.last_mut()
            && i > frame.open && i >= frame.skip_to
        {
            if let Some(close) = view.closing(i) {
                frame.skip_to = close + 1;
            } else if view.is_ident(i, "pub") && !is_locally_allowed(view, i, "verified_by_construction") {
                let end = if view.punct(i + 1, b'(') { view.closing(i + 1).unwrap_or(i) } else { i };
                frame.skip_to = end + 1;
                sink.report(view.span(i, end), PUB_FIELD);
            }
        }

        let Some(tok) = view.tok(i) else { return };
        if !tok.in_attr()
            && let Some(frame) = self.ctors.last_mut()
            && i > frame.open && i >= frame.skip_to
        {
            if let Some(end) = nested_item_end(view, i) {
                frame.skip_to = end + 1;
            } else if !tok.after_dot() && !tok.after_colons()
                && matches!(view.ident(i), Some("struct" | "enum"))
                && view.ident(i + 1).is_some()
            {
                frame.skip_to = local_adt_end(view, i + 2, frame.close);
            } else if let Some(name) = view.ident(i)
                && is_verified_proof_type(name) && !tok.after_dot()
            {
                check_ctor(view, sink, i, frame.close);
            }
        }

        if tok.in_attr() || tok.after_dot() || tok.after_colons() {
            return;
        }
        if view.is_ident(i, "struct") && let Some((open, close)) = checked_fields(view, sink, i) {
            with alloc = sink.alloc {
                self.fields.push(Frame { open, close, skip_to: 0 });
            }
        } else if view.is_ident(i, "fn")
            && let Some(fn_name) = view.ident(i + 1)
            && !is_verifier_fn_name(fn_name)
            && !is_locally_allowed(view, i, "verified_by_construction")
            && let Some((_, _, open, close)) = find_fn_parts(view, i)
        {
            with alloc = sink.alloc {
                self.ctors.push(Frame { open, close, skip_to: 0 });
            }
        }
    }
}

fn local_adt_end(view: &View<'_, '_>, mut i: usize, limit: usize) -> usize {
    while i < limit {
        match view.kind(i) {
            Some(K::P(b';')) => return i + 1,
            Some(K::P(b'{')) => return view.closing(i).map_or(limit, |end| end + 1),
            Some(K::P(b'(' | b'[')) => i = view.closing(i).map_or(limit, |end| end + 1),
            _ => i += 1,
        }
    }
    limit
}

fn check_ctor(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, limit: usize) {
    let mut brace = i + 1;
    if brace + 2 < limit && view.colons(brace) && view.punct(brace + 2, b'<')
        && let Some(close) = matching_angle_close(view, brace + 2)
    {
        brace = close + 1;
    }
    if brace < limit && view.punct(brace, b'{') && !is_type_decl_context(view, i)
        && !is_locally_allowed(view, i, "verified_by_construction")
    {
        sink.report(view.span(i, brace), UNCHECKED_CTOR);
    }
}

fn is_verifier_fn_name(name: &str) -> bool {
    name == "verify"
        || name.starts_with("verify_")
        || name.starts_with("check_")
        || name.starts_with("validate_")
        || name.starts_with("decode_verified")
        || name.starts_with("from_verified")
}

fn is_verified_proof_type(ident: &str) -> bool {
    let Some(rest) = ident.strip_prefix("Verified") else {
        return false;
    };
    rest.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
}

/// Checks outer attributes immediately preceding `struct` at `struct_idx` for
/// `#[blaze::verified_by(...)]`; if present, validates the attribute arguments and checks that
/// no struct field is `pub`.
fn checked_fields(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, struct_idx: usize) -> Option<(usize, usize)> {
    let mut p = struct_idx;
    // Walk back past visibility (`pub`, `pub(...)`).
    if p > 0 {
        if view.punct(p - 1, b')')
            && let Some(open) = view.opening(p - 1)
            && open > 0
            && view.is_ident(open - 1, "pub")
        {
            p = open - 1;
        } else if view.is_ident(p - 1, "pub") {
            p -= 1;
        }
    }

    let mut has_verified_by = false;
    // Walk back across contiguous outer `#[...]` attributes.
    while p > 0 {
        let close = p - 1;
        if !view.punct(close, b']') {
            break;
        }
        let Some(open) = view.opening(close) else { break };
        if open == 0 || !view.punct(open - 1, b'#') {
            break;
        }
        if let Some(valid) = parse_verified_by_attr_tokens(view, open, close) {
            has_verified_by = true;
            if !valid && !is_locally_allowed(view, open - 1, "verified_by_construction") {
                sink.report(view.span(open - 1, close), MALFORMED_ATTR);
            }
        }
        p = open - 1;
    }

    if !has_verified_by || is_locally_allowed(view, struct_idx, "verified_by_construction") {
        return None;
    }

    // Advance past `struct Name<...> [where ...]` to `{ ... }` or `( ... )`.
    let mut cur = struct_idx + 2;
    if view.punct(cur, b'<') {
        let close_ang = matching_angle_close(view, cur)?;
        cur = close_ang + 1;
    }
    let len = view.len();
    while cur < len {
        if view.punct(cur, b';') {
            return None;
        }
        if view.punct(cur, b'{') || view.punct(cur, b'(') {
            return Some((cur, view.closing(cur)?));
        }
        cur += 1;
    }
    None
}

/// Returns `Some(true)` if `open..close` is a valid `#[blaze::verified_by(ident_path)]`,
/// `Some(false)` if it is `#[blaze::verified_by...]` with missing/malformed args, or `None` for
/// any other attribute.
fn parse_verified_by_attr_tokens(view: &View<'_, '_>, open: usize, close: usize) -> Option<bool> {
    let k = open + 1;
    if !(k + 3 < close
        && view.is_ident(k, "blaze")
        && view.colons(k + 1)
        && view.is_ident(k + 3, "verified_by"))
    {
        return None;
    }
    let after = k + 4;
    if after >= close || !view.punct(after, b'(') {
        return Some(false);
    }
    let Some(paren_close) = view.closing(after) else {
        return Some(false);
    };
    if paren_close + 1 != close || paren_close <= after + 1 {
        return Some(false);
    }
    // Validate `ident (:: ident)*`.
    let mut cur = after + 1;
    let mut expect_ident = true;
    while cur < paren_close {
        if expect_ident {
            if view.ident(cur).is_none() {
                return Some(false);
            }
            cur += 1;
            expect_ident = false;
        } else if cur + 1 < paren_close && view.colons(cur) {
            cur += 2;
            expect_ident = true;
        } else {
            return Some(false);
        }
    }
    Some(!expect_ident)
}


fn is_type_decl_context(view: &View<'_, '_>, ident_idx: usize) -> bool {
    ident_idx > 0
        && matches!(
            view.ident(ident_idx - 1),
            Some("struct" | "enum" | "union" | "trait" | "impl" | "type")
        )
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, none};
    use crate::{Level, Rule, Step, Template};

    const R: Rule = Rule::VerifiedByConstruction;

    #[test]
    fn registration_is_deny_by_default() {
        assert!(R.name() == "verified-by-construction");
        assert!(R.lint() == Some("verified_by_construction"));
        assert!(Template::VerifiedByConstruction.rule() == R);
        for step in [Step::Rust, Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.levels().of(R) == Level::Error);
        }
    }

    #[test]
    fn enforces_verified_by_invariants() {
        assert!(
            found(
                R,
                "#[blaze::verified_by(verify_hdr)]\nstruct VerifiedHeader { pub len: u32 }",
                FILE,
            ) == [("pub-field-in-verified-by", "pub")]
        );
        assert!(
            found(R, "#[blaze::verified_by()]\nstruct Token { x: u32 }", FILE)
                == [("malformed-verified-by", "#[blaze::verified_by()]")]
        );
        assert!(
            found(
                R,
                "fn parse_untrusted(x: u32) -> VerifiedHeader { VerifiedHeader { len: x } }",
                FILE,
            ) == [("unchecked-verified-ctor", "VerifiedHeader {")]
        );

        none(
            R,
            &[
                "#[blaze::verified_by(verify_hdr)]\nstruct VerifiedHeader { len: u32 }",
                "fn verify_hdr(x: u32) -> VerifiedHeader { VerifiedHeader { len: x } }",
                "#[allow(blaze::verified_by_construction)]\nfn forge(x: u32) -> VerifiedHeader { VerifiedHeader { len: x } }",
                "#[test]\nfn t() { let _ = VerifiedHeader { len: 0 }; }",
            ],
        );
    }
}
