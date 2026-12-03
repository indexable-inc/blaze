//! `unproven-unsafe` (`blaze::unproven_unsafe`): warns by default on any `unsafe { ... }` block,
//! `unsafe fn` body, or `unsafe impl` body that does not carry an explicit proof certificate or
//! trusted-axiom boundary marker.
//!
//! Accepted discharges (recognized on the `unsafe` block/item itself, on an enclosing item or
//! statement, or as an inner `#![...]` attribute inside the block/item/module):
//! - `#[blaze::proved(cert = "...")]`
//! - `#[blaze::trusted_axiom(reason = "...")]`
//! - `#[blaze::unsafe_proved(...)]`
//! - Standard lint suppression: `#[allow(blaze::unproven_unsafe)]`,
//!   `#[expect(blaze::unproven_unsafe)]`, `#![allow(blaze::unproven_unsafe)]`,
//!   `#[allow(blaze::general)]`.
//!
//! No heap allocation, no recursion, `#![no_std]`, `#![forbid(unsafe_code)]`.

use crate::engine::K;
use crate::rules::scope_track::{attr_allows_lint, has_enclosing_attr, is_locally_allowed};
use crate::rules::{Kind, Module, Sink, View};
use crate::sequences::{W_EXTERN, W_FN, W_IMPL, W_UNSAFE};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::UnprovenUnsafe,
    template: Template::UnprovenUnsafe,
    name: "unproven-unsafe",
    lint: "unproven_unsafe",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "unproven-unsafe",
        message: "unproven `unsafe`: this `unsafe` has no verified proof certificate; \
                  discharge it via `blaze-verify` (`#[blaze::proved(cert = \"...\")]`) \
                  or mark an irreducible FFI/hardware boundary with `#[blaze::trusted_axiom(reason = \"...\")]`",
    }],
    check,
};

const UNPROVEN_UNSAFE: u8 = 0;

/// Fused single-pass entry point called from `Pass::on_word` on `W_UNSAFE` when `!t.in_attr()`.
#[inline]
pub(crate) fn check_at(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize, saw_hash: bool) {
    let Some(tok) = view.tok(i) else { return };
    if tok.after_dot() {
        return;
    }
    let Some(body_open) = unsafe_body_open(view, i) else {
        return;
    };
    if is_discharged_or_allowed(view, i, body_open, saw_hash) {
        return;
    }
    sink.report(view.span(i, i), UNPROVEN_UNSAFE);
}

pub(crate) fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    let len = view.len();
    let mut i = 0;
    // Bounded: one turn per token.
    while i < len {
        if let Some(tok) = view.tok(i)
            && !tok.in_attr()
            && tok.word() == W_UNSAFE
        {
            check_at(view, sink, i, true);
        }
        i += 1;
    }
}

/// If `unsafe` at `i` introduces an `unsafe { ... }` block, `unsafe fn ... { ... }` body, or
/// `unsafe impl ... { ... }` body, returns the token index of its opening `{`.
///
/// Returns `None` for `unsafe fn(...)` function pointer types, bodyless trait/extern declarations
/// (`unsafe fn foo();`), `unsafe trait`, and `unsafe extern "C" { ... }` blocks.
fn unsafe_body_open(view: &View<'_>, i: usize) -> Option<usize> {
    if view.punct(i + 1, b'{') {
        return Some(i + 1);
    }
    let next = view.tok(i + 1)?;
    if next.k != K::Ident {
        return None;
    }
    match next.word() {
        W_FN => fn_body_open(view, i + 1),
        W_EXTERN => {
            // `unsafe extern fn foo() { ... }` or `unsafe extern "C" fn foo() { ... }`.
            let fn_at = if view.tok(i + 2).is_some_and(|t| t.k == K::Ident && t.word() == W_FN) {
                i + 2
            } else if view.kind(i + 2) == Some(K::Lit)
                && view.tok(i + 3).is_some_and(|t| t.k == K::Ident && t.word() == W_FN)
            {
                i + 3
            } else {
                return None;
            };
            fn_body_open(view, fn_at)
        }
        W_IMPL => find_item_body_brace(view, i + 2),
        _ => None,
    }
}

/// Given `fn` at `fn_at`, returns the `{` opening its body when it is a function definition
/// (named `fn ident ... { ... }`), or `None` for function pointer types (`fn(...)`) and bodyless
/// declarations (`fn ident(...);`).
fn fn_body_open(view: &View<'_>, fn_at: usize) -> Option<usize> {
    if !matches!(view.kind(fn_at + 1), Some(K::Ident | K::Raw)) {
        return None;
    }
    find_item_body_brace(view, fn_at + 2)
}

/// Scans forward from `start` over a function or `impl` header to find its top-level `{` body,
/// jumping over balanced `(...)`, `[...]`, and `<...>` groups and returning `None` on `;`.
fn find_item_body_brace(view: &View<'_>, start: usize) -> Option<usize> {
    let len = view.len();
    let mut p = start;
    let mut angles = 0u32;
    // Bounded: `p` strictly increases each iteration up to `len`.
    while p < len {
        let Some(tok) = view.tok(p) else { break };
        match tok.k {
            K::P(b'(' | b'[') => {
                p = view.closing(p)? + 1;
                continue;
            }
            K::P(b'<') => {
                angles = angles.saturating_add(1);
            }
            K::P(b'>') => {
                let arrow = p > 0 && (view.pair(p - 1, b'-', b'>') || view.pair(p - 1, b'=', b'>'));
                if !arrow {
                    angles = angles.saturating_sub(1);
                }
            }
            K::P(b'{') => {
                if angles == 0 {
                    return Some(p);
                }
                p = view.closing(p)? + 1;
                continue;
            }
            K::P(b';') if angles == 0 => {
                return None;
            }
            _ => {}
        }
        p += 1;
    }
    None
}

/// True when `unsafe` at `i` (with opening `{` at `body_open`) is suppressed by a local
/// `#[allow(blaze::unproven_unsafe)]` / `#[expect(..)]`, an enclosing proof/axiom attribute, or
/// a leading inner `#![blaze::proved(..)]` / `#![blaze::trusted_axiom(..)]` /
/// `#![blaze::unsafe_proved(..)]` / `#![allow(..)]` attribute inside `body_open`.
fn is_discharged_or_allowed(view: &View<'_>, i: usize, body_open: usize, saw_hash: bool) -> bool {
    if !saw_hash {
        return false;
    }
    if is_locally_allowed(view, i, "unproven_unsafe") {
        return true;
    }
    if has_leading_inner_discharge(view, body_open) {
        return true;
    }
    has_enclosing_attr(view, i, attr_discharges_unsafe)
}

/// Checks leading inner attributes `#![...]` immediately inside the `{` at `body_open`.
fn has_leading_inner_discharge(view: &View<'_>, body_open: usize) -> bool {
    let mut k = body_open + 1;
    // Bounded: advances `k` strictly past each leading inner attribute.
    while view.punct(k, b'#') && view.punct(k + 1, b'!') && view.punct(k + 2, b'[') {
        let Some(close) = view.closing(k + 2) else { break };
        if attr_discharges_unsafe(view, k + 2, close)
            || attr_allows_lint(view, k + 2, close, "unproven_unsafe")
        {
            return true;
        }
        k = close + 1;
    }
    false
}

/// True when `view[open_bracket + 1 .. close_bracket]` carries a non-empty
/// `blaze::proved(...)`, `blaze::trusted_axiom(...)`, or `blaze::unsafe_proved(...)` attribute
/// (directly, with leading `::`, `= "..."`, or inside `cfg_attr(..., ...)`).
fn attr_discharges_unsafe(view: &View<'_>, open_bracket: usize, close_bracket: usize) -> bool {
    let mut k = open_bracket + 1;
    // Bounded: advances `k` strictly up to `close_bracket`.
    while k + 3 < close_bracket {
        let at_attr_start = k == open_bracket + 1
            || (k >= open_bracket + 2 && view.punct(k - 1, b','))
            || (k >= open_bracket + 3 && view.colons(k - 2));
        if at_attr_start
            && view.is_ident(k, "blaze")
            && view.colons(k + 1)
            && matches!(view.ident(k + 3), Some("proved" | "trusted_axiom" | "unsafe_proved"))
        {
            let after = k + 4;
            if after < close_bracket && view.punct(after, b'(') {
                if let Some(end_paren) = view.closing(after)
                    && end_paren < close_bracket
                    && has_non_empty_payload(view, after + 1, end_paren)
                {
                    return true;
                }
            } else if after + 1 < close_bracket
                && view.punct(after, b'=')
                && view.kind(after + 1) == Some(K::Lit)
                && view.plain_string(after + 1) != Some("")
            {
                return true;
            }
        }
        k += 1;
    }
    false
}

/// True when `start..end` contains at least one identifier or literal token and no empty `""`
/// string literal (preventing empty `reason = ""` / `cert = ""` placeholders).
fn has_non_empty_payload(view: &View<'_>, start: usize, end: usize) -> bool {
    let mut has_content = false;
    let mut j = start;
    // Bounded: advances `j` strictly up to `end`.
    while j < end {
        match view.kind(j) {
            Some(K::Lit) => {
                if view.plain_string(j) == Some("") {
                    return false;
                }
                has_content = true;
            }
            Some(K::Ident | K::Raw) => {
                has_content = true;
            }
            _ => {}
        }
        j += 1;
    }
    has_content
}

#[cfg(test)]
mod tests {
    use blaze_own::String as OwnString;

    use crate::rules::tests::{FILE, found, kinds, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint, show_message};

    const R: Rule = Rule::UnprovenUnsafe;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "unproven-unsafe");
        assert!(Rule::from_name("unproven-unsafe") == Some(R));
        assert!(R.lint() == Some("unproven_unsafe"));
        assert!(Rule::from_lint("unproven_unsafe") == Some(R));
        assert!(Template::UnprovenUnsafe.rule() == R);
        assert!(!R.typed());
        assert!(!crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }

        let allow = RootMarks::read("#![allow(blaze::unproven_unsafe)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
        let deny = RootMarks::read("#![deny(blaze::unproven_unsafe)]\nfn f() {}");
        assert!(deny.denies(R));
        assert!(deny.rules(Step::Rust.rules()).runs(R));
        assert!(deny.levels(Step::Rust.levels()).of(R) == Level::Error);
    }

    #[test]
    fn flags_bare_unsafe_blocks_fns_and_impls_with_actionable_message() {
        assert!(found(R, "fn read(p: *const u32) -> u32 { unsafe { *p } }", FILE) == [("unproven-unsafe", "unsafe")]);
        assert!(found(R, "unsafe fn raw_read(p: *const u32) -> u32 { *p }", FILE) == [("unproven-unsafe", "unsafe")]);
        assert!(
            found(R, "pub const unsafe extern \"C\" fn raw_c(p: *const u32) -> u32 { *p }", FILE)
                == [("unproven-unsafe", "unsafe")]
        );
        assert!(found(R, "unsafe impl Send for Handle {}", FILE) == [("unproven-unsafe", "unsafe")]);
        assert!(
            found(R, "unsafe impl<T: Sync> Sync for Wrapper<T> where T: Copy {}", FILE)
                == [("unproven-unsafe", "unsafe")]
        );
        // Empty proof / empty reason placeholders must still warn.
        assert!(
            kinds(R, "fn f(p: *const u32) -> u32 { #[blaze::proved()] unsafe { *p } }") == ["unproven-unsafe"]
        );
        assert!(
            kinds(R, "fn f(p: *const u32) -> u32 { #[blaze::trusted_axiom(reason = \"\")] unsafe { *p } }")
                == ["unproven-unsafe"]
        );
        assert!(
            kinds(R, "fn f(p: *const u32) -> u32 { #[blaze::proved] unsafe { *p } }") == ["unproven-unsafe"]
        );
        // Not exempt in test code: unproven unsafe is flagged everywhere unless discharged or allowed.
        assert!(
            found(R, "fn f(p: *const u32) -> u32 { unsafe { *p } }", Scope::file(TestBits::CFG, false, false))
                == [("unproven-unsafe", "unsafe")]
        );

        // Verify the exact diagnostic guidance message.
        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(p: *const u32) -> u32 { unsafe { *p } }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let mut msg = OwnString::new_in(alloc);
        show_message(&only, src, &out, &out.list[0], &mut msg);
        let s = msg.as_str();
        assert!(
            s.contains("unproven `unsafe`: this `unsafe` has no verified proof certificate"),
            "msg: {s}"
        );
        assert!(s.contains("blaze-verify"), "msg: {s}");
        assert!(s.contains("#[blaze::proved(cert = \"...\")]"), "msg: {s}");
        assert!(s.contains("#[blaze::trusted_axiom(reason = \"...\")]"), "msg: {s}");
    }

    #[test]
    fn discharges_with_proved_trusted_axiom_unsafe_proved_allow_and_safe_code() {
        none(
            R,
            &[
                // Safe code emits 0 warnings.
                "fn add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }",
                "struct Safe { x: u32 } impl Safe { fn get(&self) -> u32 { self.x } }",
                // Comments and string literals never trigger.
                "const S: &str = \"unsafe { *p } unsafe fn f() {} unsafe impl Send for T {}\";",
                "// unsafe { *p }\nfn f() {}",
                // Non-body unsafe syntax: fn pointer types, bodyless trait/extern decls, unsafe trait, unsafe extern.
                "fn take(f: unsafe fn(u32) -> u32) -> u32 { let _ = f; 0 }",
                "type RawCb = unsafe extern \"C\" fn(*const u8) -> usize;",
                "trait Marker { unsafe fn raw(&self); }",
                "unsafe trait RawMarker {}",
                "unsafe extern \"C\" { unsafe fn syscall(n: i64) -> i64; }",
                "#[unsafe(no_mangle)]\npub extern \"C\" fn entry() {}",
                // `#[blaze::proved(...)]` on block, statement, enclosing fn, unsafe fn, unsafe impl, inner attr.
                "fn f(p: *const u32) -> u32 { #[blaze::proved(cert = \"blake3:abcd\")] unsafe { *p } }",
                "fn f(p: *const u32) -> u32 { #[blaze::proved(cert = \"blake3:abcd\")] let v = unsafe { *p }; v }",
                "#[blaze::proved(cert = \"blake3:abcd\")]\nfn f(p: *const u32) -> u32 { unsafe { *p } }",
                "#[blaze::proved(cert = \"blake3:abcd\")]\nunsafe fn f(p: *const u32) -> u32 { unsafe { *p } }",
                "#[blaze::proved(cert = \"blake3:abcd\")]\nunsafe impl Send for Handle {}",
                "fn f(p: *const u32) -> u32 { unsafe { #![blaze::proved(cert = \"blake3:abcd\")] *p } }",
                "unsafe fn f(p: *const u32) -> u32 { #![blaze::proved(cert = \"blake3:abcd\")] *p }",
                // `#[blaze::trusted_axiom(...)]` on block, enclosing fn, unsafe impl, inner attr.
                "fn f() { #[blaze::trusted_axiom(reason = \"raw Win32/Linux syscall\")] unsafe { raw_syscall(); } }",
                "#[blaze::trusted_axiom(reason = \"raw Win32/Linux syscall\")]\nfn f() { unsafe { raw_syscall(); } }",
                "#[blaze::trusted_axiom(reason = \"OS handle is thread-safe\")]\nunsafe impl Send for OsHandle {}",
                "unsafe impl Sync for OsHandle { #![blaze::trusted_axiom(reason = \"immutable fd\")] }",
                "#![blaze::trusted_axiom(reason = \"FFI syscall shim\")]\nfn f() { unsafe { raw_syscall(); } }",
                // `#[blaze::unsafe_proved(...)]`.
                "fn f(p: *const u32) -> u32 { #[blaze::unsafe_proved(cert = \"blake3:9999\")] unsafe { *p } }",
                "#[blaze::unsafe_proved(cert = \"blake3:9999\")]\nunsafe fn f(p: *const u32) -> u32 { *p }",
                // Standard `#[allow(blaze::unproven_unsafe)]` / `#[expect(..)]` / `#![allow(..)]` / group allow.
                "fn f(p: *const u32) -> u32 { #[allow(blaze::unproven_unsafe)] unsafe { *p } }",
                "#[allow(blaze::unproven_unsafe)]\nfn f(p: *const u32) -> u32 { unsafe { *p } }",
                "#[expect(blaze::unproven_unsafe, reason = \"pending proof\")]\nunsafe fn f(p: *const u32) -> u32 { *p }",
                "fn f(p: *const u32) -> u32 { unsafe { #![allow(blaze::unproven_unsafe)] *p } }",
                "#![allow(blaze::unproven_unsafe)]\nfn f(p: *const u32) -> u32 { unsafe { *p } }",
                "#[allow(blaze::general)]\nfn f(p: *const u32) -> u32 { unsafe { *p } }",
            ],
        );

        // Block-scoped proof/allow suppresses only the annotated `unsafe`, never a sibling `unsafe`.
        let partial = "fn f(p: *const u32, q: *const u32) -> u32 {\n\
            let a = #[blaze::proved(cert = \"blake3:abcd\")] unsafe { *p };\n\
            let b = unsafe { *q };\n\
            a + b\n\
        }";
        assert!(found(R, partial, FILE) == [("unproven-unsafe", "unsafe")]);

        let partial_allow = "fn f(p: *const u32, q: *const u32) -> u32 {\n\
            #[allow(blaze::unproven_unsafe)]\n\
            let a = unsafe { *p };\n\
            let b = unsafe { *q };\n\
            a + b\n\
        }";
        assert!(found(R, partial_allow, FILE) == [("unproven-unsafe", "unsafe")]);
    }
}
