//! `blaze::host_target_fact` (docs/plan/design/identity-not-spelling.md, "Host facts"): a
//! fact of the PROGRAM decided by the machine blaze was built for. `cfg!(target_os = "macos")`
//! in a code generator picks the tail-call rule of the host, not of the target being built;
//! `#[cfg(target_pointer_width = "64")] const PTR_BYTES: u64 = 8` gives every program the
//! host's pointer size. What the program is built for is a `Machine` (blaze-tier `regs.rs`:
//! arch, os, features) the builder is handed and every key holds; the host's own `cfg` is right
//! only where blaze talks to its own system (blaze-sys, a driver's kqueue), and such a file is
//! marked `#![blaze::host_glue]`, one counted mark a file, which this rule does not read.
//!
//! The shapes, read from tokens:
//!
//! - `cfg-macro`: `cfg!(<predicate>)`.
//! - `cfg-attr`: `#[cfg(<predicate>)]`, `#![cfg(..)]`, `#[cfg_attr(<predicate>, ..)]`.
//!
//! where the predicate names a target key: an identifier that starts `target_` (`target_arch`,
//! `target_os`, `target_pointer_width`, `target_endian`, `target_env`, `target_vendor`,
//! `target_family`, `target_feature`, `target_has_atomic`), or the bare `unix` / `windows`.
//!
//! A `cfg` that names only features, `test`, `debug_assertions` or `miri` is not reported (they
//! are facts of the build, which the key holds). Test code is not read.

use crate::rules::{HOST_GLUE, Kind, Module, Sink, View};
use crate::sequences::{W_CFG, W_CFG_ATTR};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::HostTargetFact,
    template: Template::HostTargetFact,
    name: "host-target-fact",
    lint: "host_target_fact",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[
        Kind { name: "cfg-macro", message: "the host's target decides a fact of the program: read it from the `Machine` the build is for, or mark a file that selects blaze's own host system calls `#![blaze::host_glue]`" },
        Kind { name: "cfg-attr", message: "the host's target decides which item the program gets: read it from the `Machine` the build is for, or mark a file that selects blaze's own host system calls `#![blaze::host_glue]`" },
    ],
    check,
};

const MACRO: u8 = 0;
const ATTR: u8 = 1;

/// Fused single-pass entry point called from `Pass::on_word` for `cfg` / `cfg_attr`.
#[inline]
pub(crate) fn check_word(view: &View<'_>, sink: &mut Sink<'_, '_>, i: usize, word_id: u16) {
    if word_id == W_CFG && view.punct(i + 1, b'!') && view.punct(i + 2, b'(') {
        if let Some(close) = view.closing(i + 2)
            && names_target(view, i + 3, close)
        {
            sink.report(view.span(i, close), MACRO);
        }
    } else if (word_id == W_CFG || word_id == W_CFG_ATTR) && view.punct(i + 1, b'(') {
        if let Some(open) = attribute_start(view, i)
            && let Some(close) = view.closing(i + 1)
        {
            let end = if word_id == W_CFG_ATTR {
                first_comma(view, i + 2, close).unwrap_or(close)
            } else {
                close
            };
            if names_target(view, i + 2, end) {
                let last = if view.punct(close + 1, b']') { close + 1 } else { close };
                sink.report(view.span(open, last), ATTR);
            }
        }
    }
}

fn check(view: &View<'_>, sink: &mut Sink<'_, '_>) {
    if view.marked(HOST_GLUE) {
        return;
    }
    let n = view.len();
    let mut i = 0;
    // Bounded: one turn per token.
    while i < n {
        if let Some(tok) = view.tok(i)
            && tok.k == crate::engine::K::Ident
            && (tok.word() == W_CFG || tok.word() == W_CFG_ATTR)
        {
            check_word(view, sink, i, tok.word());
        }
        i += 1;
    }
}

/// The `#` that starts the attribute whose name is at `name`: `#[name` or `#![name`.
fn attribute_start(view: &View<'_>, name: usize) -> Option<usize> {
    if name < 2 || !view.punct(name - 1, b'[') {
        return None;
    }
    if view.punct(name - 2, b'#') {
        return Some(name - 2);
    }
    if name >= 3 && view.punct(name - 2, b'!') && view.punct(name - 3, b'#') {
        return Some(name - 3);
    }
    None
}

/// The first `,` in `from..to` outside brackets.
fn first_comma(view: &View<'_>, from: usize, to: usize) -> Option<usize> {
    let mut k = from;
    // Bounded: each turn moves `k` forward; a bracket jumps to its close.
    while k < to {
        if view.punct(k, b',') {
            return Some(k);
        }
        if view.punct(k, b'(') {
            k = view.closing(k)?;
        }
        k += 1;
    }
    None
}

/// The predicate among `from..to` names a target key.
fn names_target(view: &View<'_>, from: usize, to: usize) -> bool {
    (from..to).any(|k| match view.ident(k) {
        Some(word) => target_key(word),
        None => false,
    })
}

pub(crate) fn target_key(word: &str) -> bool {
    word.starts_with("target_") || word == "unix" || word == "windows"
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, kinds, none};
    use crate::{Rule, RootMarks, Scope, TestBits};

    const R: Rule = Rule::HostTargetFact;

    #[test]
    fn host_cfg_is_reported() {
        assert_eq!(
            found(R, "fn f() -> bool { cfg!(target_os = \"macos\") }", FILE),
            [("cfg-macro", "cfg!(target_os = \"macos\")")]
        );
        assert_eq!(kinds(R, "fn f() { if cfg!(all(unix, not(target_endian = \"big\"))) {} }"), ["cfg-macro"]);
        assert_eq!(
            found(R, "#[cfg(target_pointer_width = \"64\")]\nconst PTR_BYTES: u64 = 8;", FILE),
            [("cfg-attr", "#[cfg(target_pointer_width = \"64\")]")]
        );
        assert_eq!(kinds(R, "#![cfg(windows)]\nfn f() {}"), ["cfg-attr"]);
        assert_eq!(kinds(R, "#[cfg_attr(target_arch = \"x86_64\", inline)]\nfn f() {}"), ["cfg-attr"]);
    }

    #[test]
    fn build_facts_and_host_glue_are_not() {
        none(R, &[
            "fn f() -> bool { cfg!(feature = \"x\") }",
            "#[cfg(test)]\nmod t {}",
            "#[cfg(debug_assertions)]\nfn f() {}",
            // `cfg_attr`'s attributes after the predicate are not its predicate.
            "#[cfg_attr(feature = \"x\", doc = \"target_os\")]\nfn f() {}",
            // A function named like a key, not in a cfg.
            "fn f() { target_os(); }",
        ]);
        // The named escape: removing the `HOST_GLUE` check in `check` flips the first.
        let text = "fn f() -> bool { cfg!(target_os = \"macos\") }";
        let glue = RootMarks::read("#![blaze::host_glue]\n");
        assert!(found(R, text, glue.scope(FILE)).is_empty());
        let wrong = RootMarks::read("#![blaze::host_glue = \"x\"]\n");
        assert_eq!(found(R, text, wrong.scope(FILE)).len(), 1);
        // Test code: `exempt: TestBits::ANY` (set NONE and this flips).
        assert!(found(R, text, Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
