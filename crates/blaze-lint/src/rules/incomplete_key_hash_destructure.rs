//! Rule 21. A rest pattern lets a new input bypass the review of which fields feed a key.
//! The digest can be created *after* the pattern. Resolve it once per candidate function,
//! including its parameters and excluding nested items, from the existing token view.

use super::raw_key_bytes::{CONTENT_ID, HASHER};
use super::scope_track::{path_start, piped_path};
use super::{Kind, Module, Sink, View, find_fn_parts, nested_item_end};
use crate::engine::K;
use crate::loop_tokens::terminal_target;
use crate::sequences::word;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::IncompleteKeyHashDestructure,
    template: Template::IncompleteKeyHashDestructure,
    name: "incomplete-key-hash-destructure",
    lint: "incomplete_key_hash_destructure",
    version: 3,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "rest",
        message: "a rest pattern can silently omit new cache key inputs. Name every field and decide how it contributes to the digest",
    }],
};

const SOURCE: u16 = word("Source");

pub(crate) fn check_fn(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    if v.tok(i).is_some_and(|t| t.in_attr() || t.after_dot() || t.after_colons()) {
        return;
    }
    let Some((params, params_end, body, end)) = find_fn_parts(v, i) else { return };
    let mut at = params + 1;
    let words = core::iter::from_fn(move || {
        // Bounded: every step advances at least one token toward the body's closing brace.
        while at < end {
            let here = at;
            at += 1;
            let tok = v.tok(here)?;
            // The enclosing type's name was already visited. Do not mistake fields inside
            // parameter patterns (or names in function pointer types) for parameters.
            if here < params_end {
                if let Some(close) = v.closing(here) {
                    at = close + 1;
                    continue;
                }
            }
            if !matches!(tok.k, K::Ident | K::Raw) || tok.in_attr() {
                continue;
            }
            // An unexpanded local macro is a definition, not part of this function's work.
            if here > body {
                if v.is_ident(here, "macro_rules") && v.punct(here + 1, b'!') {
                    if let Some(last) = v.closing(here + 3) {
                        at = last + 1;
                        continue;
                    }
                }
                if let Some(last) = nested_item_end(v, here) {
                    at = last + 1;
                    continue;
                }
            }
            return Some(here);
        }
        None
    });
    let mut rests = words.clone().filter_map(|at| rest(v, at)).peekable();
    if rests.peek().is_some() && hashes(v, words, params, params_end, body, end) {
        for dot in rests {
            sink.report(v.span(dot, dot + 1), 0);
        }
    }
}

/// Work back from the *matching* brace. A nested field, a slice or an update expression
/// necessarily has another token between its dots and this brace (apart from a final comma).
fn rest(v: &View<'_, '_>, at: usize) -> Option<usize> {
    if !v.punct(at + 1, b'{') {
        return None;
    }
    let name = v.path_ident(at)?;
    if !(name.ends_with("Inputs") || name.ends_with("Key") || name.ends_with("Source")) {
        return None;
    }
    if at >= 3 && v.colons(at - 2)
        && (v.punct(at - 3, b'>')
            || v.path_ident(at - 3).is_some_and(|s| s.as_bytes().first().is_some_and(u8::is_ascii_uppercase)))
    {
        return None;
    }
    let close = v.closing(at + 1)?;
    // Let/if-let, match arm (possibly guarded), or parameter pattern.
    if !v.punct(close + 1, b'=') && !v.punct(close + 1, b':') && !v.is_ident(close + 1, "if") {
        return None;
    }
    let tail = if v.punct(close - 1, b',') { close - 1 } else { close };
    let dot = tail.checked_sub(2)?;
    (dot > at + 1 && (dot == at + 2 || v.punct(dot - 1, b',')) && v.pair(dot, b'.', b'.')).then_some(dot)
}

/// Unlike raw-key-bytes, a ContentId merely read as data is insufficient. For Source, also
/// recognize a supplied builder by its type and a call to a unit-graph hashing method on it.
fn hashes(
    v: &View<'_, '_>, words: impl Iterator<Item = usize>, params: usize, params_end: usize, body: usize, end: usize,
) -> bool {
    let mut saw_source = false;
    // Only the heuristic receiver lookup needs backward walks. Share the
    // budget across unrelated `other.finish()` calls in this function.
    let mut remaining = end.saturating_sub(params).saturating_mul(32);
    for at in words {
        let Some(tok) = v.tok(at) else { continue };
        // Receiver spelling can itself be a known type word.
        if saw_source && at > body && !tok.after_dot() && !tok.after_colons()
            && ((v.punct(at + 1, b'.') && source_method(v, at + 2) && v.punct(at + 3, b'('))
                || (v.pair(at + 1, b'|', b'>') && source_method(v, at + 3)
                    && terminal_target(v, at + 3) && v.direct_pipe_input(at)))
            && source_receiver(v, at, params, params_end, body, &mut remaining)
        {
            return true;
        }
        // A piped path can also name a module prefix or invoke a macro.
        let associated_call = || v.colons(at + 1) && v.path_ident(at + 3).is_some()
            && (v.punct(at + 4, b'(') || (terminal_target(v, at + 3) && piped_path(v, at)));
        match tok.word() {
            HASHER => {
                if associated_call() || typed_binding(v, at, params_end).is_some() {
                    return true;
                }
            }
            CONTENT_ID => {
                let start = path_start(v, at);
                if (at > params_end && at < body && start == params_end + 3 && v.pair(params_end + 1, b'-', b'>'))
                    || (v.is_ident(at + 3, "of") && associated_call())
                {
                    return true;
                }
            }
            SOURCE => {
                if (v.is_ident(at + 3, "new") || source_method(v, at + 3)) && associated_call() {
                    return true;
                }
                saw_source |= typed_binding(v, at, params_end).is_some();
            }
            _ => {}
        }
    }
    false
}

/// Resolve only actual method receivers. A later parameter cannot displace an earlier one,
/// and a completed inner block cannot supply a binding to the enclosing scope.
fn source_receiver(
    v: &View<'_, '_>, at: usize, params: usize, params_end: usize, body: usize, remaining: &mut usize,
) -> bool {
    let Some(name) = v.path_ident(at) else { return false };
    let mut cur = at;
    let mut before_statement = false;
    // Bounded: each step consumes a token or skips a complete delimiter group.
    while cur > params + 1 && *remaining > 0 {
        *remaining -= 1;
        cur -= 1;
        if let Some(open) = v.opening(cur) {
            if cur == params_end {
                continue;
            }
            cur = open;
        } else if v.punct(cur, b';') {
            before_statement = true;
        } else if cur < body || before_statement {
            if v.is_ident(cur, "Source") && typed_binding(v, cur, params_end) == Some(name) {
                return true;
            }
            if v.is_ident(cur, "let") && super::func_scan::parse_let_binding_name(v, cur) == Some(name) {
                return false;
            }
        }
    }
    false
}

/// `name: [&['a] [mut]] [module::]Type` in a parameter or a local binding.
/// A field declaration, literal or pattern can have exactly the same colon and type name.
fn typed_binding<'u>(v: &View<'u, '_>, at: usize, params_end: usize) -> Option<&'u str> {
    let mut start = path_start(v, at);
    // Bounded: each reference qualifier consumes one preceding token.
    while start > 0 && (v.punct(start - 1, b'&') || v.kind(start - 1) == Some(K::Life) || v.is_ident(start - 1, "mut")) {
        start -= 1;
    }
    let name = start.checked_sub(2)?;
    if !v.punct(name + 1, b':') {
        return None;
    }
    if at > params_end {
        let mut before = name.checked_sub(1)?;
        if v.is_ident(before, "mut") {
            before = before.checked_sub(1)?;
        }
        if !matches!(v.ident(before), Some("let" | "using")) {
            return None;
        }
    }
    v.path_ident(name)
}

fn source_method(v: &View<'_, '_>, at: usize) -> bool {
    matches!(v.ident(at), Some("lock" | "workspace" | "manifest" | "listing" | "platform" | "ask" | "toolchain" | "resolution" | "finish"))
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILE, found, kinds, none};
    use crate::{Rule, Scope, Template, TestBits};

    const R: Rule = Rule::IncompleteKeyHashDestructure;

    #[test]
    fn reports_only_the_rest_in_hashing_functions() {
        assert_eq!(Rule::from_lint("incomplete_key_hash_destructure"), Some(R));
        assert_eq!(Template::IncompleteKeyHashDestructure.rule(), R);
        for text in [
            "fn f() { x.match { BuildKey { a, .. } => a |> ContentId::of } }",
            "fn f() using s: &Source { let Key { .. } = x; s |> finish; }",
            "fn f() using h: &mut Hasher { let Key { .. } = x; }",
            "fn f() { let UnitGraphInputs { a, .. } = inputs; let s = Source::new(); }",
            "fn f() { let crate::foo::BuildInputs { a, .. } = inputs; let mut s = Source::new(); }",
            "fn f() { let r#BuildKey { .. } = inputs; let mut h: &mut ids::Hasher = h; }",
            "fn f() { Hasher::new(); match x { BuildKey { a, .. } if ok => a, _ => b } }",
            "fn f() { let crate::keys::NativeUnitKeyInputs { a, .. } = *x; blaze_ids::Hasher::new(); }",
            "fn f(h: &mut blaze_blake3::Hasher) { let Key { a, b: x, .., } = &inputs; }",
            "fn f() { if let foo::BuildKey { a, .. } = x { ContentId::of(a); } }",
            "fn f() -> ids::ContentId { match x { CacheSource { a, .. } => a, _ => b } }",
            "fn key(Inputs { a, .. }: &Inputs) -> ContentId { a }",
            "fn f(s: &mut record::Source) { let Inputs { .. } = i; s.workspace(digest); }",
            "fn f(s: &Source, t: &Source) { let Inputs { .. } = i; s.finish(); }",
            "fn f() { let Inputs { .. } = i; let s: &Source = src; s.finish(); }",
            "fn r#type(Hasher: &mut record::Source) { let Inputs { .. } = i; Hasher.workspace(digest); }",
            "fn f(Source: &mut record::Source) { let Inputs { .. } = i; Source.finish(); }",
            "fn f() { let Source { a, .. } = x; let h = Hasher::new(); }",
        ] {
            assert_eq!(found(R, text, FILE), [("rest", "..")], "{text}");
        }
        assert_eq!(kinds(R, "fn f() { let Key { .. } = x; let Inputs { .. } = y; Source::new(); }"), ["rest", "rest"]);
    }

    #[test]
    fn distinguishes_variants_updates_nested_patterns_and_ranges() {
        none(R, &[
            "fn f() -> ContentId { match x { NodeKind::Source { .. } => a, PackOrigin::Source { .. } => b, TypeSynthesisError::MissingKey { .. } => c } }",
            "fn f() -> ContentId { match x { NodeKind::<T>::Source { .. } => a, _ => b } }",
            "fn f() -> ContentId { let x = BuildKey { a, ..base }; x }",
            "fn f() -> ContentId { let BuildInputs { inner: Inner { x, .. }, other } = x; other }",
            "fn f() -> ContentId { let BuildInputs { inner: [a, ..], n: 3.. } = x; a }",
            "fn f() -> ContentId { let Inputs { a, b: c } = x; let Other { .. } = y; a }",
            "fn f() -> ContentId { let s = \"let Key { .. } = x;\"; /* Inputs { .. } */ a }",
        ]);
    }

    #[test]
    fn digest_is_local_and_test_code_is_exempt() {
        none(R, &[
            "fn f(k: ContentId) { let Key { .. } = x; }",
            "fn f() { use blaze_ids::Hasher; let Key { .. } = x; }",
            "fn f(s: &Source) { let Key { .. } = x; other.finish(); }",
            "fn f() using s: &Source { let Key { .. } = x; other |> finish; }",
            "fn f(s: &Source) { let Key { .. } = x; other == s |> finish; }",
            "fn f(s: &Source) { let Key { .. } = x; s |> finish::other; }",
            "fn f() { let Key { .. } = x; x |> ContentId::of!(arg); }",
            "fn f() { let Key { .. } = x; x |> Hasher::helpers::other; }",
            "fn f() { let Key { .. } = x; let f = ContentId::of; }",
            "fn f(s: &Source) { let Key { .. } = x; other.s.finish(); }",
            "fn f(s: &Source) { let Key { .. } = x; let s = other; s.finish(); }",
            "fn f() { let Key { .. } = x; { let s: &Source = src; } s.finish(); }",
            "fn f() { struct State { h: Hasher } let Key { .. } = x; }",
            "fn f() { let Key { kind: Hasher, .. } = x; }",
            "fn f(Key { kind: Hasher, .. }: Key) {}",
            "fn f() { let Key { .. } = x; macro_rules! make { () => { Hasher::new() } } }",
            "fn f() { let Key { .. } = x; fn inner() { Hasher::new(); } }",
            "fn f() { let Key { .. } = x; fn r#type() { Hasher::new(); } }",
            "fn f() -> ContentId { fn inner() { let Key { .. } = x; } a }",
            "fn f() { let Key { .. } = x; } fn g() { Source::new(); }",
            "fn f() { Hasher::new(); } fn g() { let Key { .. } = x; }",
            "#[cfg(test)] mod tests { fn f() -> ContentId { let Key { .. } = x; a } }",
            "#[test] fn t() { let Inputs { .. } = x; Source::new(); }",
        ]);
        assert!(found(R, "fn f() -> ContentId { let Key { .. } = x; a }", Scope::file(TestBits::ANY, false, false)).is_empty());
    }
}
