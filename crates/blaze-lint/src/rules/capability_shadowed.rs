//! `blaze::capability_shadowed` (docs/plan/design/identity-not-spelling.md, "Hidden
//! capabilities"): a binding in a function's body that takes the name of one of the function's
//! capabilities (an allocator, the context, a heap or frame, a file system or directory, a
//! clock, the environment, the network, randomness, the output). After it the name means the
//! new value, and a later use that meant the capability takes whatever the binding holds:
//! cf139f903d's `fn feed(.., a: Alloc<'_>)` with `for &(kind, a, b) in ops { .. a .. }`, where
//! `a` became a `u8` and the allocator was no longer reachable by its name (the use that meant
//! it compiled because both were in scope under one name somewhere else).
//!
//! Capabilities include bindings introduced by `using alloc: Alloc<'_>` or a grouped
//! `using { alloc: Alloc<'_>, clock: Clock }` (also parenthesized), and parameters whose types name one of
//! [`CAPABILITY_TYPES`] (`a: Alloc<'_>`, `cx: &Cx`, `out: &mut Out`, `fs: &dyn Fs`), or a
//! generic bounded by `Allocator` (`<A: Allocator>`, `where A: Allocator`); and in the body a
//! `let` typed so (`let frame: Alloc<'_> = ..`) or set by `.alloc()` / `.frame()`.
//!
//! The bindings checked: `let` (and `if let`, `while let`), `for <pattern> in`, a closure's
//! parameters, a `match` arm's pattern. Not reported: `let x = x..` (a binding made from the
//! capability itself: a narrowed or reborrowed one, `let alloc = &*alloc;`, keeps meaning it).
//!
//! A token rule cannot see that a binding is in a block the capability's use is not, so it
//! reports every rebinding in the body: the name is the hazard, whatever the scope. It does not
//! see a capability reached through `self`, nor a type alias of one. `Env`, `Dir` and `Out`
//! are also the names of a type environment, a direction and an output buffer in some crates;
//! such a parameter is treated as a capability all the same (rename the binding).
//!
//! Test code IS read (`exempt: TestBits::NONE`): the bug it was made from was in a test.

use crate::engine::K;
use crate::rules::func_scan::{closure_close, find_stmt_semi};
use crate::rules::{Kind, Module, Sink, View, find_fn_parts, find_loop_body_open};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::CapabilityShadowed,
    template: Template::CapabilityShadowed,
    name: "capability-shadowed",
    lint: "capability_shadowed",
    version: 15,
    exempt: TestBits::NONE,
    kinds: &[
        Kind { name: "let", message: "rebinds a capability of this function: after it the name means the new value, and a use that meant the capability takes it; name the binding apart" },
        Kind { name: "for", message: "a loop's pattern rebinds a capability of this function: inside the loop the name means the item; name the binding apart" },
        Kind { name: "closure", message: "a closure's parameter rebinds a capability of this function: inside the closure the name means the argument; name the parameter apart" },
        Kind { name: "arm", message: "a match arm's pattern rebinds a capability of this function: inside the arm the name means the matched value; name the binding apart" },
    ],
};

const LET: u8 = 0;
const FOR: u8 = 1;
const CLOSURE: u8 = 2;
const ARM: u8 = 3;

/// The type names that make a parameter a capability.
const CAPABILITY_TYPES: [&str; 11] = ["Alloc", "Cx", "Heap", "Frame", "Fs", "Dir", "Clock", "Env", "Net", "Rng", "Out"];

/// The most capabilities one function's names are kept for (parameters, generics bounded by
/// `Allocator`, capability `let`s). A function with more is reported on the first ones only.
const MAX: usize = 32;

/// A function's capability names (and its allocator generics, kept apart).
struct Names<'u> {
    names: [&'u str; MAX],
    len: usize,
}

impl<'u> Names<'u> {
    const fn new() -> Self {
        Names { names: [""; MAX], len: 0 }
    }

    fn push(&mut self, name: &'u str) {
        if self.len < MAX && !self.has(name) {
            self.names[self.len] = name;
            self.len += 1;
        }
    }

    fn has(&self, name: &str) -> bool {
        self.names[..self.len].contains(&name)
    }
}

/// Fused single-pass entry point called from `Pass::on_word` on `fn`.
/// Returns `Some(body_close + 1)` to skip nested functions inside the checked body.
#[inline]
pub(crate) fn check_fn_at(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) -> Option<usize> {
    let (params_open, params_close, body_open, body_close) = find_fn_parts(view, i)?;
    let mut generics = Names::new();
    if view.punct(i + 2, b'<') {
        allocator_bounds(view, i + 3, params_open - 1, &mut generics);
    }
    let mut caps = Names::new();
    let mut at = params_close + 1;
    let mut where_at = None;
    // Bounded: scan only the signature, jumping over grouped predicates and capabilities.
    while at < body_open {
        if view.is_ident(at, "where") {
            where_at = Some(at);
        }
        if view.is_ident(at, "using") && !view.colons(at - 2) && !view.pair(at - 2, b'-', b'>') {
            let start = at + 1;
            if view.punct(start, b'(') || view.punct(start, b'{') {
                let end = view.closing(start)?;
                each_part(view, start + 1, end, |from, to| {
                    if to == from + 1 {
                        if let Some(name) = view.path_ident(from) {
                            caps.push(name);
                        }
                    } else if let Some(colon) = top_colon(view, from, to) {
                        each_binding(view, from, colon, |_, name| caps.push(name));
                    }
                });
                at = end;
            } else if !view.colons(start + 1) {
                if let Some(name) = view.path_ident(start) {
                    caps.push(name);
                }
            }
        }
        if view.punct(at, b'(') || view.punct(at, b'[') || view.punct(at, b'{') {
            at = view.closing(at)?;
        }
        at += 1;
    }
    if let Some(start) = where_at {
        allocator_bounds(view, start + 1, body_open, &mut generics);
    }
    each_part(view, params_open + 1, params_close, |from, to| {
        let Some(colon) = top_colon(view, from, to) else { return };
        if capability_type(view, colon + 1, to, &generics) {
            each_binding(view, from, colon, |_, name| caps.push(name));
        }
    });
    // The first capability can also be declared locally.
    body(view, sink, body_open + 1, body_close, &mut caps, &generics);
    Some(body_close + 1)
}

/// The bindings of the body `from..to`, each checked against `caps`.
fn body<'u>(view: &View<'u, '_>, sink: &mut Sink<'_, '_>, from: usize, to: usize, caps: &mut Names<'u>, generics: &Names<'u>) {
    let mut j = from;
    // Signature capabilities live at depth zero. Local names are appended
    // in lexical order and expire when their enclosing block closes.
    let mut depth = 0usize;
    let mut depths = [0usize; MAX];
    // Bounded: one turn per token of the body.
    while j < to {
        if view.tok(j).is_some_and(|tok| tok.in_attr()) {
            j += 1;
            continue;
        }
        match view.ident(j) {
            Some("let") => {
                let before = caps.len;
                let_binding(view, sink, j, to, caps, generics);
                if let Some(added) = depths.get_mut(before..caps.len) {
                    for slot in added {
                        *slot = depth;
                    }
                }
            }
            None if view.punct(j, b'{') => depth += 1,
            None if view.punct(j, b'}') => {
                depth = depth.saturating_sub(1);
                while let Some(last) = caps.len.checked_sub(1) {
                    if !depths.get(last).is_some_and(|&d| d > depth) {
                        break;
                    }
                    caps.len = last;
                }
            }
            Some("for") if !view.punct(j + 1, b'<') => {
                // Malformed repeated headers must not rescan the entire remaining body.
                let limit = to.min(j.saturating_add(super::MAX_HEADER_STEPS));
                if let Some(end) = find_word(view, j + 1, limit, "in") {
                    each_binding(view, j + 1, end, |k, _| report_if(view, sink, caps, k, FOR));
                }
            }
            Some("match") => arms(view, sink, j, to, caps),
            Some(_) | None if closure_opens(view, j) => {
                if let Some(end) = closure_close(view, j, to) {
                    each_part(view, j + 1, end, |from, to| {
                        let to = top_colon(view, from, to).unwrap_or(to);
                        each_binding(view, from, to, |k, _| report_if(view, sink, caps, k, CLOSURE));
                    });
                }
            }
            Some(_) | None => {}
        }
        j += 1;
    }
}

/// `let <pattern> [: T] [= init] ..`, `at` the `let`.
fn let_binding<'u>(view: &View<'u, '_>, sink: &mut Sink<'_, '_>, at: usize, to: usize, caps: &mut Names<'u>, generics: &Names<'u>) {
    let to = to.min(at.saturating_add(super::MAX_HEADER_STEPS));
    // The pattern ends at the first top-level `:` (not `::`), `=` (not `==`/`=>`), `;` or `else`.
    let mut k = at + 1;
    // Bounded: each turn moves `k` forward; a bracket jumps to its close.
    while k < to {
        if view.is_ident(k, "let") {
            return;
        }
        if (view.punct(k, b':') && !view.colons(k) && !view.colons(k.wrapping_sub(1)))
            || (view.punct(k, b'=') && !view.pair(k, b'=', b'=') && !view.pair(k, b'=', b'>'))
            || view.punct(k, b';')
            || view.is_ident(k, "else")
        {
            break;
        }
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            match view.closing(k) {
                Some(close) => k = close,
                None => return,
            }
        }
        k += 1;
    }
    if k >= to {
        return;
    }
    let pattern_end = k;
    // Jump over nested initializers instead of rescanning each descendant's text.
    let semi = find_stmt_semi(view, pattern_end, to);
    let end = semi.unwrap_or(to);
    let typed = view.punct(pattern_end, b':') && {
        let ty_end = (pattern_end + 1..end).find(|&e| view.punct(e, b'=')).unwrap_or(end);
        capability_type(view, pattern_end + 1, ty_end, generics)
    };
    let init = (pattern_end..end).find(|&e| {
        view.punct(e, b'=') && !view.pair(e, b'=', b'=') && !view.pair(e, b'=', b'>') && !view.punct(e.wrapping_sub(1), b'=')
    });
    let init_head = init.and_then(|e| first_name(view, e + 1, to));
    let made_by_frame = init.is_some() && semi.is_some_and(|at| ends_in_frame(view, at));
    each_binding(view, at + 1, pattern_end, |b, name| {
        // `let x = x..`: made from the capability itself.
        if init_head != Some(name) {
            report_if(view, sink, caps, b, LET);
        }
    });
    if typed || made_by_frame {
        each_binding(view, at + 1, pattern_end, |_, name| caps.push(name));
    }
}

/// `match <scrutinee> { <pattern> [if ..] => <body>, .. }`, `at` the `match`.
fn arms(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, at: usize, to: usize, caps: &Names<'_>) {
    each_arm(view, at, to, |start, end, _body_end| {
        each_binding(view, start, end, |b, _| report_if(view, sink, caps, b, ARM));
    });
}

/// Only consume modifiers when they lead to a block. An async closure is an expression.
pub(super) fn prefixed_block_open(view: &View<'_, '_>, at: usize) -> Option<usize> {
    let mut open = at + 1;
    match view.ident(at) {
        Some("async" | "gen") => {
            if view.is_ident(at, "async") && view.is_ident(open, "gen") {
                open += 1;
            }
            if view.is_ident(open, "move") {
                open += 1;
            }
        }
        Some("unsafe" | "const" | "try") => {}
        Some(_) | None => return None,
    }
    view.punct(open, b'{').then_some(open)
}

/// Visit each pattern and its exclusive arm end, including any guard in the scope.
pub(super) fn each_arm(view: &View<'_, '_>, at: usize, to: usize, visit: impl FnMut(usize, usize, usize)) {
    let open = if view.match_receiver_end(at).is_some() {
        at + 1
    } else {
        // In `match x.match { ... } { ... }` only the second group belongs to us.
        let Some(body) = find_loop_body_open(view, at + 1).filter(|&body| body < to) else { return };
        body
    };
    each_arm_at_open(view, open, visit);
}

/// Visit arms from the opening brace, excluding guards from each pattern.
pub(crate) fn each_arm_at_open(view: &View<'_, '_>, open: usize, mut visit: impl FnMut(usize, usize, usize)) {
    let Some(close) = view.closing(open) else { return };
    let mut k = open + 1;
    // Bounded: each turn passes one arm (its pattern, then its body).
    while k < close {
        // The pattern: to the top-level `=>`, cut at a guard's `if`.
        let mut arrow = k;
        // Bounded: each turn moves `arrow` forward; a bracket jumps to its close.
        while arrow < close && !view.pair(arrow, b'=', b'>') {
            if view.punct(arrow, b'(') || view.punct(arrow, b'[') || view.punct(arrow, b'{') {
                let Some(inner) = view.closing(arrow) else { return };
                arrow = inner;
            }
            arrow += 1;
        }
        if arrow >= close {
            return;
        }
        let pattern_end = find_word(view, k, arrow, "if").unwrap_or(arrow);
        // The body: a block (then an optional `,`) or an expression to the top-level `,`.
        let mut body = arrow + 2;
        if view.kind(body) == Some(K::Life) && view.punct(body + 1, b':') && !view.colons(body + 1) {
            body += 2;
        }
        let mut b = prefixed_block_open(view, body).unwrap_or(body);
        if view.punct(b, b'{') || matches!(view.ident(b), Some("if" | "match" | "loop" | "while" | "for")) {
            // Each `else if` continues the same arm. Jump over its entire header and block.
            while b < close {
                let open = if view.punct(b, b'{') {
                    b
                } else {
                    let Some(open) = find_loop_body_open(view, b + 1) else { return };
                    open
                };
                let Some(inner) = view.closing(open).filter(|&end| end < close) else { return };
                b = inner + 1;
                if !view.is_ident(b, "else") {
                    break;
                }
                b += 1;
            }
        }
        // A postfix method or try operator makes this an expression arm again.
        if b == body || view.punct(b, b'?') || (view.punct(b, b'.') && !view.pair(b, b'.', b'.')) {
            // Bounded: each turn moves `b` forward; a bracket jumps to its close.
            while b < close && !view.punct(b, b',') {
                if view.punct(b, b'(') || view.punct(b, b'[') || view.punct(b, b'{') {
                    let Some(inner) = view.closing(b) else { return };
                    b = inner;
                } else if view.colons(b) && view.punct(b + 2, b'<') {
                    let Some(inner) = super::scope_track::matching_angle_close(view, b + 2) else { return };
                    b = inner;
                } else if let Some(body) = super::closure_expression_start(view, b, close) {
                    b = body - 1;
                }
                b += 1;
            }
        }
        if view.punct(b, b',') {
            b += 1;
        }
        visit(k, pattern_end, b.min(close));
        k = b;
    }
}

fn report_if(view: &View<'_, '_>, sink: &mut Sink<'_, '_>, caps: &Names<'_>, at: usize, kind: u8) {
    if view.path_ident(at).is_some_and(|name| caps.has(name)) {
        sink.report(view.span(at, at), kind);
    }
}

/// Each binding identifier of the pattern `from..to`: a lowercase identifier that is not a path
/// segment, a field's name, a call or struct's head, a macro, or `mut`/`ref`/`box`/`_`.
fn each_binding<'u>(view: &View<'u, '_>, from: usize, to: usize, mut found: impl FnMut(usize, &'u str)) {
    each_pattern_name(view, from, to, |k| {
        let Some(name) = view.path_ident(k) else { return };
        if name.bytes().next().is_some_and(|b| b.is_ascii_lowercase() || b == b'_') {
            found(k, name);
        }
    });
}

/// Include raw and uppercase names when an uncertain binding must withhold an edit.
pub(super) fn each_pattern_name(view: &View<'_, '_>, from: usize, to: usize, mut found: impl FnMut(usize)) {
    for k in from..to {
        if view.tok(k).is_some_and(|tok| tok.in_attr()) {
            continue;
        }
        let Some(word) = view.path_ident(k) else { continue };
        let keyword = !view.str_at(k).starts_with("r#")
            && matches!(word, "mut" | "ref" | "box" | "_" | "true" | "false" | "in" | "if" | "let" | "self" | "crate" | "super");
        let head = k + 1 < to
            && (view.punct(k + 1, b'(') || view.punct(k + 1, b'{') || view.punct(k + 1, b'!') || view.colons(k + 1));
        let segment = k > from && view.colons(k.wrapping_sub(2)) && view.touching(k - 1);
        let field = k + 1 < to && view.punct(k + 1, b':') && !view.colons(k + 1);
        if !keyword && !head && !segment && !field {
            found(k);
        }
    }
}

/// Each top-level comma-separated part of `from..to` (a parameter, a generic, a bound).
pub(super) fn each_part(view: &View<'_, '_>, from: usize, to: usize, mut part: impl FnMut(usize, usize)) {
    let mut start = from;
    let mut k = from;
    let mut angle = 0usize;
    // Bounded: each turn moves `k` forward; a bracket jumps to its close.
    while k < to {
        if view.punct(k, b'<') {
            angle += 1;
        } else if view.punct(k, b'>') && !view.after_pipe(k + 1) && !view.punct(k.wrapping_sub(1), b'-') {
            angle = angle.saturating_sub(1);
        } else if view.punct(k, b',') && angle == 0 {
            if start < k {
                part(start, k);
            }
            start = k + 1;
        } else if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            match view.closing(k) {
                Some(close) => k = close,
                None => return,
            }
        }
        k += 1;
    }
    if start < to {
        part(start, to);
    }
}

/// The first top-level single `:` of `from..to`.
pub(super) fn top_colon(view: &View<'_, '_>, from: usize, to: usize) -> Option<usize> {
    let mut k = from;
    // Bounded: each turn moves `k` forward; a bracket jumps to its close.
    while k < to {
        if view.colons(k) {
            k += 2;
            continue;
        }
        if view.punct(k, b':') {
            return Some(k);
        }
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            k = view.closing(k)?;
        }
        k += 1;
    }
    None
}

/// The type `from..to` names a capability type, or an allocator generic.
fn capability_type(view: &View<'_, '_>, from: usize, to: usize, generics: &Names<'_>) -> bool {
    (from..to).any(|k| match view.ident(k) {
        Some(word) => CAPABILITY_TYPES.contains(&word) || generics.has(word),
        None => false,
    })
}

/// The generics among `from..to` bounded by `Allocator` (`A: Allocator`, `A: Allocator + Copy`).
fn allocator_bounds<'u>(view: &View<'u, '_>, from: usize, to: usize, generics: &mut Names<'u>) {
    each_part(view, from, to, |from, to| {
        let Some(colon) = top_colon(view, from, to) else { return };
        if colon > from && (colon + 1..to).any(|k| view.is_ident(k, "Allocator")) {
            if let Some(name) = view.ident(colon - 1) {
                generics.push(name);
            }
        }
    });
}

/// The first `word` among `from..to` outside brackets.
fn find_word(view: &View<'_, '_>, from: usize, to: usize, word: &str) -> Option<usize> {
    let mut k = from;
    // Bounded: each turn moves `k` forward; a bracket jumps to its close.
    while k < to {
        if view.is_ident(k, word) {
            return Some(k);
        }
        if view.punct(k, b'(') || view.punct(k, b'[') || view.punct(k, b'{') {
            k = view.closing(k)?;
        }
        k += 1;
    }
    None
}

/// The identifier an expression at `from` starts with, past `&`, `*` and `mut`.
fn first_name<'u>(view: &View<'u, '_>, from: usize, to: usize) -> Option<&'u str> {
    let mut k = from;
    // Bounded: each turn moves `k` forward, past one prefix token.
    while k < to && (view.punct(k, b'&') || view.punct(k, b'*') || matches!(view.ident(k), Some("mut" | "uniq"))) {
        k += 1;
    }
    view.path_ident(k)
}

/// The initialiser ends at its statement's `;` in `.alloc()` or `.frame()`.
fn ends_in_frame(view: &View<'_, '_>, semi: usize) -> bool {
    semi >= 4
        && view.punct(semi - 1, b')')
        && view.punct(semi - 2, b'(')
        && (view.is_ident(semi - 3, "alloc") || view.is_ident(semi - 3, "frame"))
        && view.punct(semi - 4, b'.')
}

/// A closure's parameter list opens at `at`: a `|` (not `||`, not `|=`) where an expression
/// starts.
fn closure_opens(view: &View<'_, '_>, at: usize) -> bool {
    if !view.punct(at, b'|') || view.pair(at, b'|', b'|') || view.pair(at, b'|', b'=')
        || view.pair(at, b'|', b'>') || at == 0
    {
        return false;
    }
    let before = at - 1;
    view.punct(before, b'(')
        || view.punct(before, b',')
        || (view.punct(before, b'=') && !(before > 0 && view.touching(before - 1)
            && matches!(view.str_at(before - 1), "=" | "!" | "<" | ">")))
        || view.punct(before, b'{')
        || view.punct(before, b';')
        || view.pair(before.wrapping_sub(1), b'=', b'>')
        || view.is_ident(before, "move")
        || view.is_ident(before, "return")
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, kinds, none};
    use crate::{Rule, Scope, TestBits};

    const R: Rule = Rule::CapabilityShadowed;

    #[test]
    fn the_bug_it_was_made_from() {
        // cf139f903d: the allocator `a` hidden by a loop's `u8`.
        let text = "fn feed(ops: &[(u8, u8, u8)], a: Alloc<'_>) { for &(kind, a, b) in ops { push(a, kind, b); } }";
        assert_eq!(found(R, text, FILE), [("for", "a")]);
        // The rejected control: the loop names it `pick` (the fix), nothing is found.
        none(R, &["fn feed(ops: &[(u8, u8, u8)], a: Alloc<'_>) { for &(kind, pick, b) in ops { push(a, kind, pick, b); } }"]);
        // Test code is read: `exempt: TestBits::NONE` (set ANY and this flips).
        assert_eq!(found(R, text, Scope::file(TestBits::ATTR, false, false)).len(), 1);
    }

    #[test]
    fn each_binding_form() {
        assert_eq!(kinds(R, "fn f() using alloc: Alloc<'_> { let alloc = 3; }"), ["let"]);
        assert_eq!(kinds(R, "fn f() using alloc { let alloc = 3; }"), ["let"]);
        assert_eq!(kinds(R, "fn f() using (alloc, out) { let alloc = 3; let out = 4; }"), ["let", "let"]);
        assert_eq!(kinds(R, "fn f() using (alloc: Alloc<'_>, clock: Clock) { for clock in xs {} }"), ["for"]);
        assert_eq!(kinds(R, "fn f(cx: &Cx) { let cx = 3; }"), ["let"]);
        assert_eq!(kinds(R, "fn f(out: &mut Out) { if let Some(out) = next() {} }"), ["let"]);
        assert_eq!(kinds(R, "fn f(clock: &dyn Clock) { xs.iter().map(|clock| clock + 1); }"), ["closure"]);
        assert_eq!(kinds(R, "fn f(rng: Rng, x: E) { match x { E::A(rng) => {} _ => {} } }"), ["arm"]);
        assert_eq!(kinds(R, "fn f<A: Allocator>(alloc: A) { let (alloc, n) = pair(); }"), ["let"]);
        assert_eq!(kinds(R, "fn f<A>(alloc: A) where A: Allocator + Copy { for alloc in 0..3 {} }"), ["for"]);
        // A `let` made by `.frame()` is a capability for the rest of the body.
        assert_eq!(kinds(R, "fn f(heap: &Heap) { let scratch = heap.frame(); let scratch = 1; }"), ["let"]);
    }

    #[test]
    fn comma_free_blocks_and_raw_bindings() {
        let src = "fn f(a: Alloc<'_>) { match x {
            A => if ready {} else if busy {} else {}
            B(a) => match y { Yes => {} }
            C(a) => loop { break }
            D(a) => while ready {}
            E(a) => for item in xs {}
            F(a) => {}
            G(a) => done()
        } }";
        assert_eq!(found(R, src, FILE), [("arm", "a"); 6]);
        let raw = "fn f(r#if: Alloc<'_>, r#match: Clock) { let r#if = 0; let r#match = 1; }";
        assert_eq!(found(R, raw, FILE), [("let", "r#if"), ("let", "r#match")]);
    }

    #[test]
    fn labeled_blocks_leave_the_next_arm_visible() {
        let src = "fn g(f: Clock) { match x {
            A => 'a: {}
            B(f) => 'b: while ready {}
            C(f) => 'c: for item in xs {}
            D(f) => 'd: loop {}
            E(f) => f(1, 2)
        } }";
        assert_eq!(found(R, src, FILE), [("arm", "f"); 4]);
    }

    #[test]
    fn pipeline_operands_and_attributes_are_not_bindings() {
        for src in [
            "fn f() using alloc: Alloc<'_> { let g=|alloc| alloc |> f; }",
            "fn f() using alloc: Alloc<'_> { xs |> map(|alloc| alloc |> f); }",
        ] {
            assert_eq!(found(R, src, FILE), [("closure", "alloc")]);
        }
        assert_eq!(
            found(R, "fn f() { let a: Alloc<'_> = init(); x |> match { Some(a) => {} } }", FILE),
            [("arm", "a")]
        );
        assert_eq!(
            found(R, "fn f(a: Alloc<'_>) { match x.match { Some(a) => x } { Some(a) => {} } }", FILE),
            [("arm", "a"), ("arm", "a")]
        );
        none(R, &[
            "fn f(a: Alloc<'_>) { #[cfg_attr(test, custom(|a| a))] let y = x |> g(a); }",
            "fn f(a: Alloc<'_>) { x.match { Some(y) => y |> g(a) } }",
            "fn f() { { let a: Alloc<'_> = init(); } let a = 1; }",
            "fn f() { if cond { let a = heap.frame(); } else { let a = 1; } }",
        ]);
    }

    #[test]
    fn signature_braces_are_not_the_body() {
        for source in [
            "fn f(x: i64) using { cap: Cap } -> i64 { let cap = x; cap }",
            "fn f(x: i64) -> i64 using { cap: Cap } { let cap = x; cap }",
            "fn f<const N: usize>() using { cap: Cap } where const { N > 0 } { let cap = N; }",
            "fn f<const N: usize>(cap: Alloc<'_>) where const { N > 0 } { let cap = N; }",
        ] {
            assert_eq!(found(R, source, FILE), [("let", "cap")]);
        }
        none(R, &[
            "fn f() using { cap: Cap } where const { let cap = true; cap } { work(); }",
            "trait T { fn f() using { cap: Cap }; fn g() { let cap = 1; } }",
        ]);
    }

    #[test]
    fn accepted_controls() {
        none(R, &[
            // Made from the capability itself (`init_head` in `let_binding`: drop that check
            // and the first two flip).
            "fn f() using alloc: Alloc<'_> { with alloc = scratch { work(); } }",
            "fn f(cx: &uniq Cx) { let cx = &uniq *cx; }",
            "fn f(alloc: Alloc<'_>) { let alloc = alloc.frame(); }",
            "fn f(cx: &mut Cx) { let cx = &*cx; }",
            // Not a capability: no capability type, no allocator bound.
            "fn f(a: u8, ops: &[u8]) { for a in ops {} }",
            "fn f<A: Copy>(alloc: A) { let alloc = 1; }",
            // A field's name, a path's segment, a variant are not bindings.
            "fn f(out: &mut Out) { let S { out: o } = s(); let x = out::thing(); }",
            // `||` is no closure's parameter list; `a | b` is an operator.
            "fn f(out: &mut Out, a: u8) { let k = || 1; let m = a | out_bits(); }",
            // `self` is no parameter a body can rebind by name.
            "fn f(&self, n: u8) { let n = 2; }",
        ]);
    }
}
