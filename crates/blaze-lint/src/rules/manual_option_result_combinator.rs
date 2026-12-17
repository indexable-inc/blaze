#![blaze::spelling_table = "Option, Result, and control-flow spellings checked by manual-option-result-combinator"]
//! `manual-option-result-combinator` (`blaze::manual_option_result_combinator`): warns on trivial
//! 2-arm `match` expressions that simply re-wrap `Option` or `Result`
//! (`match expr { Some(v) => Some(...), None => None }`,
//! `match expr { Some(v) => opt_expr, None => None }`,
//! `match expr { Ok(v) => Ok(...), Err(e) => Err(e) }`,
//! `match expr { Ok(v) => res_expr, Err(e) => Err(e) }`), suggesting `.map(...)` or
//! `.and_then(...)`.
//!
//! Carefully skips:
//! - `const fn`, `const`, `static`, and `const { ... }` contexts (where `.map`/`.and_then`
//!   closures are not `const`),
//! - match arms with guards (`Some(v) if cond => ...`), attributes, or non-simple destructuring
//!   patterns (`Some(Foo::Bar(x))`),
//! - multi-statement block bodies (`{ let a = ...; Some(a) }`),
//! - bodies containing early control flow (`return`, `break`, `continue`, `yield`, `?`, `.await`),
//!   diverging macros (`panic!`, `unreachable!`, `todo!`, `unimplemented!`), assignments, or
//!   nested loops/`match`,
//! - error-converting `Err` arms (`Err(e) => Err(e.into())`),
//! - nested items (`whole == split`),
//! - test code (`TestBits::ANY`) and `#[allow(blaze::manual_option_result_combinator)]` /
//!   `#[expect(blaze::manual_option_result_combinator)]` / `#![allow(blaze::manual_option_result_combinator)]`.

use crate::engine::{K, Tok};
use crate::rules::func_scan::{
    find_stmt_semi, range_has_assignment, range_has_diverge_macro, range_has_early_exit,
};
use crate::rules::scope_track::is_locally_allowed;
use crate::rules::{Kind, Module, Sink, View, find_loop_body_open};
use crate::sequences::{W_CONST, W_FN, W_IMPL, W_MATCH, W_MOD, W_STATIC, W_TRAIT};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ManualOptionResultCombinator,
    template: Template::ManualOptionResultCombinator,
    name: "manual-option-result-combinator",
    lint: "manual_option_result_combinator",
    version: 13,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "manual-option-map",
            message: "trivial `match` on `Option` re-wrapping `Some`/`None`: replace with `.map(|v| ...)` \
                      for concise declarative flow (`#[allow(blaze::manual_option_result_combinator)]` to silence)",
        },
        Kind {
            name: "manual-option-and-then",
            message: "trivial `match` on `Option` forwarding `None`: replace with `.and_then(|v| ...)` \
                      for concise declarative flow (`#[allow(blaze::manual_option_result_combinator)]` to silence)",
        },
        Kind {
            name: "manual-result-map",
            message: "trivial `match` on `Result` re-wrapping `Ok`/`Err`: replace with `.map(|v| ...)` \
                      for concise declarative flow (`#[allow(blaze::manual_option_result_combinator)]` to silence)",
        },
        Kind {
            name: "manual-result-and-then",
            message: "trivial `match` on `Result` forwarding `Err`: replace with `.and_then(|v| ...)` \
                      for concise declarative flow (`#[allow(blaze::manual_option_result_combinator)]` to silence)",
        },
    ],
};

const MANUAL_OPTION_MAP: u8 = 0;
const MANUAL_OPTION_AND_THEN: u8 = 1;
const MANUAL_RESULT_MAP: u8 = 2;
const MANUAL_RESULT_AND_THEN: u8 = 3;

const MAX_BLOCK_DEPTH: usize = 128;

#[derive(Clone, Copy)]
struct Arm {
    pat_from: usize,
    pat_to: usize,
    body_from: usize,
    body_to: usize,
}

impl Arm {
    const EMPTY: Arm = Arm { pat_from: 0, pat_to: 0, body_from: 0, body_to: 0 };
}

/// Const context for the match rule. A nested function can reset the enclosing const context.
pub(super) struct ConstContext {
    const_stack: [bool; MAX_BLOCK_DEPTH],
    block_depth: usize,
    in_const: bool,
    in_const_item_init: bool,
    const_item_depth: usize,
    pending_fn: bool,
    pending_fn_const: bool,
    pending_item: bool,
    item_group: u32,
}

impl ConstContext {
    pub(super) const fn new() -> Self {
        Self {
            const_stack: [false; MAX_BLOCK_DEPTH],
            block_depth: 0,
            in_const: false,
            in_const_item_init: false,
            const_item_depth: 0,
            pending_fn: false,
            pending_fn_const: false,
            pending_item: false,
            item_group: 0,
        }
    }

    pub(super) fn token(&mut self, view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, tok: Tok, bare_word: bool) {
        match tok.k {
            K::P(b'(' | b'[') => {
                if self.pending_item || self.pending_fn {
                    self.item_group = self.item_group.saturating_add(1);
                }
            }
            K::P(b')' | b']') => {
                if self.pending_item || self.pending_fn {
                    self.item_group = self.item_group.saturating_sub(1);
                }
            }
            K::P(b';') => {
                if self.item_group == 0 {
                    self.pending_fn = false;
                    self.pending_fn_const = false;
                    self.pending_item = false;
                }
                if self.in_const_item_init && self.block_depth == self.const_item_depth {
                    self.in_const_item_init = false;
                    self.in_const = if self.block_depth > 0 && self.block_depth <= MAX_BLOCK_DEPTH {
                        self.const_stack[self.block_depth - 1]
                    } else {
                        false
                    };
                }
            }
            K::P(b'{') => {
                // A braced capability clause or const predicate is still part of the signature.
                let next_const = if i > 0 && view.is_ident(i - 1, "const") {
                    true
                } else if self.pending_fn && i > 0 && view.is_ident(i - 1, "using") {
                    self.in_const
                } else if self.pending_fn && self.item_group == 0 {
                    self.pending_fn = false;
                    let c = self.pending_fn_const;
                    self.pending_fn_const = false;
                    c
                } else if self.pending_item && self.item_group == 0 {
                    self.pending_item = false;
                    false
                } else {
                    self.in_const
                };
                if self.block_depth < MAX_BLOCK_DEPTH {
                    self.const_stack[self.block_depth] = self.in_const;
                }
                self.block_depth += 1;
                self.in_const = next_const;
            }
            K::P(b'}') => {
                self.block_depth = self.block_depth.saturating_sub(1);
                self.in_const = if self.block_depth < MAX_BLOCK_DEPTH { self.const_stack[self.block_depth] } else { false };
            }
            K::Ident if tok.word() == W_MATCH && !self.in_const && !tok.in_comptime() => {
                // In postfix and piped matches the keyword itself ends the
                // header. A prefix match may instead have a block scrutinee.
                let open = if view.match_receiver_end(i).is_some() {
                    i + 1
                } else if bare_word {
                    let Some(open) = find_loop_body_open(view, i + 1) else { return };
                    if open <= i + 1 {
                        return;
                    }
                    open
                } else {
                    return;
                };
                let Some(close) = view.closing(open) else { return };
                let Some(kind) = classify_trivial_match(view, open + 1, close) else { return };
                if !is_locally_allowed(view, i, RULE.lint) {
                    sink.report(view.span(i, open - 1), kind);
                }
            }
            K::Ident if bare_word => match tok.word() {
                W_CONST => {
                    if is_const_fn_prefix(view, i) {
                        self.pending_fn_const = true;
                    } else if !view.punct(i + 1, b'{') && view.path_ident(i + 1).is_some() {
                        // `const NAME: Ty = ...;` (not `const { ... }`, not `for const`).
                        let is_for_const = i > 0 && view.is_ident(i - 1, "for");
                        if !is_for_const {
                            self.in_const_item_init = true;
                            self.const_item_depth = self.block_depth;
                            self.in_const = true;
                        }
                    }
                }
                W_STATIC => {
                    // `static [mut] NAME: Ty = ...;` (exclude `'static`, which has `K::Life`).
                    if view.path_ident(i + 1).is_some() {
                        self.in_const_item_init = true;
                        self.const_item_depth = self.block_depth;
                        self.in_const = true;
                    }
                }
                W_FN if view.path_ident(i + 1).is_some() => {
                    self.pending_fn = true;
                    self.item_group = 0;
                }
                W_IMPL | W_TRAIT | W_MOD => {
                    self.pending_item = true;
                    self.pending_fn = false;
                    self.pending_fn_const = false;
                    self.item_group = 0;
                }
                _ => {}
            },
            K::P(_) | K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other => {}
        }
    }
}

/// A const function can have additional modifiers, including `comptime`.
fn is_const_fn_prefix(view: &View<'_, '_>, i: usize) -> bool {
    let mut k = i + 1;
    while view.ident(k).is_some_and(|word| word != "const" && crate::engine::is_fn_modifier(word)) {
        k += 1;
    }
    if view.is_ident(k, "extern") {
        k += 1;
        if view.kind(k) == Some(K::Lit) {
            k += 1;
        }
    }
    view.is_ident(k, "fn") && view.path_ident(k + 1).is_some()
}

/// Parses `from..to` as an exact 2-arm `match` body and classifies trivial `Option` / `Result`
/// combinator rewrites.
fn classify_trivial_match(view: &View<'_, '_>, from: usize, to: usize) -> Option<u8> {
    let [arm0, arm1] = parse_exact_two_arms(view, from, to)?;

    // Try Option pair (either order).
    if let Some(kind) = check_option_pair(view, arm0, arm1).or_else(|| check_option_pair(view, arm1, arm0)) {
        return Some(kind);
    }
    // Try Result pair (either order).
    check_result_pair(view, arm0, arm1).or_else(|| check_result_pair(view, arm1, arm0))
}

/// Splits `from..to` into exactly two guard-free, attribute-free match arms.
fn parse_exact_two_arms(view: &View<'_, '_>, from: usize, to: usize) -> Option<[Arm; 2]> {
    let mut arms = [Arm::EMPTY; 2];
    let mut count = 0usize;
    let mut cur = from;

    // Bounded: `cur` strictly advances to `to`.
    while cur < to {
        if count >= 2 {
            return None;
        }
        // Skip arms carrying attributes (`#[cfg(...)]`, `#[allow(...)]`).
        if view.punct(cur, b'#') {
            return None;
        }
        let pat_from = cur;
        let mut arrow = None;
        // Bounded: scans pattern to top-level `=>` before `to`.
        while cur < to {
            let Some(tok) = view.tok(cur) else { return None };
            match tok.k {
                K::P(b'(' | b'[' | b'{') => {
                    let close = view.closing(cur)?;
                    if close >= to {
                        return None;
                    }
                    cur = close + 1;
                    continue;
                }
                K::Ident if !tok.in_attr() && !tok.after_dot() && !tok.after_colons() && view.is_ident(cur, "if") => {
                    // Match guard disqualifies trivial combinator rewrite.
                    return None;
                }
                K::P(b'=') if view.pair(cur, b'=', b'>') => {
                    arrow = Some(cur);
                    break;
                }
                K::P(b',') => return None,
                K::P(_) | K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other => {}
            }
            cur += 1;
        }
        let arrow_idx = arrow?;
        let pat_to = arrow_idx;
        if pat_from >= pat_to {
            return None;
        }

        let body_from = arrow_idx + 2;
        if body_from >= to {
            return None;
        }

        // Determine arm body end (`{ ... }` block arm may omit trailing `,`).
        let (body_to, next_cur) = if view.punct(body_from, b'{') {
            let block_close = view.closing(body_from)?;
            if block_close >= to {
                return None;
            }
            let after_block = block_close + 1;
            if after_block == to {
                (after_block, after_block)
            } else if view.punct(after_block, b',') {
                (after_block, after_block + 1)
            } else if matches!(view.ident(after_block), Some("Some" | "None" | "Ok" | "Err" | "Option" | "Result" | "core")) {
                (after_block, after_block)
            } else {
                // `{ ... }` is followed by an operator/method chain (e.g. `{ a } + b`): scan to `,`.
                let end = scan_arm_expr_end(view, after_block, to)?;
                let next = if end < to && view.punct(end, b',') { end + 1 } else { end };
                (end, next)
            }
        } else {
            let end = scan_arm_expr_end(view, body_from, to)?;
            let next = if end < to && view.punct(end, b',') { end + 1 } else { end };
            (end, next)
        };

        if body_from >= body_to {
            return None;
        }
        *arms.get_mut(count)? = Arm { pat_from, pat_to, body_from, body_to };
        count += 1;
        cur = next_cur;
    }

    if count == 2 { Some(arms) } else { None }
}

fn scan_arm_expr_end(view: &View<'_, '_>, start: usize, to: usize) -> Option<usize> {
    let mut k = start;
    // Bounded: advances `k` strictly forward up to `to`.
    while k < to {
        let Some(tok) = view.tok(k) else { return None };
        match tok.k {
            K::P(b'(' | b'[' | b'{') => {
                let close = view.closing(k)?;
                if close >= to {
                    return None;
                }
                k = close + 1;
                continue;
            }
            K::P(b',') => return Some(k),
            K::P(_) | K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::Hole | K::Other => {}
        }
        k += 1;
    }
    Some(to)
}

/// Unwraps a single-expression `{ <expr> }` block (rejecting multi-statement blocks with `;`).
fn unwrap_single_expr_body(view: &View<'_, '_>, from: usize, to: usize) -> Option<(usize, usize)> {
    if from >= to {
        return None;
    }
    if view.punct(from, b'{') {
        let close = view.closing(from)?;
        if close + 1 != to || close <= from + 1 {
            return None;
        }
        // Any `;` at block depth 0 means multiple statements or a unit-returning statement.
        if find_stmt_semi(view, from + 1, close).is_some() {
            return None;
        }
        Some((from + 1, close))
    } else {
        Some((from, to))
    }
}

fn check_option_pair(view: &View<'_, '_>, some_arm: Arm, none_arm: Arm) -> Option<u8> {
    if !is_none_path(view, none_arm.pat_from, none_arm.pat_to) {
        return None;
    }
    let (n_from, n_to) = unwrap_single_expr_body(view, none_arm.body_from, none_arm.body_to)?;
    if !is_none_path(view, n_from, n_to) {
        return None;
    }
    if parse_variant_single_binding(view, some_arm.pat_from, some_arm.pat_to, "Option", "Some", true).is_none() {
        return None;
    }
    let (b_from, b_to) = unwrap_single_expr_body(view, some_arm.body_from, some_arm.body_to)?;
    if !is_pure_single_expr(view, b_from, b_to) || is_none_path(view, b_from, b_to) {
        return None;
    }
    if variant_argument(view, b_from, b_to, "Option", "Some").is_some() {
        Some(MANUAL_OPTION_MAP)
    } else {
        Some(MANUAL_OPTION_AND_THEN)
    }
}

fn check_result_pair(view: &View<'_, '_>, ok_arm: Arm, err_arm: Arm) -> Option<u8> {
    let err_name = parse_variant_single_binding(view, err_arm.pat_from, err_arm.pat_to, "Result", "Err", false)?;
    let (e_from, e_to) = unwrap_single_expr_body(view, err_arm.body_from, err_arm.body_to)?;
    let (arg, end) = variant_argument(view, e_from, e_to, "Result", "Err")?;
    if end != arg + 1 || !view.is_ident(arg, err_name) {
        return None;
    }
    if parse_variant_single_binding(view, ok_arm.pat_from, ok_arm.pat_to, "Result", "Ok", true).is_none() {
        return None;
    }
    let (b_from, b_to) = unwrap_single_expr_body(view, ok_arm.body_from, ok_arm.body_to)?;
    if !is_pure_single_expr(view, b_from, b_to) || variant_argument(view, b_from, b_to, "Result", "Err").is_some() {
        return None;
    }
    if variant_argument(view, b_from, b_to, "Result", "Ok").is_some() {
        Some(MANUAL_RESULT_MAP)
    } else {
        Some(MANUAL_RESULT_AND_THEN)
    }
}

fn is_pure_single_expr(view: &View<'_, '_>, from: usize, to: usize) -> bool {
    if from >= to {
        return false;
    }
    // Stop at the first nested match before running the full expression
    // scans. On deeply nested maps, each level only reads its own prefix.
    if (from..to).any(|i| matches!(view.ident(i), Some("loop" | "while" | "for" | "match"))) {
        return false;
    }
    !range_has_early_exit(view, from, to)
        && !range_has_diverge_macro(view, from, to)
        && !range_has_assignment(view, from, to)
}

/// Skips optional `[core::(option|result)::][<EnumName>::]` prefix and returns the index of the
/// variant identifier.
fn skip_enum_prefix(view: &View<'_, '_>, from: usize, to: usize, enum_name: &str) -> usize {
    let mut cur = from;
    if cur + 6 < to
        && view.is_ident(cur, "core")
        && view.colons(cur + 1)
        && matches!(view.ident(cur + 3), Some("option" | "result"))
        && view.colons(cur + 4)
    {
        cur += 6;
    }
    if cur + 3 < to && view.is_ident(cur, enum_name) && view.colons(cur + 1) {
        cur += 3;
    }
    cur
}

fn is_none_path(view: &View<'_, '_>, from: usize, to: usize) -> bool {
    let cur = skip_enum_prefix(view, from, to, "Option");
    cur + 1 == to && view.is_ident(cur, "None")
}

/// Matches `[prefix]<Variant>([ref] [mut] <ident>)` and returns `<ident>`.
fn parse_variant_single_binding<'u>(
    view: &View<'u, '_>,
    from: usize,
    to: usize,
    enum_name: &str,
    variant: &str,
    allow_wildcard: bool,
) -> Option<&'u str> {
    let cur = skip_enum_prefix(view, from, to, enum_name);
    if cur + 3 >= to || !view.is_ident(cur, variant) || !view.punct(cur + 1, b'(') {
        return None;
    }
    let close = view.closing(cur + 1)?;
    if close + 1 != to {
        return None;
    }
    let mut inner = cur + 2;
    if inner < close && view.is_ident(inner, "ref") {
        inner += 1;
    }
    if inner < close && view.is_ident(inner, "mut") {
        inner += 1;
    }
    if inner + 1 != close {
        return None;
    }
    let name = view.ident(inner)?;
    if !allow_wildcard && name == "_" {
        return None;
    }
    Some(name)
}

/// The payload of a complete `Variant(expr)` or `expr |> Variant` arm.
/// For example, `convert(e) |> Err` does not forward `e` unchanged.
fn variant_argument(
    view: &View<'_, '_>,
    from: usize,
    to: usize,
    enum_name: &str,
    variant: &str,
) -> Option<(usize, usize)> {
    let last = to.checked_sub(1)?;
    let open = if view.punct(last, b')') { view.opening(last)? } else { to };
    if open <= from {
        return None;
    }
    let name = open - 1;
    if !view.is_ident(name, variant) {
        return None;
    }
    let mut end = last;
    if open < last && view.punct(last - 1, b',') {
        end -= 1;
    }
    if skip_enum_prefix(view, from, open, enum_name) == name {
        return (open + 1 < end).then_some((open + 1, end));
    }
    if open < to && end != open + 1 && !(end == open + 2 && view.is_ident(open + 1, "_")) {
        return None;
    }
    // A standard path has at most three qualifiers (`core::result::Result::`).
    for width in [0, 3, 6, 9] {
        let root = name.checked_sub(width)?;
        if root < from + 3 {
            return None;
        }
        if view.after_pipe(root) && skip_enum_prefix(view, root, open, enum_name) == name {
            return Some((from, root - 2));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

    const R: Rule = Rule::ManualOptionResultCombinator;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "manual-option-result-combinator");
        assert!(Rule::from_name("manual-option-result-combinator") == Some(R));
        assert!(R.lint() == Some("manual_option_result_combinator"));
        assert!(Rule::from_lint("manual_option_result_combinator") == Some(R));
        assert!(Template::ManualOptionResultCombinator.rule() == R);
        assert!(!R.typed());

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::manual_option_result_combinator)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn piped_constructors_use_the_complete_payload() {
        for text in [
            "fn f() { x.match { Some(v) => v |> Some, None => None } }",
            "fn f() { x |> match { Some(v) => v |> next |> Option::Some(_), None => None } }",
        ] {
            assert_eq!(found(R, text, FILE), [("manual-option-map", "match")]);
        }
        for text in [
            "fn f() { r.match { Ok(v) => v |> Ok, Err(e) => e |> Err } }",
            "fn f() { r |> match { Ok(v) => v |> Result::Ok(), Err(e) => e |> core::result::Result::Err(_) } }",
        ] {
            assert_eq!(found(R, text, FILE), [("manual-result-map", "match")]);
        }
        assert_eq!(found(R, "fn f() { r.match { Ok(v) => v |> parse, Err(e) => e |> Err } }", FILE),
            [("manual-result-and-then", "match")]);
        none(R, &[
            "fn f() { r.match { Ok(v) => v |> Err, Err(e) => e |> Err } }",
            "fn f() { r.match { Ok(v) => v |> Ok, Err(e) => e |> convert |> Err } }",
            "fn f() { r.match { Ok(v) => v |> Ok, Err(e) => e |> other::Err } }",
        ]);
    }

    #[test]
    fn matches_after_receivers_and_pipes() {
        for text in [
            "fn f(x: Option<u32>) -> Option<u32> using alloc: Alloc<'_> { x.match { Some(v) => Some(v + 1), None => None } }",
            "fn f() { get() |> match { Some(v) => Some(v + 1), None => None } }",
            "fn f() { assert_eq!(x.match { Some(v) => Some(v), None => None }, x); }",
            "fn f() { x.match { Some(v) => v.match { Some(w) => Some(w), None => None }, None => None } }",
        ] {
            assert_eq!(found(R, text, FILE), [("manual-option-map", "match")]);
        }
        assert_eq!(found(R, "fn f() { r.match { Ok(v) => Ok(v + 1), Err(e) => Err(e) } }", FILE),
            [("manual-result-map", "match")]);
        none(R, &[
            "fn f() { r.match { Ok(v) => Ok(v + 1), Err(e) => Err(convert(e)) } }",
            "fn f() { x |> match { Some(v) if ready(v) => Some(v), None => None } }",
            "fn f() { comptime { x.match { Some(v) => Some(v), None => None } } }",
            "fn f() { stringify!(x.match { Some(v) => Some(v), None => None }); }",
            "pub comptime fn f(x: Option<type>) -> type { x |> match { Some(v) => Some(v), None => None } }",
            "const fn f() { x.match { Some(v) => Some(v), None => None } }",
            "const r#type: Option<u8> = x.match { Some(v) => Some(v), None => None };",
            "static r#type: Option<u8> = x.match { Some(v) => Some(v), None => None };",
        ]);
    }

    #[test]
    fn flags_trivial_option_and_result_matches() {
        assert!(
            found(
                R,
                "fn f(x: Option<u32>) -> Option<u32> { match x { Some(v) => Some(v + 1), None => None } }",
                FILE,
            ) == [("manual-option-map", "match x")]
        );
        assert!(
            found(
                R,
                "fn f(x: Option<u32>) -> Option<u32> { match x { None => None, Some(v) => v.checked_add(1) } }",
                FILE,
            ) == [("manual-option-and-then", "match x")]
        );
        assert!(
            found(
                R,
                "fn f(r: Result<u32, E>) -> Result<u32, E> { match r { Ok(v) => Ok(v * 2), Err(e) => Err(e) } }",
                FILE,
            ) == [("manual-result-map", "match r")]
        );
        assert!(
            found(
                R,
                "fn f(r: Result<&str, E>) -> Result<u32, E> { match r { Err(e) => Err(e), Ok(s) => parse(s) } }",
                FILE,
            ) == [("manual-result-and-then", "match r")]
        );
        assert!(
            found(
                R,
                "fn f(x: Option<u32>) -> Option<u32> { match x { Some(v) => { Some(v * 3) } None => None } }",
                FILE,
            ) == [("manual-option-map", "match x")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(x: Option<u32>) -> Option<u32> { match x { Some(v) => Some(v + 1), None => None } }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        assert!(out.list.len() == 1);
        let msg = message(&only, src, &out, &out.list[0]);
        assert!(msg.as_str().contains(".map(|v|"), "msg: {}", msg.as_str());
    }

    #[test]
    fn skips_early_exits_const_fn_guards_error_conversion_multi_stmt_allows_and_tests() {
        none(
            R,
            &[
                // Early `?` / `return` / `break` / `continue` inside body cannot move into `.map()`.
                "fn f(x: Option<u32>) -> Result<Option<u32>, E> { Ok(match x { Some(v) => Some(fallible(v)?), None => None }) }",
                "fn f(x: Option<u32>) -> Option<u32> { match x { Some(v) => return Some(v), None => None } }",
                "fn f(xs: &[Option<u32>]) { for x in xs { let _ = match x { Some(v) => { break }, None => None }; } }",
                // Multi-statement block body.
                "fn f(x: Option<u32>) -> Option<u32> { match x { Some(v) => { let y = v + 1; Some(y) }, None => None } }",
                // Side-effecting assignment inside arm body.
                "fn f(x: Option<u32>, c: &mut u32) -> Option<u32> { match x { Some(v) => { *c += 1; Some(v) }, None => None } }",
                // Error conversion (`Err(e) => Err(e.into())`), not trivial forwarding.
                "fn f(r: Result<u32, E1>) -> Result<u32, E2> { match r { Ok(v) => Ok(v + 1), Err(e) => Err(e.into()) } }",
                // Match guard.
                "fn f(x: Option<u32>) -> Option<u32> { match x { Some(v) if v > 0 => Some(v), _ => None } }",
                // `const fn` / `const` / `const {}` (Option::map is not const!).
                "const fn f(x: Option<u32>) -> Option<u32> { match x { Some(v) => Some(v + 1), None => None } }",
                "const fn f(x: Option<u32>) -> Option<u32> using { alloc: Alloc<'_> } { match x { Some(v) => Some(v + 1), None => None } }",
                "const X: Option<u32> = match Some(1) { Some(v) => Some(v + 1), None => None };",
                "fn f() -> Option<u32> { const { match Some(1) { Some(v) => Some(v + 1), None => None } } }",
                // Diverging macro inside arm body.
                "fn f(x: Option<u32>) -> Option<u32> { match x { Some(v) => todo!(), None => None } }",
                // Both arms returning `None` or `Ok` returning `Err`.
                "fn f(x: Option<u32>) -> Option<u32> { match x { Some(_) => None, None => None } }",
                "fn f(r: Result<u32, E>) -> Result<u32, E> { match r { Ok(_) => Err(E), Err(e) => Err(e) } }",
                // Local/crate allows.
                "#[allow(blaze::manual_option_result_combinator)]\nfn f(x: Option<u32>) -> Option<u32> { match x { Some(v) => Some(v + 1), None => None } }",
                "fn f(x: Option<u32>) -> Option<u32> { #[expect(blaze::manual_option_result_combinator)] match x { Some(v) => Some(v + 1), None => None } }",
                "#![allow(blaze::manual_option_result_combinator)]\nfn f(x: Option<u32>) -> Option<u32> { match x { Some(v) => Some(v + 1), None => None } }",
                // Test code exempt.
                "#[test]\nfn t() { let _ = match Some(1) { Some(v) => Some(v + 1), None => None }; }",
                // Malformed input never panics.
                "fn broken(x: Option<u32>) { match x { Some(v) =>",
            ],
        );

        // Nested non-const `fn` inside `const` item still lints identically (`whole == split`).
        assert!(
            found(
                R,
                "const C: () = { fn inner(x: Option<u32>) -> Option<u32> { match x { Some(v) => Some(v + 1), None => None } } };",
                FILE,
            ) == [("manual-option-map", "match x")]
        );
        assert!(
            found(
                R,
                "fn f(x: Option<u32>) -> Option<u32> { match x { Some(v) => Some(v + 1), None => None } }",
                Scope::file(TestBits::CFG, false, false),
            )
            .is_empty()
        );
    }
}
