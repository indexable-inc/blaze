#![blaze::spelling_table = "standard heap-allocating container names checked by the token-level alloc-in-loop lint"]
//! `alloc-in-loop` (`blaze::alloc_in_loop`): warns by default on non-escaping fresh heap
//! allocations inside `for`/`while`/`loop` bodies (`Vec::new`, `String::new`, `HashMap::new`,
//! `BTreeMap::new`, `HashSet::new`, `BTreeSet::new`, `VecDeque::new`, `::with_capacity`,
//! `format!`, `.to_string()`, `.to_owned()`, `.to_vec()`), suggesting hoisting the buffer above
//! the loop and `.clear()`ing each iteration or allocating in a loop-scoped `region` / scratch
//! arena.
//!
//! Carefully skips allocations that **escape** the loop (returned via `return`/`break`, pushed
//! or inserted into an outer collection, assigned to an outer variable, moved into a struct
//! literal/enum/closure that outlives the iteration, or transferred via `.into_*()`), eliminating
//! false positives on legitimate per-item output construction.
//!
//! Exempt in test code (`TestBits::ANY`) and locally suppressible with
//! `#[expect(blaze::alloc_in_loop, reason = "...")]` /
//! `#![expect(blaze::alloc_in_loop, reason = "...")]` (legacy `#[allow(blaze::alloc_in_loop)]`
//! is also honored).

use crate::engine::K;
use crate::loop_tokens::{constructor_target, terminal_target};
use crate::rules::func_scan::{
    find_stmt_semi, is_inside_move_closure, parse_let_binding_name,
    skip_let_type_to_eq,
};
use crate::rules::scope_track::{is_locally_allowed, path_start};
use crate::rules::{Kind, Module, Sink, View, nested_item_end};
use crate::sequences::{
    W_FORMAT, W_TO_OWNED, W_TO_STRING, W_TO_VEC, W_WITH_CAPACITY,
};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::AllocInLoop,
    template: Template::AllocInLoop,
    name: "alloc-in-loop",
    lint: "alloc_in_loop",
    version: 4,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "alloc-ctor",
            message: "a loop-local buffer can repeatedly allocate as it grows: reuse a \
                      `bstd::cap` buffer with `using alloc: Alloc<'_>` and `.clear()`, or use a \
                      loop-scoped `region`",
        },
        Kind {
            name: "format-macro",
            message: "non-escaping heap allocation via `format!` inside a loop allocates every iteration: \
                      write directly to the destination, reuse a `bstd::cap::String` with `.clear()` and `.push_str()`, \
                      or allocate in a loop-scoped `region` / scratch arena",
        },
        Kind {
            name: "to-owned-alloc",
            message: "non-escaping heap allocation inside a loop allocates every iteration: borrow \
                      `&str`/`&[T]`, hoist a reusable buffer above the loop and `.clear()` it, or \
                      allocate in a loop-scoped `region` / scratch arena",
        },
    ],
};

const ALLOC_CTOR: u8 = 0;
const FORMAT_MACRO: u8 = 1;
const TO_OWNED_ALLOC: u8 = 2;

/// Macros that implicitly borrow their arguments rather than taking ownership.
const BORROWING_MACROS: [&str; 13] = [
    "print",
    "println",
    "eprint",
    "eprintln",
    "write",
    "writeln",
    "format_args",
    "assert",
    "assert_eq",
    "assert_ne",
    "debug_assert",
    "debug_assert_eq",
    "debug_assert_ne",
];

/// Fused single-pass entry point called from `Pass::on_word` on `WC_MOD_ALLOC_LOOP` when
/// `tok.in_loop() && !tok.in_attr()`.
#[inline]
pub(crate) fn check_at(
    view: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize, word_id: u16, capability: bool,
    block_close: Option<usize>,
) {
    let Some(tok) = view.tok(i) else { return };
    if view.after_pipe(i) && matches!(word_id, W_TO_STRING | W_TO_OWNED | W_TO_VEC) {
        if !terminal_target(view, i) {
            return;
        }
        let Some(start) = i.checked_sub(3).and_then(|at| view.pipe_input_start(at)) else { return };
        let end = if view.punct(i + 1, b'(') {
            let Some(close) = view.closing(i + 1) else { return };
            close
        } else { i };
        if !escapes_loop(view, start, end, block_close) && !is_locally_allowed(view, i, "alloc_in_loop") {
            sink.report(view.span(i, end), TO_OWNED_ALLOC);
        }
    } else if tok.after_dot() {
        if matches!(word_id, W_TO_STRING | W_TO_OWNED | W_TO_VEC)
            && i > 0
            && view.punct(i + 1, b'(')
            && view.punct(i + 2, b')')
        {
            let Some(expr_start) = receiver_expr_start(view, i - 1) else { return };
            let expr_end = i + 2;
            if !escapes_loop(view, expr_start, expr_end, block_close)
                && !is_locally_allowed(view, i, "alloc_in_loop")
            {
                sink.report(view.span(i - 1, i + 2), TO_OWNED_ALLOC);
            }
        }
    } else if !tok.is_decl_name() {
        if word_id == W_FORMAT {
            if view.punct(i + 1, b'!')
                && matches!(view.kind(i + 2), Some(K::P(b'(' | b'[' | b'{')))
            {
                let Some(expr_end) = view.closing(i + 2) else { return };
                let start = path_start(view, i);
                if !escapes_loop(view, start, expr_end, block_close)
                    && !is_locally_allowed(view, i, "alloc_in_loop")
                {
                    sink.report(view.span(start, i + 1), FORMAT_MACRO);
                }
            }
        } else if !matches!(word_id, W_TO_STRING | W_TO_OWNED | W_TO_VEC) {
            let Some(end) = constructor_target(view, i, W_WITH_CAPACITY) else { return };
            let start = path_start(view, i);
            let target = if start >= 2 && view.colons(start - 2) { start - 2 } else { start };
            let piped = view.after_pipe(target);
            let expr_start = if piped {
                let Some(input) = target.checked_sub(3).and_then(|at| view.pipe_input_start(at)) else { return };
                input
            } else { target };
            // The empty capability container is just a header. Reserving a
            // capacity, even with an explicit allocator, can still allocate.
            let expr_end = if view.punct(end + 1, b'(') {
                let Some(close) = view.closing(end + 1) else { return };
                close
            } else { end };
            if !piped && view.is_ident(end, "new") && expr_end == end + 2 {
                let shared = i >= 3 && view.colons(i - 2) && view.is_ident(i - 3, "shared");
                let map_or_set = matches!(view.ident(i), Some("Map" | "Set" | "OrderMap" | "OrderSet"));
                if !shared && (capability || map_or_set) {
                    return;
                }
            }
            if !escapes_loop(view, expr_start, expr_end, block_close)
                && !is_locally_allowed(view, i, "alloc_in_loop")
            {
                sink.report(view.span(start, end), ALLOC_CTOR);
            }
        }
    }
}

/// Conservative loop-escape check for an allocation expression spanning `expr_start..=expr_end`.
/// Returns `true` when the allocated value may escape the current loop iteration (returned, pushed
/// into an outer collection, stored in a struct/enum, assigned to an outer variable, or moved into
/// a closure), suppressing false positives.
fn escapes_loop(view: &View<'_, '_>, expr_start: usize, expr_end: usize, block_close: Option<usize>) -> bool {
    // Case 1: direct RHS of `let [mut] <name> [: <ty>] = <alloc_expr>;`.
    let binding = view.punct(expr_end + 1, b';').then(|| direct_let_binding(view, expr_start)).flatten();
    if let Some((let_idx, name)) = binding {
        // `let _ = <alloc>;` is immediately discarded: never escapes.
        if name == "_" {
            return false;
        }
        let Some(block_close) = block_close else { return true };
        let semi = expr_end + 1;
        // Many distinct bindings in a generated block must not each scan
        // the whole suffix. Incomplete escape evidence cannot justify advice.
        const MAX_ESCAPE_TOKENS: usize = 4096;
        if semi >= block_close || block_close.saturating_sub(let_idx) > MAX_ESCAPE_TOKENS {
            return true;
        }
        return binding_escapes_block(view, semi + 1, block_close, name);
    }

    // Case 2: unbound allocation expression (temporary or sub-expression).
    // 2a. Immediately consumed by a non-`into*` method call or slice indexing (`x.to_string().len()`, `x.to_vec()[0]`).
    if view.punct(expr_end + 1, b'.')
        && view.ident(expr_end + 2).is_some_and(|m| m != "match" && !m.starts_with("into"))
    {
        return false;
    }
    if view.punct(expr_end + 1, b'[') {
        return false;
    }
    // 2b. Immediately compared (`x.to_string() == target`, `target != format!("{x}")`).
    if is_adjacent_comparison(view, expr_start, expr_end) {
        return false;
    }
    // 2c. Borrowed immediately (`use_str(&format!("{x}"))`, `check(&x.to_vec())`).
    if is_immediately_borrowed(view, expr_start) {
        return false;
    }
    // 2d. Standalone discarded expression statement (`Vec::new();`).
    if view.punct(expr_end + 1, b';')
        && expr_start > 0
        && matches!(view.kind(expr_start - 1), Some(K::P(b'{' | b'}' | b';')))
    {
        return false;
    }
    // 2e. Direct argument of a borrowing formatting/assertion macro (`println!("{}", format!(...))`).
    if is_in_borrowing_macro_arg(view, expr_start) {
        return false;
    }

    // Otherwise (`out.push(x.to_string())`, `return Err(format!(...))`, `break Some(x.to_vec())`,
    // `map.insert(k, Vec::new())`, `or_insert_with(|| Vec::new())`, `Row { name: x.to_string() }`,
    // `*slot = format!(...)`, block tail `{ Vec::new() }`, etc.): escapes!
    true
}

/// Checks whether `expr_start` is immediately preceded by `let [mut] <name> [: <ty>] =`.
/// Returns `(let_idx, name)` (including `"_"` for `let _ = ...`).
fn direct_let_binding<'u>(view: &View<'u, '_>, expr_start: usize) -> Option<(usize, &'u str)> {
    let eq = expr_start.checked_sub(1)?;
    if !is_bare_eq(view, eq) {
        return None;
    }
    let mut q = eq;
    let mut angle_depth = 0u32;
    for _ in 0..super::MAX_HEADER_STEPS {
        if q == 0 {
            return None;
        }
        q -= 1;
        let tok = view.tok(q)?;
        if tok.in_attr() {
            continue;
        }
        match tok.k {
            K::P(b')' | b']' | b'}') => {
                q = view.opening(q)?;
            }
            K::P(b'>') => angle_depth = angle_depth.saturating_add(1),
            K::P(b'<') => angle_depth = angle_depth.saturating_sub(1),
            K::P(b'(' | b'[' | b'{' | b';') if angle_depth == 0 => return None,
            K::Ident if angle_depth == 0 && !tok.after_dot() && !tok.after_colons() && view.is_ident(q, "let") => {
                let name_idx = if view.is_ident(q + 1, "mut") { q + 2 } else { q + 1 };
                let name = view.ident(name_idx)?;
                if skip_let_type_to_eq(view, name_idx + 1) == Some(eq) {
                    return Some((q, name));
                }
                return None;
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
    }
    None
}

/// Scans `from..block_close` (stopping at a top-level shadow of `name`, skipping nested items and
/// attributes) and returns `true` if ANY occurrence of `name` may escape the loop iteration.
fn binding_escapes_block(view: &View<'_, '_>, from: usize, block_close: usize, name: &str) -> bool {
    let mut k = from;
    let mut brace_depth = 0u32;
    // Bounded: advances `k` strictly forward up to `block_close`.
    while k < block_close {
        if let Some(end) = nested_item_end(view, k) {
            k = (end + 1).min(block_close);
            continue;
        }
        let Some(tok) = view.tok(k) else { break };
        if tok.in_attr() {
            k += 1;
            continue;
        }
        match tok.k {
            K::P(b'{') => brace_depth = brace_depth.saturating_add(1),
            K::P(b'}') => brace_depth = brace_depth.saturating_sub(1),
            K::Ident if !tok.after_dot() && !tok.after_colons() && !tok.is_decl_name() => {
                if brace_depth == 0
                    && view.is_ident(k, "let")
                    && parse_let_binding_name(view, k) == Some(name)
                {
                    // Check the shadowing `let`'s initializer before the shadow takes effect.
                    let after_name = if view.is_ident(k + 1, "mut") { k + 3 } else { k + 2 };
                    let Some(eq) = skip_let_type_to_eq(view, after_name) else { return false };
                    let Some(semi) = find_stmt_semi(view, eq + 1, block_close) else { return false };
                    let mut r = eq + 1;
                    while r < semi {
                        let Some(rtok) = view.tok(r) else { break };
                        if !rtok.in_attr()
                            && !rtok.after_dot()
                            && !rtok.after_colons()
                            && !rtok.is_decl_name()
                            && view.is_ident(r, name)
                            && var_use_escapes(view, from, r)
                        {
                            return true;
                        }
                        r += 1;
                    }
                    return false;
                }
                if view.is_ident(k, name) && var_use_escapes(view, from, k) {
                    return true;
                }
            }
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
        k += 1;
    }
    false
}

/// True when the variable occurrence at `k` moves or transfers `name` out of local scope.
fn var_use_escapes(view: &View<'_, '_>, scan_start: usize, k: usize) -> bool {
    // 1. Captured inside a `move |...|` closure (even if referenced as `&v` inside the closure).
    if is_inside_move_closure(view, scan_start, k) {
        return true;
    }
    // 2. Borrowed (`&v`, `&mut v`, `&uniq v`, `*v`).
    if is_immediately_borrowed(view, k) || (k > 0 && view.punct(k - 1, b'*')) {
        return false;
    }
    // 3. Method call (`v.push(..)`, `v.len()`, `v.as_str()`, etc.) — excluding ownership-transferring `.into*`.
    if view.punct(k + 1, b'.')
        && view.ident(k + 2).is_some_and(|m| m != "match" && !m.starts_with("into"))
    {
        return false;
    }
    // 4. Indexing (`v[i]`).
    if view.punct(k + 1, b'[') {
        return false;
    }
    // 5. Comparison (`v == other`, `other != v`).
    if is_adjacent_comparison(view, k, k) {
        return false;
    }
    // 6. LHS of assignment to the local itself (`v = ...;` or `v += ...;`).
    if is_bare_eq(view, k + 1)
        || (matches!(
            view.kind(k + 1),
            Some(K::P(b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^'))
        ) && view.punct(k + 2, b'=')
            && view.touching(k + 1))
    {
        return false;
    }
    // 7. Consumed locally by a `for _ in v { ... }` loop.
    if k > 0 && view.is_ident(k - 1, "in") && view.punct(k + 1, b'{') {
        return false;
    }
    // 8. Direct argument of a borrowing formatting/assertion macro (`println!("{}", s)`).
    if is_in_borrowing_macro_arg(view, k) {
        return false;
    }
    // Otherwise: moved by value (`out.push(v)`, `return v`, `return Err(s)`, `break Some(v)`,
    // `Item { data: v }`, `Item { v }`, `outer = v`, `tx.send(v)`, `Some(v)`, tail `v`).
    true
}

/// Walks backward from `dot` (before `.to_string()`/`.to_owned()`/`.to_vec()`) to the start of
/// its receiver expression (`x`, `a.b`, `xs[i]`, `foo(a)`).
fn receiver_expr_start(view: &View<'_, '_>, dot: usize) -> Option<usize> {
    let mut p = dot;
    // A chain may have an allocation at every link. Bound the total
    // backwards work per candidate, counting a delimited group once.
    let mut remaining = super::MAX_HEADER_STEPS;
    while p > 0 {
        remaining = remaining.checked_sub(1)?;
        let prev = p - 1;
        let Some(tok) = view.tok(prev) else { break };
        match tok.k {
            K::P(b')' | b']') => {
                let Some(open) = view.opening(prev) else { break };
                p = open;
                if p > 0
                    && (view.ident(p - 1).is_some()
                        || view.punct(p - 1, b'>')
                        || view.punct(p - 1, b')')
                        || view.punct(p - 1, b']'))
                {
                    continue;
                }
                break;
            }
            K::P(b'>') if !view.after_pipe(p) => {
                let mut q = prev;
                let mut depth = 1u32;
                // Bounded: `q` strictly decreases down to 0.
                while q > 0 && depth > 0 {
                    remaining = remaining.checked_sub(1)?;
                    q -= 1;
                    if view.punct(q, b'>') && !view.after_pipe(q + 1) {
                        depth = depth.saturating_add(1);
                    } else if view.punct(q, b'<') {
                        depth -= 1;
                    }
                }
                if depth == 0 && q >= 2 && view.colons(q - 2) {
                    p = q - 2;
                    continue;
                }
                break;
            }
            K::Ident | K::Lit => {
                p = prev;
                if p > 0 && view.punct(p - 1, b'.') {
                    p -= 1;
                    continue;
                }
                if p >= 2 && view.colons(p - 2) {
                    p -= 2;
                    continue;
                }
                break;
            }
            K::Raw | K::Life | K::Int | K::Float | K::P(_) | K::Hole | K::Other => break,
        }
    }
    Some(p)
}

#[inline]
fn is_immediately_borrowed(view: &View<'_, '_>, start: usize) -> bool {
    if start == 0 {
        return false;
    }
    if view.punct(start - 1, b'&') {
        return true;
    }
    start >= 2 && view.punct(start - 2, b'&') && matches!(view.ident(start - 1), Some("mut" | "uniq"))
}

#[inline]
fn is_bare_eq(view: &View<'_, '_>, idx: usize) -> bool {
    if !view.punct(idx, b'=') {
        return false;
    }
    let is_eq_eq = view.pair(idx, b'=', b'=') || (idx > 0 && view.pair(idx - 1, b'=', b'='));
    let is_fat_arrow = view.pair(idx, b'=', b'>');
    let is_compound = idx > 0
        && matches!(
            view.kind(idx - 1),
            Some(K::P(b'!' | b'<' | b'>' | b'+' | b'-' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^'))
        )
        && view.touching(idx - 1);
    !is_eq_eq && !is_fat_arrow && !is_compound
}

#[inline]
fn is_adjacent_comparison(view: &View<'_, '_>, start: usize, end: usize) -> bool {
    let left_cmp = start >= 2
        && (view.pair(start - 2, b'=', b'=')
            || view.pair(start - 2, b'!', b'=')
            || view.pair(start - 2, b'<', b'=')
            || view.pair(start - 2, b'>', b'='));
    let right_cmp = view.pair(end + 1, b'=', b'=')
        || view.pair(end + 1, b'!', b'=')
        || view.pair(end + 1, b'<', b'=')
        || view.pair(end + 1, b'>', b'=');
    left_cmp || right_cmp
}

/// True when `pos` is a direct argument to a borrowing formatting/assertion macro
/// (`println!`, `eprintln!`, `write!`, `assert_eq!`, ...).
fn is_in_borrowing_macro_arg(view: &View<'_, '_>, pos: usize) -> bool {
    let mut p = pos;
    for _ in 0..super::MAX_HEADER_STEPS {
        if p == 0 {
            return false;
        }
        p -= 1;
        let Some(tok) = view.tok(p) else { break };
        match tok.k {
            K::P(b')' | b']' | b'}') => match view.opening(p) {
                Some(open) => p = open,
                None => return false,
            },
            K::P(b'(' | b'[' | b'{') => {
                return p >= 2
                    && view.punct(p - 1, b'!')
                    && view.ident(p - 2).is_some_and(|m| BORROWING_MACROS.contains(&m));
            }
            K::P(b';') => return false,
            K::Ident | K::Raw | K::Life | K::Int | K::Float | K::Lit | K::P(_) | K::Hole | K::Other => {}
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message, none};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

    const R: Rule = Rule::AllocInLoop;

    #[test]
    fn registration_metadata_and_steps() {
        assert!(R.name() == "alloc-in-loop");
        assert!(Rule::from_name("alloc-in-loop") == Some(R));
        assert!(R.lint() == Some("alloc_in_loop"));
        assert!(Rule::from_lint("alloc_in_loop") == Some(R));
        assert!(Template::AllocInLoop.rule() == R);
        assert!(!R.typed());
        assert!(crate::pgo::is_perf_rule(R));

        assert!(!Step::Rust.rules().runs(R));
        for step in [Step::Suggest, Step::Edition, Step::Strict] {
            assert!(step.rules().runs(R), "{} must run {}", step.name(), R.name());
            assert!(step.levels().of(R) == Level::Advice);
        }
        let allow = RootMarks::read("#![allow(blaze::alloc_in_loop)]\nfn f() {}");
        assert!(allow.levels(Step::Suggest.levels()).of(R) == Level::Off);
    }

    #[test]
    fn pipe_allocation_escape_analysis_starts_at_the_input() {
        let text = "fn f() using alloc: Alloc<'_> { loop {
            let _ = n |> bstd::cap::Vec::<u8>::with_capacity;
            let _ = a |> Vec::new; let s = x |> to_owned(); use_str(&s);
        } }";
        assert_eq!(found(R, text, FILE), [
            ("alloc-ctor", "bstd::cap::Vec::<u8>::with_capacity"),
            ("alloc-ctor", "Vec::new"), ("to-owned-alloc", "to_owned()")
        ]);
        none(R, &[
            "fn f() { loop { return n |> Vec::with_capacity; } }",
            "fn f() { loop { let v = x |> to_vec; out.push(v); } }",
            "fn f() { loop { let f = Vec::new; x |> to_owned::other; } }",
            "fn f() { loop { comptime { let _ = x |> to_owned; } } }",
            "fn f() { loop { x.to_owned().match { v => out.push(v) } } }",
        ]);
    }

    #[test]
    fn flags_non_escaping_heap_allocations_inside_all_loop_kinds() {
        assert!(
            found(R, "fn f(xs: &[u32]) { for _ in xs { let mut v = Vec::new(); v.push(1); } }", FILE)
                == [("alloc-ctor", "Vec::new")]
        );
        assert!(
            found(R, "fn f() { while cond() { let s = String::new(); use_s(&s); } }", FILE)
                == [("alloc-ctor", "String::new")]
        );
        assert!(
            found(R, "fn f() { loop { let m = HashMap::new(); break; } }", FILE)
                == [("alloc-ctor", "HashMap::new")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { for _ in xs { let m = std::collections::BTreeMap::<u32, u32>::new(); } }", FILE)
                == [("alloc-ctor", "std::collections::BTreeMap::<u32, u32>::new")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { for x in xs { let s = format!(\"{x}\"); } }", FILE)
                == [("format-macro", "format!")]
        );
        assert!(
            found(R, "fn f(xs: &[&str]) { for x in xs { let _ = x.to_string(); let _ = x.to_owned(); } }", FILE)
                == [("to-owned-alloc", ".to_string()"), ("to-owned-alloc", ".to_owned()")]
        );
        assert!(
            found(R, "fn f(xs: &[&[u8]]) { for x in xs { let b = x.to_vec(); use_slice(&b); } }", FILE)
                == [("to-owned-alloc", ".to_vec()")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { for _ in xs { let _ = Vec::with_capacity(16); } }", FILE)
                == [("alloc-ctor", "Vec::with_capacity")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { for x in xs { use_str(&format!(\"{x}\")); } }", FILE)
                == [("format-macro", "format!")]
        );
        assert!(
            found(R, "fn f(xs: &[&str]) { for x in xs { if x.to_string().starts_with(\"a\") { hit(); } } }", FILE)
                == [("to-owned-alloc", ".to_string()")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { for x in xs { let mut v = Vec::new(); v.push(*x); for y in v { emit(y); } } }", FILE)
                == [("alloc-ctor", "Vec::new")]
        );
        assert!(
            found(R, "fn f(xs: &[u32]) { for x in xs { let s = format!(\"{x}\"); write!(out, \"{}\", s); } }", FILE)
                == [("format-macro", "format!")]
        );
        // Unrelated earlier `move ||` closure does NOT mask a later non-escaping buffer.
        assert!(
            found(R, "fn f(xs: &[u32]) { for x in xs { let v = Vec::new(); let _cb = move || 42; use_v(&v); } }", FILE)
                == [("alloc-ctor", "Vec::new")]
        );

        assert_eq!(
            found(R, "fn f() using alloc: Alloc<'_> { loop { let _ = bstd::cap::Vec::<u8>::with_capacity(32); } }", FILE),
            [("alloc-ctor", "bstd::cap::Vec::<u8>::with_capacity")]
        );

        assert_eq!(
            found(R, "fn f() using alloc: Alloc<'_> { loop { let _ = bstd::cap::Set::<u8>::with_capacity(8); } }", FILE),
            [("alloc-ctor", "bstd::cap::Set::<u8>::with_capacity")]
        );

        let alloc = blaze_own::testing::heap().alloc();
        let src = "fn f(xs: &[u32]) { for _ in xs { let _ = Vec::new(); } }";
        let only = RuleSet::only(&[R]);
        let mut out = Findings::new_in(alloc);
        assert!(lint(&only, &Unit { text: src, holes: &[], scope: FILE }, alloc, &mut out).is_ok());
        let msg = message(&only, src, &out, &out.list[0]);
        assert!(msg.as_str().contains(".clear()"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("region"), "msg: {}", msg.as_str());
        assert!(msg.as_str().contains("bstd::cap"), "msg: {}", msg.as_str());
    }

    #[test]
    fn skips_escaping_allocations_with_zero_false_positives() {
        none(
            R,
            &[
                // Bound allocation pushed into an outer collection.
                "fn f(xs: &[u32], out: &mut Vec<Vec<u32>>) { for &x in xs { let mut v = Vec::new(); v.push(x); out.push(v); } }",
                // Direct unbound allocation pushed/inserted into an outer collection.
                "fn f(xs: &[&str], out: &mut Vec<String>) { for x in xs { out.push(x.to_string()); } }",
                "fn f(xs: &[u32], out: &mut Vec<String>) { for x in xs { out.push(format!(\"{x}\")); } }",
                "fn f(xs: &[&[u8]], out: &mut Vec<Vec<u8>>) { for x in xs { out.push(x.to_vec()); } }",
                "fn f(xs: &[u32], m: &mut HashMap<u32, Vec<u32>>) { for &x in xs { m.insert(x, Vec::new()); } }",
                // Escaping via `or_insert_with` closure.
                "fn f(xs: &[u32], m: &mut HashMap<u32, Vec<u32>>) { for &x in xs { m.entry(x).or_insert_with(|| Vec::new()).push(x); } }",
                // Escaping via `return` or `break`.
                "fn f(xs: &[u32]) -> Result<(), String> { for &x in xs { if x == 0 { return Err(format!(\"zero\")); } } Ok(()) }",
                "fn f(xs: &[u32]) -> Option<String> { for &x in xs { let s = format!(\"{x}\"); if check(&s) { return Some(s); } } None }",
                "fn f(xs: &[&str]) -> String { loop { break xs[0].to_string(); } }",
                // Escaping into a struct literal or outer slot.
                "fn f(xs: &[&str], rows: &mut Vec<Row>) { for x in xs { rows.push(Row { name: x.to_string(), buf: Vec::new() }); } }",
                "fn f(xs: &[&str], rows: &mut Vec<Row>) { for x in xs { let name = x.to_string(); rows.push(Row { name }); } }",
                "fn f(xs: &[u32], last: &mut Vec<u32>) { for &x in xs { let mut v = Vec::new(); v.push(x); *last = v; } }",
                // Escaping into a `move ||` closure (even when borrowed inside the closure body).
                "fn f(xs: &[&[u8]]) { for x in xs { let v = x.to_vec(); spawn(move || { work(&v); }); } }",
                // Ownership-transferring `.into_*()` conversion.
                "fn f(xs: &[u32], out: &mut Vec<Box<[u32]>>) { for &x in xs { let mut v = Vec::new(); v.push(x); out.push(v.into_boxed_slice()); } }",
            ],
        );
    }

    #[test]
    fn suppresses_with_allow_and_stays_silent_on_hoisted_scratch_and_non_loops() {
        none(
            R,
            &[
                // Hoisted buffer reused via `.clear()` inside the loop: zero warnings.
                "fn f(xs: &[u32]) { let mut buf = Vec::new(); let mut s = String::new(); for &x in xs { buf.clear(); s.clear(); buf.push(x); } }",
                // Empty capability containers allocate nothing.
                "fn f() using alloc: Alloc<'_> { loop { let _ = bstd::cap::Map::<u8, u8>::new(); } }",
                "fn f() using alloc: Alloc<'_> { loop { let _ = blaze_own::cap::Vec::<u8>::new(); } }",
                "use bstd::cap::String; fn f() using alloc: Alloc<'_> { loop { let _ = String::new(); } }",
                // Outside any loop.
                "fn f(x: &str, bs: &[u8]) { let _ = Vec::new(); let _ = String::new(); let _ = HashMap::new(); let _ = BTreeMap::new(); let _ = format!(\"{x}\"); let _ = x.to_string(); let _ = x.to_owned(); let _ = bs.to_vec(); }",
                // `for` iterator expression runs once before the loop.
                "fn f(x: &str) { for c in x.to_string().chars() { let _ = c; } }",
                // `impl Trait for Type`, `for<'a>`, `for const` are not runtime loops.
                "impl Foo for Bar { fn f() { let _ = Vec::new(); } }",
                "fn f<F: for<'a> Fn(&'a str)>() { let _ = String::new(); }",
                "fn f() { for const f in fields_of::<T>() { let _ = Vec::new(); } }",
                // Nested `fn` inside a loop resets loop depth (`whole == split`).
                "fn f(xs: &[u32]) { for _ in xs { fn helper() { let _ = Vec::new(); } helper(); } }",
                // Scoped allows & expects.
                "#[allow(blaze::alloc_in_loop)]\nfn f(xs: &[u32]) { for _ in xs { let _ = Vec::new(); } }",
                "fn f(xs: &[u32]) { #[allow(blaze::alloc_in_loop)] for _ in xs { let _ = String::new(); } }",
                "fn f(xs: &[u32]) { for x in xs { #[expect(blaze::alloc_in_loop, reason = \"cold error\")] let _ = format!(\"{x}\"); } }",
                "#![allow(blaze::alloc_in_loop)]\nfn f(xs: &[u32]) { for _ in xs { let _ = HashMap::new(); } }",
                "fn f(xs: &[u32]) { #![allow(blaze::alloc_in_loop)] for _ in xs { let _ = BTreeMap::new(); } }",
                // Test code is exempt.
                "#[test]\nfn t() { for _ in 0..4 { let _ = Vec::new(); } }",
                "#[cfg(test)]\nmod tests { fn h() { for _ in 0..4 { let _ = format!(\"x\"); } } }",
            ],
        );

        // Statement-level allow suppresses only the annotated statement.
        let partial = "fn f(xs: &[&str]) { for x in xs { #[allow(blaze::alloc_in_loop)] let _ = x.to_string(); let _ = x.to_owned(); } }";
        assert!(found(R, partial, FILE) == [("to-owned-alloc", ".to_owned()")]);
        assert!(found(R, "fn f() { loop { let _ = Vec::new(); break; } }", Scope::file(TestBits::CFG, false, false)).is_empty());
    }
}
