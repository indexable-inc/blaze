//! Production indexing. Only discharge bounds visible in the current item's tokens.
use crate::engine::K;
use crate::loop_tokens::{array_len, parse_uint_lit};
use crate::rules::indexed_slice_loop::is_index_open;
use crate::rules::{Kind, Module, Sink, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::UncheckedIndexInProd,
    template: Template::UncheckedIndexInProd,
    name: "unchecked-index-in-prod",
    lint: "unchecked_index_in_prod",
    version: 17,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "unchecked-index-in-prod",
        message: "unchecked indexing can panic in production. Use .get() or .get_mut() and handle absence.",
    }],
};

pub(crate) fn check_at(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some(prev) = i.checked_sub(1) else { return };
    if v.tok(prev).is_some_and(|t| t.in_attr()) || v.is_ident(prev, "impl") {
        return;
    }
    if !index_site(v, i) {
        return;
    }
    let Some(end) = v.closing(i) else { return };
    if end == i + 1 || (end == i + 3 && v.pair(i + 1, b'.', b'.')) {
        return;
    }
    let bound = required_len(v, i + 1, end);
    if bound == Some(0) {
        return;
    }
    if v.punct(prev, b']') {
        if let Some(open) = v.opening(prev) {
            if !index_site(v, open) && (open == 0 || !v.punct(open - 1, b'!'))
                && fits_array(v, open, prev, bound)
            {
                return;
            }
        }
    } else if v.ident(prev).is_some() && !v.tok(prev).is_some_and(|t| t.after_dot() || t.after_colons())
        && locally_bounded(v, prev, end, bound)
    {
        return;
    }
    sink.report(v.span(i, end), 0);
}

fn index_site(v: &View<'_, '_>, i: usize) -> bool {
    let Some(prev) = i.checked_sub(1) else { return false };
    if v.punct(prev, b'}') {
        // An arbitrary closing brace can end the previous statement.
        return v.opening(prev).and_then(|open| open.checked_sub(1))
            .is_some_and(|at| v.match_receiver_end(at).is_some() || v.is_ident(at, "comptime"));
    }
    is_index_open(v, i, 0) || matches!(v.kind(prev), Some(K::Raw | K::Lit | K::P(b'?')))
        || (prev > 0 && v.kind(prev) == Some(K::Int) && v.punct(prev - 1, b'.'))
}

// Minimum length for a constant index or ordered range. Inverted ranges always panic.
fn required_len(v: &View<'_, '_>, start: usize, end: usize) -> Option<u64> {
    let (lo, dots) = if v.kind(start) == Some(K::Int) {
        let n = parse_uint_lit(v.str_at(start))?;
        if start + 1 == end { return n.checked_add(1); }
        (n, start + 1)
    } else {
        (0, start)
    };
    if !v.pair(dots, b'.', b'.') { return None; }
    if dots + 2 == end { return Some(lo); }
    let inclusive = v.punct(dots + 2, b'=');
    let last = if inclusive { dots + 3 } else { dots + 2 };
    if last + 1 != end || v.kind(last) != Some(K::Int) { return None; }
    let hi = parse_uint_lit(v.str_at(last))?.checked_add(if inclusive { 1 } else { 0 })?;
    (lo <= hi).then_some(hi)
}

fn fits_array(v: &View<'_, '_>, open: usize, close: usize, bound: Option<u64>) -> bool {
    let Some(need) = bound else { return false };
    // Generic arguments and closure parameters can introduce extra commas.
    if (open + 1..close).any(|p| matches!(v.kind(p), Some(K::P(b'<' | b'#')))
        || (v.punct(p, b'|') && !v.pair(p, b'|', b'>')))
    {
        return false;
    }
    array_len(v.text, v.toks, v.match_pos, open, close).is_some_and(|n| need <= n)
}

// A colon alone can introduce a field value. Only accept a completed let or
// a direct parameter of a named function, within the same bounded lookback.
fn typed_binding(v: &View<'_, '_>, floor: usize, at: usize, recv: usize) -> bool {
    if !v.punct(at + 1, b':') || v.colons(at + 1) {
        return false;
    }
    let start = if at > 0 && v.is_ident(at - 1, "mut") { at - 1 } else { at };
    if start > 0 && v.is_ident(start - 1, "let") {
        // In the initializer the name still refers to the outer binding.
        return super::func_scan::find_stmt_semi(v, at + 2, recv).is_some();
    }
    let Some(function) = (floor..start).rev().find(|&i| v.is_ident(i, "fn") && v.path_ident(i + 1).is_some())
        else { return false };
    let Some((open, close)) = super::parameter_list(v, function + 2) else { return false };
    if !(open < start && at < close && close < recv) {
        return false;
    }
    let mut direct = false;
    super::capability_shadowed::each_part(v, open + 1, close, |from, _| direct |= from == start);
    direct
}

// Bound the lookback even for huge generated bodies. An intervening use of either
// name may mutate or shadow it, so do not carry a guard past such a use.
fn locally_bounded(v: &View<'_, '_>, recv: usize, end: usize, bound: Option<u64>) -> bool {
    let name = v.str_at(recv);
    let idx = if end == recv + 3 { v.ident(recv + 2) } else { None };
    let mut at = recv;
    let floor = recv.saturating_sub(128);
    while at > floor {
        at -= 1;
        if v.punct(at, b'}') || v.is_ident(at, "fn") { return false; }
        // A raw spelling still names the same binding and may mutate it.
        if v.kind(at) == Some(K::Raw) && v.path_ident(at).is_some_and(|s| s == name || Some(s) == idx) {
            return false;
        }
        if idx.is_some() && v.ident(at) == idx && at >= 2 && v.punct(at - 1, b'[')
            && v.is_ident(at - 2, name) && v.punct(at + 1, b']')
        {
            at -= 2;
        } else if v.punct(at, b'{') && at >= 7 && v.is_ident(at - 5, name)
            && v.punct(at - 4, b'.') && v.punct(at - 2, b'(') && v.punct(at - 1, b')')
        {
            if v.is_ident(at - 3, "is_empty") && v.punct(at - 6, b'!')
                // Nonempty strings need not have a UTF-8 boundary at byte one.
                && v.is_ident(at - 7, "if") && bound == Some(1) && end == recv + 3
            {
                return true;
            }
            if v.is_ident(at - 3, "len") && idx.is_some() {
                let less = at >= 8 && matches!(v.ident(at - 8), Some("if" | "while"))
                    && v.ident(at - 7) == idx && v.punct(at - 6, b'<');
                let range = at >= 11 && v.is_ident(at - 11, "for") && v.ident(at - 10) == idx
                    && v.is_ident(at - 9, "in") && v.str_at(at - 8) == "0" && v.pair(at - 7, b'.', b'.');
                return less || range;
            }
        } else if idx.is_some() && v.ident(at) == idx {
            if !typed_binding(v, floor, at, recv) { return false; }
            let mut ty = at + 2;
            if v.colons(ty) { ty += 2; }
            while ty < recv && v.path_ident(ty).is_some() && v.colons(ty + 1) {
                ty += 3;
            }
            return ty < recv && v.is_ident(ty, "BrandedIdx");
        } else if v.is_ident(at, name) {
            let typed = v.punct(at + 1, b':');
            if typed && !typed_binding(v, floor, at, recv) { return false; }
            let binding = if at > 0 && v.is_ident(at - 1, "mut") { at - 1 } else { at };
            let local = binding > 0 && v.is_ident(binding - 1, "let");
            // The receiver parameter can follow the branded index parameter.
            // A local rebinding must still invalidate earlier guards.
            if idx.is_some() && typed && !local { continue; }
            if bound.is_none() { return false; }
            let mut open = at + 2;
            if typed && v.punct(open, b'&') {
                open += 1;
                if v.kind(open) == Some(K::Life) { open += 1; }
                if v.is_ident(open, "mut") { open += 1; }
            }
            if !typed && !(local && v.punct(at + 1, b'=')) {
                return false;
            }
            if !v.punct(open, b'[') { return false; }
            let Some(close) = v.closing(open) else { return false };
            if !typed && !v.punct(close + 1, b';') { return false; }
            if typed && !(close >= open + 4 && v.punct(close - 2, b';')) { return false; }
            return close < recv && fits_array(v, open, close, bound);
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found};

    #[test]
    fn requires_evidence_for_the_exact_index_and_receiver() {
        let rule = Rule::UncheckedIndexInProd;
        let scope = FILE.in_blaze_edition();
        for src in [
            "fn f(i: usize, col: Col) { col[i] }",
            "comptime fn f() -> type { x.match { Some(a) => a[i], None => T } }",
            "fn f() { x.match { Some(a) => a, None => b }[i] }",
            "fn f() { comptime { make() }[i] }",
            "fn f() { [x |> f()][1] }",
            "fn f(xs: &[u8]) { xs[0] }",
            "fn f() { if i < xs.len() { ys[i] } }",
            "fn f() { if i < xs.len() { xs.clear(); xs[i] } }",
            "fn f() { if i < xs.len() { let xs: &[u8] = &[]; xs[i] } }",
            "fn f() { if i < xs.len() { let i: usize = 7; xs[i] } }",
            "fn f(xs: &[u8]) { let s = S { xs: [0; 4], y: xs[2] }; }",
            "fn f(xs: &[u8]) { let s = S { x: 0, xs: [0; 4], y: xs[2] }; }",
            "fn f(xs: &[u8]) { let xs: [u8; 4] = [xs[2]; 4]; }",
            "fn f() { if i < xs.len() { r#xs.clear(); xs[i] } }",
            "fn f(s: &str) { if !s.is_empty() { s[..1] } }",
            "fn f() { if i < xs.len() { xs[i + 1] } }",
            "fn f() { xs[a..b] }",
            "fn f() { xs()?[i] }",
            "fn f() { let a = [1,2][..0]; a[1] }",
            "fn f() { [f::<A,B>()][1] }",
            "fn f() { [1, 2][2] }",
            "fn f() { [0; 3][2..1] }",
        ] {
            assert_eq!(found(rule, src, scope).len(), 1, "{src}");
            assert!(found(rule, src, FILE).is_empty());
        }
        for src in [
            "fn f() { x.match { Some(a) => a |> get(i), None => None } }",
            "fn f() { [x |> f(), y][1] }",
            "fn f(a: &[u8; 4]) { a[1..=3] }",
            "fn f<T>(x: (T, T), mut a: [u8; 4]) { a[3] }",
            "fn f() { let a: [u8; 4] = make(); a[3] }",
            "fn f(a: &[u8]) { if !a.is_empty() { a[0] } }",
            "fn f() { let a = [3, 4]; a[1] }",
            "fn f() { let mut a = [3, 4]; a[1] = 0; }",
            "fn f(a: [u8; 4]) { match a { [x, ..] => x } }",
            "fn f() { let x = [1, 2, 3]; quote!(xs[i]); }",
            "fn f() { [0; 4][..4] }",
            "fn f() { if i < xs.len() { xs[i] } }",
            "fn f() { if i < xs.len() { xs[i] + xs[i] } }",
            "fn f() { for i in 0..xs.len() { xs[i] } }",
            "fn f(i: BrandedIdx<'_>) { col[i] }",
            "fn f(col: Col, i: BrandedIdx<'_>) { col[i] }",
            "fn f(i: BrandedIdx<'_>, col: Col) { col[i] }",
            "fn f(i: blaze_own::indexed_soa::BrandedIdx<'_>) { col[i] }",
            "fn f(xs: &[u8]) { let [a, b] = xs else { return }; xs[..] }",
            "#[test] fn f() { xs[i] }",
            "#[expect(blaze::unchecked_index_in_prod, reason = \"invariant\")] fn f() { xs[i] }",
        ] {
            assert!(found(rule, src, scope).is_empty(), "{src}");
        }
    }
}
