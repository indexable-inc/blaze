//! A budget exit must not turn an incomplete search into a successful negative answer.

use blaze_own::cap::Vec;

use super::func_scan::{find_enclosing_block_close, is_for_loop_start};
use super::scope_track::is_locally_allowed;
use super::{Kind, Module, Sink, View, closure_end, find_fn_parts, find_loop_body_open, nested_item_end, path_end};
use crate::engine::K;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::FailOpenBudgetBreak,
    template: Template::FailOpenBudgetBreak,
    name: "fail-open-budget-break",
    lint: "fail_open_budget_break",
    version: 1,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "fail-open-break",
        message: "budget cap `break` fails open into `Ok(false)`/`Ok(())`: return an explicit `Err(..)` limit error instead",
    }],
};

struct Loop {
    keyword: usize,
    open: usize,
    close: usize,
    guard_end: usize,
    fails_open: Option<bool>,
}

pub(crate) fn check_fn(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, at: usize) {
    let Some((_, params_end, body, end)) = find_fn_parts(v, at) else { return };
    let Some(arrow) = (params_end + 1..body).find(|&i| v.pair(i, b'-', b'>')) else { return };
    let Some((name, _)) = path_end(v, arrow + 2) else { return };
    if !v.is_ident(name, "Result") {
        return;
    }

    // A guard applies only to loops already open at its start. Keep the outermost
    // qualifying guard so that nested checks cannot report a break twice.
    let mut i = body + 1;
    with alloc = sink.alloc {
        let mut loops: Vec<Loop> = Vec::new();
        while i < end {
            if let Some(last) = skip(v, i, end) {
                i = last + 1;
                continue;
            }
            while loops.last().is_some_and(|frame| frame.close <= i) {
                let _ = loops.pop();
            }
            if (matches!(v.ident(i), Some("while" | "loop")) || is_for_loop_start(v, i))
                && let Some(open) = find_loop_body_open(v, i + 1)
                && let Some(close) = v.closing(open)
                && close < end
            {
                loops.push(Loop { keyword: i, open, close, guard_end: 0, fails_open: None });
            } else if v.is_ident(i, "if") && !loops.is_empty()
                && let Some(open) = budget_body(v, i + 1)
                && let Some(close) = v.closing(open)
                && clean_guard(v, open + 1, close)
            {
                for frame in loops.iter_mut() {
                    if frame.open < i && frame.guard_end <= i {
                        frame.guard_end = close;
                    }
                }
            } else if v.is_ident(i, "break")
                && let Some(frame) = target(v, i, loops.as_mut_slice())
                && frame.guard_end > i
                && frame.reaches_success(v, end)
                && !is_locally_allowed(v, i, RULE.lint)
            {
                sink.report(v.span(i, i), 0);
            }
            i += 1;
        }
        loops.free();
    }
}

impl Loop {
    fn reaches_success(&mut self, v: &View<'_, '_>, fn_end: usize) -> bool {
        let (keyword, close) = (self.keyword, self.close);
        *self.fails_open.get_or_insert_with(|| fails_open(v, keyword, close, fn_end))
    }
}

fn skip(v: &View<'_, '_>, i: usize, end: usize) -> Option<usize> {
    if v.tok(i)?.in_attr() {
        return Some(i);
    }
    if v.punct(i, b'|') {
        return closure_end(v, i, end);
    }
    if v.punct(i, b'!') {
        return super::macro_input_end(v, i);
    }
    if v.is_ident(i, "async") {
        let open = if v.is_ident(i + 1, "move") { i + 2 } else { i + 1 };
        if v.punct(open, b'{') {
            return v.closing(open);
        }
    }
    nested_item_end(v, i)
}

fn target<'a>(v: &View<'_, '_>, i: usize, loops: &'a mut [Loop]) -> Option<&'a mut Loop> {
    let labeled = v.kind(i + 1) == Some(K::Life);
    let next = if labeled { i + 2 } else { i + 1 };
    if !v.punct(next, b';') && !v.punct(next, b'}') {
        return None;
    }
    if !labeled {
        return loops.last_mut();
    }
    loops.iter_mut().rev().find(|frame| {
        let k = frame.keyword;
        k >= 2 && v.punct(k - 1, b':') && v.str_at(k - 2) == v.str_at(i + 1)
    })
}

fn error_exit(v: &View<'_, '_>, i: usize) -> bool {
    (v.is_ident(i, "Err") && v.punct(i + 1, b'('))
        || (matches!(v.ident(i), Some("bail" | "ensure" | "panic" | "unreachable")) && v.punct(i + 1, b'!'))
}

fn clean_guard(v: &View<'_, '_>, mut i: usize, end: usize) -> bool {
    while i < end {
        if let Some(last) = skip(v, i, end) {
            i = last + 1;
            continue;
        }
        if error_exit(v, i) || v.is_ident(i, "return") || v.punct(i, b'?') {
            return false;
        }
        i += 1;
    }
    true
}

fn fails_open(v: &View<'_, '_>, keyword: usize, close: usize, fn_end: usize) -> bool {
    let Some(end) = find_enclosing_block_close(v, keyword) else { return false };
    let mut i = close + 1;
    while i < end {
        if let Some(last) = skip(v, i, end) {
            i = last + 1;
            continue;
        }
        // A post-loop validation can propagate the limit without spelling Err.
        if error_exit(v, i) || v.punct(i, b'?') || matches!(v.ident(i), Some("break" | "continue")) {
            return false;
        }
        if v.is_ident(i, "return") && !(v.is_ident(i + 1, "Ok") && v.punct(i + 2, b'(')) {
            return false;
        }
        if v.is_ident(i, "Ok") && v.punct(i + 1, b'(') {
            let after = if v.is_ident(i + 2, "false") {
                i + 3
            } else if v.punct(i + 2, b'(') && v.punct(i + 3, b')') {
                i + 4
            } else if v.is_ident(i - 1, "return") {
                return false;
            } else {
                i += 1;
                continue;
            };
            // A block used as an initializer can produce Ok without returning it.
            let tail = end == fn_end && after + 1 == end && matches!(v.kind(i - 1), Some(K::P(b';' | b'}') | K::Hole));
            let returned = v.is_ident(i - 1, "return") && (v.punct(after + 1, b';') || v.punct(after + 1, b'}'));
            if v.punct(after, b')') && (tail || returned) {
                return tail || find_enclosing_block_close(v, i) == Some(end);
            }
        }
        i += 1;
    }
    false
}

/// Accept only a complete two-operand comparison, never part of an if-let,
/// arithmetic expression or composite condition.
fn budget_body(v: &View<'_, '_>, start: usize) -> Option<usize> {
    let parens = v.punct(start, b'(');
    let start = if parens { start + 1 } else { start };
    let op = start + 1;
    let eq = v.pair(op, b'=', b'=');
    let le = v.pair(op, b'<', b'=');
    let ge = v.pair(op, b'>', b'=');
    let right = if eq || le || ge {
        op + 2
    } else if v.punct(op, b'<') || v.punct(op, b'>') {
        op + 1
    } else {
        return None;
    };
    let open = if parens {
        if !v.punct(right + 1, b')') {
            return None;
        }
        right + 2
    } else {
        right + 1
    };
    if !v.punct(open, b'{') {
        return None;
    }
    if (eq || le) && v.str_at(right) == "0" {
        return countdown(v.ident(start)?).then_some(open);
    }
    if (eq || ge) && v.str_at(start) == "0" {
        return countdown(v.ident(right)?).then_some(open);
    }
    let left = v.ident(start)?;
    let rhs = v.ident(right)?;
    ((counter(left) && cap(rhs) && (eq || v.punct(op, b'>')))
        || (cap(left) && counter(rhs) && (eq || v.punct(op, b'<')))).then_some(open)
}

fn countdown(name: &str) -> bool {
    matches!(name, "fuel" | "budget" | "remaining" | "steps_left")
        || ["_fuel", "_budget", "_remaining", "_steps_left"].iter().any(|suffix| name.ends_with(*suffix))
}

fn counter(name: &str) -> bool {
    countdown(name)
        || matches!(name, "steps" | "step" | "depth" | "count" | "iters" | "iter_count" | "hops"
            | "rounds" | "turns" | "nodes" | "visited")
        || ["_steps", "_depth", "_count", "_iters", "_hops", "_nodes"].iter().any(|suffix| name.ends_with(*suffix))
}

fn cap(name: &str) -> bool {
    name.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
        && name.split('_').any(|word| matches!(word, "MAX" | "LIMIT" | "CAP" | "BUDGET" | "DEPTH" | "STEPS" | "FUEL"))
}

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found, none};

    const R: Rule = Rule::FailOpenBudgetBreak;

    #[test]
    fn caps_and_countdowns_report_only_the_break_keyword() {
        for src in [
            "fn f() -> Result<bool, E> { loop { if steps >= MAX_STEPS { break; } } Ok(false) }",
            "fn f() -> core::result::Result<(), E> { for x in xs { if LIMIT < count { break } } return Ok(()); }",
            "fn f() -> Result<()> { while running { if foo_depth > DEPTH_CAP { break; } } Ok(()) }",
            "fn f() -> Result<()> { 'outer: loop { if fuel == 0 { break 'outer; } } Ok(()) }",
            "fn f() -> Result<()> { loop { if 0 >= work_remaining { break; } } Ok(()) }",
            "fn f() -> Result<()> { loop { if steps_left <= 0 { break; } } Ok(()) }",
            "fn f() -> Result<()> { loop { if (steps_left <= 0) { break; } } Ok(()) }",
            "fn f() -> Result<()> { loop { if 0 == work_budget { break; } } Ok(()) }",
            "fn f() -> Result<()> { 'a: loop { loop { if MAX_STEPS <= steps { break 'a; } } } Ok(()) }",
            "fn f() -> Result<()> { if on { loop { if hops == MAX_HOPS { break; } } return Ok(()); } Err(E) }",
            "fn f() -> Result<()> { loop { if fuel == 0 { break; } } let g = || { Err(E) }; Ok(()) }",
            "fn f() -> Result<()> { loop { if fuel == 0 { break; } } fn g() -> Result<()> { Err(E) } Ok(()) }",
        ] {
            assert!(found(R, src, FILE) == [("fail-open-break", "break")], "{src}");
        }
    }

    #[test]
    fn skips_limits_with_explicit_errors_and_non_budget_exits() {
        none(R, &[
            "fn f() -> Result<()> { loop { if steps >= MAX_STEPS { return Err(LimitError); } } Ok(()) }",
            "fn f() -> Result<bool> { loop { if steps >= MAX_STEPS { hit = true; break; } } if hit { return Err(LimitError); } Ok(false) }",
            "fn f() -> Result<()> { loop { if depth > LIMIT { break; } } if hit { bail!(limit); } Ok(()) }",
            "fn f() -> Result<bool> { loop { if steps >= MAX_STEPS { break; } } Ok(true) }",
            "fn f() -> Result<()> { loop { if i >= items.len() { break; } } Ok(()) }",
            "fn f() -> bool { while ok { if steps >= MAX_STEPS { break; } } false }",
            "fn f() -> Result<()> { loop { if steps >= MAX_STEPS { break Err(LimitError); } } Ok(()) }",
            "fn f() -> Result<()> { loop { if depth > MAX_DEPTH { check()?; break; } } Ok(()) }",
            "fn f() -> Result<()> { loop { if let Some(steps) = n { break; } } Ok(()) }",
            "fn f() -> Result<()> { loop { if count == 0 { break; } } Ok(()) }",
            "fn f() -> Result<()> { loop { if fuel >= 0 { break; } } Ok(()) }",
            "fn f() -> Result<()> { loop { if count > SIZE { break; } } Ok(()) }",
            "fn f() -> Result<()> { loop { if steps < MAX_STEPS { break; } } Ok(()) }",
            "fn f() -> Result<()> { loop { if LIMIT >= depth { break; } } Ok(()) }",
            "fn f() -> Result<()> { loop { if count == ESCAPE { break; } } Ok(()) }",
            "fn f() -> Result<()> { loop { if fuel == 0 { break; } } validate_budget()?; Ok(()) }",
            "fn f() -> Result<()> { loop { if fuel == 0 { break; } } ensure!(fuel > 0, Limit); Ok(()) }",
            "fn f() -> Result<()> { let r = { loop { if fuel == 0 { break; } } Ok(()) }; Err(E) }",
            "fn f() -> Result<()> { quote! { loop { if fuel == 0 { break; } } } Ok(()) }",
            "quote! { fn f() -> Result<()> { loop { if fuel == 0 { break; } } Ok(()) } }",
            "fn f() -> Result<()> { loop { if fuel == 0 { break; } } if complete { return Ok(()); } Err(E) }",
            "fn f() -> Result<()> { loop { if depth > LIMIT { loop { break; } } } Ok(()) }",
            "fn f() -> Result<()> { loop { loop { if depth > LIMIT { break; } } } Ok(()) }",
            "fn f() -> Result<()> { loop { if fuel == 0 { break; } } let g = || { return Ok(()); }; Err(E) }",
            "fn f() -> Result<()> { let g = move || { loop { if fuel == 0 { break; } } Ok(()) }; Ok(()) }",
            "fn f() -> Result<()> { loop { if fuel == 0 { break; } } let _ = Ok(false); Err(E) }",
        ]);
    }
}
