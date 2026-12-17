//! A budget exit must not turn an incomplete search into a successful negative answer.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, cap::Vec};

use super::func_scan::is_for_loop_start;
use super::scope_track::is_locally_allowed;
use super::{Kind, Module, Sink, View, closure_end, find_fn_parts, find_loop_body_open, nested_item_end, path_end};
use crate::engine::K;
use crate::{LintError, Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::FailOpenBudgetBreak,
    template: Template::FailOpenBudgetBreak,
    name: "fail-open-budget-break",
    lint: "fail_open_budget_break",
    version: 25,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "fail-open-break",
        message: "budget cap `break` fails open into `Ok(false)`/`Ok(())`: return an explicit `Err(..)` limit error instead",
    }],
};

// Each closed loop joins one pending list. Splice lists in constant time at
// control-flow joins, then visit their members once at the success site.
struct Loop {
    open: usize,
    next: Option<usize>,
    success: bool,
    returned: bool,
}

#[derive(Default)]
struct Pending(Option<(usize, usize)>);

impl Pending {
    fn append(&mut self, loops: &mut [Loop], other: Pending) {
        if let Some((first, last)) = other.0 {
            if let Some((_, tail)) = &mut self.0 {
                loops[*tail].next = Some(first);
                *tail = last;
            } else {
                self.0 = Some((first, last));
            }
        }
    }
}

#[derive(Default)]
struct Block<'u> {
    guard: usize,
    entry_guard: usize,
    target: Option<usize>,
    own_loop: Option<usize>,
    label: Option<(&'u str, Option<usize>)>,
    pending: Pending,
    alternatives: Pending,
    validated: bool,
    else_arm: bool,
    match_arm: bool,
}

impl Block<'_> {
    fn validate(&mut self) {
        self.pending = Pending::default();
        self.validated = true;
    }
}

pub(crate) fn check_fn(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, at: usize) -> Result<(), LintError> {
    let Some((_, params_end, body, end)) = find_fn_parts(v, at) else { return Ok(()) };
    let Some(arrow) = (params_end + 1..body).find(|&i| v.pair(i, b'-', b'>')) else { return Ok(()) };
    let Some((name, _)) = path_end(v, arrow + 2) else { return Ok(()) };
    if !v.is_ident(name, "Result") {
        return Ok(());
    }

    with alloc = sink.alloc {
        let mut scan = Scan {
            loops: Vec::new(), blocks: Vec::new(), headers: Map::new(), labels: Map::new(), breaks: Vec::new(),
        };
        let result = scan.check(v, sink, body, end);
        scan.breaks.free();
        scan.labels.free();
        scan.headers.free();
        scan.blocks.free();
        scan.loops.free();
        result
    }
}

struct Scan<'a> {
    loops: Vec<Loop>,
    blocks: Vec<Block<'a>>,
    headers: Map<usize, usize>,
    labels: Map<&'a str, usize>,
    breaks: Vec<(usize, usize)>,
}

impl<'a> Scan<'a> {
    fn check(
        &mut self, v: &View<'a, '_>, sink: &mut Sink<'_, '_>, body: usize, end: usize,
    ) -> Result<(), LintError> using alloc: Alloc<'_> {
        let Self { loops, blocks, headers, labels, breaks } = self;
        blocks.try_push(Block::default())?;
        let mut guard_open = None;
        let mut else_open = None;
        let mut i = body + 1;
        while i < end {
            if let Some(last) = skip(v, i, end) {
                i = last + 1;
                continue;
            }
            let Some(block) = blocks.last_mut() else { break };
            if matches!(v.ident(i), Some("while" | "loop")) || is_for_loop_start(v, i) {
                if let Some(open) = find_loop_body_open(v, i + 1).filter(|&open| open < end) {
                    let _previous = headers.try_insert(open, i)?;
                }
            } else if v.is_ident(i, "if") {
                guard_open = budget_body(v, i + 1);
            } else if v.is_ident(i, "else") {
                else_open = if v.is_ident(i + 1, "if") { find_loop_body_open(v, i + 2) } else { Some(i + 1) };
            } else if v.punct(i, b'{') {
                let guard = if guard_open == Some(i) { i } else { block.guard };
                let mut child = Block {
                    guard,
                    entry_guard: guard,
                    target: block.target,
                    else_arm: else_open == Some(i),
                    ..Block::default()
                };
                let keyword = headers.remove(&i).unwrap_or(i);
                child.match_arm = keyword >= 2 && v.pair(keyword - 2, b'=', b'>');
                let labeled = keyword >= 3 && v.punct(keyword - 1, b':') && v.kind(keyword - 2) == Some(K::Life);
                if keyword != i {
                    let Some(close) = v.closing(i).filter(|&close| close < end) else { break };
                    let before = if labeled { keyword - 3 } else { keyword - 1 };
                    let returned = (close + 1 == end && matches!(v.kind(before), Some(K::P(b'{' | b'}' | b';') | K::Hole)))
                        || (v.is_ident(before, "return") && matches!(v.kind(close + 1), Some(K::P(b';' | b'}'))));
                    child.own_loop = Some(loops.len());
                    child.target = child.own_loop;
                    loops.try_push(Loop { open: i, next: None, success: false, returned })?;
                }
                if labeled {
                    let label = v.str_at(keyword - 2);
                    child.label = Some((label, labels.try_insert(label, blocks.len())?));
                }
                blocks.try_push(child)?;
            } else if v.punct(i, b'}') {
                let Some(mut closed) = blocks.pop() else { break };
                let Some(parent) = blocks.last_mut() else { break };
                if let Some((label, previous)) = closed.label {
                    if let Some(target) = previous {
                        let _previous = labels.try_insert(label, target)?;
                    } else {
                        let _removed = labels.remove(label);
                    }
                }
                if closed.validated {
                    parent.validate();
                    // An unconditional statement block runs on the path to a
                    // following break. A conditional sibling need not run.
                    if closed.guard == 0 && closed.label.is_none() && closed.own_loop.is_none() {
                        if let Some(open) = v.opening(i) {
                            if open > 0 && matches!(v.kind(open - 1), Some(K::P(b'{' | b';') | K::Hole)) {
                                parent.guard = 0;
                            }
                        }
                    }
                }
                let outgoing = if let Some(index) = closed.own_loop {
                    // Ordinary blocks fall through. A nested loop's break
                    // only reaches its parent loop, not the parent's suffix.
                    Pending(Some((index, index)))
                } else {
                    closed.pending.append(loops.as_mut_slice(), closed.alternatives);
                    closed.pending
                };
                if closed.match_arm || v.is_ident(i + 1, "else") {
                    // A validation in a sibling cannot run after this branch.
                    parent.alternatives.append(loops.as_mut_slice(), outgoing);
                } else {
                    if closed.else_arm {
                        parent.pending.append(loops.as_mut_slice(), core::mem::take(&mut parent.alternatives));
                    }
                    parent.pending.append(loops.as_mut_slice(), outgoing);
                }
            } else if v.pair(i, b'=', b'>') {
                // A preceding arm (including an Err pattern) does not guard this one.
                block.guard = block.entry_guard;
            } else if v.is_ident(i, "break") {
                let labeled = v.kind(i + 1) == Some(K::Life);
                let guard = block.guard;
                let nearest = block.target;
                block.pending = Pending::default();
                block.guard = 0;
                let target = if labeled {
                    labels.get(v.str_at(i + 1)).and_then(|&k| blocks[k].own_loop)
                } else {
                    nearest
                };
                if let Some(index) = target.filter(|&k| loops[k].open < guard) {
                    let next = i + 1 + usize::from(labeled);
                    if matches!(v.kind(next), Some(K::P(b';' | b'}' | b',' | b')' | b']'))) {
                        breaks.try_push((i, index))?;
                    } else if loops[index].returned && success_end(v, next).is_some_and(|after| {
                        matches!(v.kind(after), Some(K::P(b';' | b'}' | b',')))
                    }) {
                        loops[index].success = true;
                        breaks.try_push((i, index))?;
                    }
                }
            } else if v.is_ident(i, "continue") {
                block.pending = Pending::default();
                block.guard = 0;
            } else if v.is_ident(i, "return") || v.is_ident(i, "Ok") {
                let explicit = v.is_ident(i, "return");
                let ok = i + usize::from(explicit);
                let success = success_end(v, ok).is_some_and(|after| {
                    if explicit {
                        matches!(v.kind(after), Some(K::P(b';' | b'}')))
                    } else {
                        after == end && matches!(v.kind(i - 1), Some(K::P(b';' | b'}') | K::Hole))
                    }
                });
                if success {
                    let mut next = block.pending.0.take().map(|(first, _)| first);
                    while let Some(index) = next {
                        loops[index].success = true;
                        next = loops[index].next;
                    }
                } else if explicit && !v.is_ident(ok, "Ok") {
                    block.validate();
                }
                if explicit {
                    block.guard = 0;
                    block.pending = Pending::default();
                }
            } else if error_exit(v, i) || v.punct(i, b'?') {
                // A nested validation may reject an earlier loop's result. It
                // cannot protect a later break on a sibling path in the guard.
                block.validate();
                block.guard = 0;
            }
            i += 1;
        }
        for &(site, index) in breaks.iter() {
            if loops[index].success && !is_locally_allowed(v, site, RULE.lint) {
                sink.report(v.span(site, site), 0);
            }
        }
        Ok(())
    }
}

fn success_end(v: &View<'_, '_>, i: usize) -> Option<usize> {
    if !v.is_ident(i, "Ok") || !v.punct(i + 1, b'(') {
        return None;
    }
    let after = if v.is_ident(i + 2, "false") {
        i + 3
    } else if v.punct(i + 2, b'(') && v.punct(i + 3, b')') {
        i + 4
    } else {
        return None;
    };
    let close = after + usize::from(v.punct(after, b','));
    v.punct(close, b')').then_some(close + 1)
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
    if matches!(v.ident(i), Some("async" | "const" | "comptime")) {
        let open = if v.is_ident(i + 1, "move") { i + 2 } else { i + 1 };
        if v.punct(open, b'{') {
            return v.closing(open);
        }
    }
    nested_item_end(v, i)
}

fn error_exit(v: &View<'_, '_>, i: usize) -> bool {
    (v.is_ident(i, "Err") && v.punct(i + 1, b'('))
        || (matches!(v.ident(i), Some("bail" | "ensure" | "panic" | "unreachable")) && v.punct(i + 1, b'!'))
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
            "fn f() -> Result<()> { loop { if fuel == 0 { break; } } comptime { check()?; } Ok(()) }",
            "fn f() -> Result<()> { loop { if fuel == 0 { break; } } fn g() -> Result<()> { Err(E) } Ok(()) }",
        ] {
            assert!(found(R, src, FILE) == [("fail-open-break", "break")], "{src}");
        }
    }

    #[test]
    fn independent_exit_paths_and_returned_loop_values() {
        for src in [
            "fn f() -> Result<()> { loop { if fuel == 0 { if bad { return Err(E); } break; } } Ok(()) }",
            "fn f() -> Result<()> { if running { loop { if fuel == 0 { break; } } } Ok(()) }",
            "fn f() -> Result<()> { loop { if fuel == 0 { match x { Err(e) => return Err(e), Ok(x) => break, } } } Ok(()) }",
            "fn f() -> Result<()> { loop { if fuel == 0 { if retry { continue; } break; } } loop { break; } Ok(()) }",
            "fn f() -> Result<bool> { loop { if fuel == 0 { break Ok(false); } } }",
            "fn f() -> Result<()> { return 'a: loop { if fuel == 0 { break 'a Ok(()); } }; }",
            "fn f() -> Result<()> { 'a: loop { if fuel == 0 { 'a: { break 'a; } break 'a; } } Ok(()) }",
        ] {
            assert!(found(R, src, FILE) == [("fail-open-break", "break")], "{src}");
        }
        none(R, &[
            "fn f() -> Result<()> { let r = loop { if fuel == 0 { break Ok(()); } }; Err(E) }",
            "fn f() -> Result<()> { 'a: loop { if fuel == 0 { 'a: { break 'a; } } } Ok(()) }",
            "fn f() -> Result<()> { loop { if fuel == 0 { continue; break; } } Ok(()) }",
        ]);
    }

    #[test]
    fn validation_cannot_cross_to_a_sibling_branch() {
        for src in [
            "fn f() -> Result<()> { if running { loop { if fuel == 0 { break; } } } else { return Err(E); } Ok(()) }",
            "fn f() -> Result<()> { if running { loop { if fuel == 0 { break; } } } else if retry { validate()?; } else { return Err(E); } Ok(()) }",
            "fn f() -> Result<()> { if done { return Err(E); } else { loop { if fuel == 0 { break; } } } Ok(()) }",
            "fn f() -> Result<()> { match r { Ok(x) => { loop { if fuel == 0 { break; } } } Err(e) => return Err(e), } Ok(()) }",
        ] {
            assert!(found(R, src, FILE) == [("fail-open-break", "break")], "{src}");
        }
        none(R, &[
            "fn f() -> Result<()> { if running { loop { if fuel == 0 { break; } } } else { return Err(E); } validate()?; Ok(()) }",
            "fn f() -> Result<()> { loop { if fuel == 0 { break; } } if done { log(); } else { return Err(E); } Ok(()) }",
        ]);
    }

    #[test]
    fn sibling_loops_share_the_suffix_but_not_prior_validation() {
        let src = "fn f() -> Result<()> {
            loop { if fuel == 0 { break; } }
            validate()?;
            loop { if depth >= MAX_DEPTH { break; } }
            loop { if remaining == 0 { break; } }
            Ok(())
        }";
        assert_eq!(found(R, src, FILE), [("fail-open-break", "break"), ("fail-open-break", "break")]);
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
            "fn f() -> Result<()> { loop { if depth > MAX_DEPTH { { check()?; } break; } } Ok(()) }",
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
            "fn f() -> Result<()> { comptime { loop { if fuel == 0 { break; } } } Ok(()) }",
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
