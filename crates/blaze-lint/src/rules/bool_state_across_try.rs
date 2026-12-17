//! Pair literal writes to the same field in the same block. A nested block can
//! propagate an error out of the method, but cannot supply its parent's reset.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, AllocFailure, cap::Vec};

use super::{Kind, Module, Sink, View, closure_end, find_fn_parts, nested_item_end, scope_track::is_locally_allowed};
use crate::engine::K;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::BoolStateAcrossTry,
    template: Template::BoolStateAcrossTry,
    name: "bool-state-across-try",
    lint: "bool_state_across_try",
    version: 3,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "bool-across-try",
        message: "mutates a boolean state field across `?` and only resets it afterward: \
                  guard with a RAII rollback or reset before propagating errors",
    }],
};

fn assigned_field<'u>(v: &View<'u, '_>, i: usize) -> Option<&'u str> {
    if !v.is_ident(i, "self") || !v.punct(i + 1, b'.') || !v.punct(i + 3, b'=') || v.punct(i + 4, b'=') {
        return None;
    }
    if v.kind(i + 2) == Some(K::Int) {
        return Some(v.str_at(i + 2));
    }
    v.path_ident(i + 2)
}

fn literal_value(v: &View<'_, '_>, at: usize, end: usize) -> Option<(bool, usize)> {
    let last = if v.punct(at, b'(') { v.closing(at)? } else { at };
    if last > end || (last != end && !matches!(v.kind(last + 1), Some(K::P(b';' | b'}')))) {
        return None;
    }
    let mut literal = at;
    let mut close = last;
    while literal < close && v.punct(literal, b'(') && v.closing(literal) == Some(close) {
        literal += 1;
        close -= 1;
    }
    let value = v.is_ident(literal, "true");
    (literal == close && (value || v.is_ident(literal, "false"))).then_some((value, last))
}

// Number of distinct propagation sites guarded by a particular reset. Counting
// per field lets one error handler restore several flags without hiding other
// unguarded sites or rescanning the statements between each pair of writes.
#[derive(Default)]
struct Guard {
    counts: [usize; 2],
    site: usize,
    handler: usize,
    value: Option<bool>,
}

type Guards<'u> = Map<&'u str, Guard>;

impl Guard {
    fn observe(&mut self, site: usize, handler: usize, value: Option<bool>, unconditional: bool) {
        if self.site != site {
            self.site = site;
            self.handler = handler;
            self.value = None;
        }
        if self.handler != handler || value == self.value {
            return;
        }
        if let Some(old) = self.value.take() {
            self.counts[usize::from(old)] -= 1;
        }
        if let Some(reset) = value.filter(|_| unconditional) {
            self.value = Some(reset);
            self.counts[usize::from(reset)] += 1;
        }
    }
}

fn async_end(v: &View<'_, '_>, j: usize) -> Option<usize> {
    if !v.punct(j, b'{') || j == 0 {
        return None;
    }
    let keyword = j - 1 - usize::from(j >= 2 && v.is_ident(j - 1, "move"));
    v.closing(j).filter(|_| v.is_ident(keyword, "async"))
}

// Handlers are visited in reverse call order, but each body in source order.
// Credit only direct resets that cannot be bypassed by an earlier exit. A
// later write in the same handler can invalidate that credit, even in a branch.
fn count_handler<'u>(v: &View<'u, '_>, pipe: usize, limit: usize, site: usize, guards: &mut Guards<'u>)
    -> Result<(), AllocFailure> using alloc: Alloc<'_>
{
    let Some(end) = closure_end(v, pipe, limit) else { return Ok(()) };
    let mut j = pipe + 1;
    while j < end && !v.punct(j, b'|') {
        j = v.closing(j).unwrap_or(j) + 1;
    }
    j += 1;
    if v.pair(j, b'-', b'>') {
        let Some(open) = v.opening(end) else { return Ok(()) };
        j = open;
    }
    if v.punct(j, b'{') {
        j += 1;
    }
    let start = j;
    let mut depth = 0usize;
    let mut may_exit = false;
    while j <= end {
        if let Some(last) = super::macro_input_end(v, j)
            .or_else(|| nested_item_end(v, j))
            .or_else(|| closure_end(v, j, end + 1))
            .or_else(|| async_end(v, j))
        {
            j = last + 1;
            continue;
        }
        if v.closing(j).is_some() {
            depth += 1;
        } else if v.opening(j).is_some() {
            depth = depth.saturating_sub(1);
        } else if v.is_ident(j, "return") || v.punct(j, b'?') {
            may_exit = true;
        } else if let Some(field) = assigned_field(v, j) {
            let guard = guards.try_get_or_insert_with(field, |_| (field, Guard::default()))?;
            let value = literal_value(v, j + 4, end).map(|(value, _)| value);
            let direct = j == start || matches!(v.kind(j - 1), Some(K::P(b';' | b'}') | K::Hole));
            guard.observe(site, pipe, value, !may_exit && depth == 0 && direct);
        }
        j += 1;
    }
    Ok(())
}

fn count_guards<'u>(v: &View<'u, '_>, mut at: usize, site: usize, guards: &mut Guards<'u>)
    -> Result<(), AllocFailure> using alloc: Alloc<'_>
{
    // Follow error handlers through calls that preserve an error. Stop at
    // any unrelated call, even if another argument has a matching reset.
    while at > 0 && v.punct(at - 1, b')') {
        let Some(open) = v.opening(at - 1) else { break };
        if open > 0 && matches!(v.kind(open - 1), Some(K::P(b'=' | b';' | b'{' | b'(' | b','))) {
            at -= 1;
            continue;
        }
        if open >= 2 && v.punct(open - 2, b'.') && matches!(v.ident(open - 1), Some("map" | "inspect" | "as_ref" | "as_mut")) {
            at = open - 2;
            continue;
        }
        if open < 2 || !matches!(v.ident(open - 1), Some("map_err" | "inspect_err" | "or_else")) {
            break;
        }
        let Some((operator, pipe)) = super::lossy_map_err::handler_start(v, open - 1) else { break };
        count_handler(v, pipe, at - 1, site, guards)?;
        at = operator;
    }
    Ok(())
}

struct Write {
    at: usize,
    last: usize,
    value: bool,
    unguarded: usize,
    previous: Option<usize>,
    report: bool,
}

pub(crate) fn check_fn(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some((params, params_end, body, end)) = find_fn_parts(v, i) else { return };
    let typed = v.is_ident(params + 1, "self") && v.punct(params + 2, b':');
    let borrow = if typed { params + 3 } else { params + 1 };
    let receiver = borrow + 1 + usize::from(v.kind(borrow + 1) == Some(K::Life));
    if !v.punct(borrow, b'&') || !v.is_ident(receiver, "mut") || !v.is_ident(receiver + 1, if typed { "Self" } else { "self" })
        || !(receiver + 2 == params_end || v.punct(receiver + 2, b','))
    {
        return;
    }

    with alloc = sink.alloc {
        let mut blocks = Vec::new();
        let mut writes: Vec<Write> = Vec::new();
        let mut latest: Map<(usize, &str), usize> = Map::new();
        let mut guards = Guards::new();
        let mut sites = 0usize;
        let mut j = body + 1;
        while j < end {
            if let Some(last) = super::macro_input_end(v, j)
                .or_else(|| nested_item_end(v, j))
                .or_else(|| closure_end(v, j, end))
                .or_else(|| async_end(v, j))
            {
                j = last + 1;
                continue;
            }
            if v.punct(j, b'{') {
                if v.is_ident(j - 1, "try") {
                    if let Some(last) = v.closing(j) {
                        j = last + 1;
                        continue;
                    }
                }
                let Some(()) = sink.record(blocks.try_push(j)) else { break };
            } else if v.punct(j, b'}') {
                let _ = blocks.pop();
            } else if v.punct(j, b'?') && !writes.is_empty() && !v.toks[j].in_attr()
                && matches!(v.kind(j - 1), Some(K::Ident | K::Raw | K::Int | K::P(b')' | b']' | b'}' | b'?')))
            {
                sites += 1;
                if let Err(why) = count_guards(v, j, sites, &mut guards) {
                    sink.refused.get_or_insert(why);
                    break;
                }
            } else if (matches!(v.kind(j - 1), Some(K::P(b'{' | b'}' | b';') | K::Hole)) || v.toks[j - 1].in_attr())
                && !v.toks[j].in_attr()
            {
                let Some(field) = assigned_field(v, j) else {
                    j += 1;
                    continue;
                };
                let block = blocks.last().copied().unwrap_or(body);
                // Restoring a saved value also ends a literal write's lifetime.
                let Some((value, last)) = literal_value(v, j + 4, end) else {
                    let _removed = latest.remove(&(block, field));
                    j += 1;
                    continue;
                };
                let Some(mut previous) = sink.record(latest.try_insert((block, field), writes.len())) else { break };
                let unguarded_for = |reset: bool| sites - guards.get(field).map_or(0, |g| g.counts[usize::from(reset)]);
                if previous.is_some_and(|index| writes[index].value != value) {
                    let now = unguarded_for(value);
                    // Each write joins one chain and is retired at its first opposite write.
                    while let Some(index) = previous {
                        let write = &mut writes[index];
                        write.report = now > write.unguarded;
                        previous = write.previous;
                    }
                }
                let write = Write { at: j, last, value, unguarded: unguarded_for(!value), previous, report: false };
                let Some(()) = sink.record(writes.try_push(write)) else { break };
            }
            j += 1;
        }
        for write in writes.iter() {
            if write.report && !is_locally_allowed(v, write.at, RULE.lint) {
                sink.report(v.span(write.at, write.last), 0);
            }
        }
        guards.free();
        latest.free();
        writes.free();
        blocks.free();
    }
}

#[cfg(test)]
mod tests {
    use super::Rule;
    use crate::rules::tests::{FILE, found, none};
    use crate::{Scope, TestBits};

    const R: Rule = Rule::BoolStateAcrossTry;

    #[test]
    fn reports_the_set_once_per_pair_in_source_order() {
        let src = "impl Db { fn run<'a>(&'a mut self, on: bool) -> Result<(), E> {
            self.in_tx = true; self.ready = false;
            if on { self.flush()?; } self.sync()?;
            self.ready = true; self.in_tx = false; Ok(())
        } }";
        assert_eq!(found(R, src, FILE), [("bool-across-try", "self.in_tx = true"), ("bool-across-try", "self.ready = false")]);
        assert!(found(R, src, Scope::file(TestBits::CFG, false, false)).is_empty());
        let nested = "fn run(&mut self) { if active { self.busy = true; step()?; self.busy = false } }";
        assert_eq!(found(R, nested, FILE), [("bool-across-try", "self.busy = true")]);
    }

    #[test]
    fn reset_is_specific_to_the_error_site_field_and_value() {
        for text in [
            "fn f(&mut self) { self.x = true; op().map_err(|e| { if flag { self.x = false; } e })?; self.x = false; }",
            "fn f(&mut self) { self.x = true; op().map_err(|e| { if flag { return e; } self.x = false; e })?; self.x = false; }",
            "fn f(&mut self) { self.x = true; op().or_else(|e| { b()?; self.x = false; Err(e) })?; self.x = false; }",
            "fn f(&mut self) { self.x = true; op().inspect_err(|_| { self.x = false; self.x = true; })?; self.x = false; }",
            "fn f(&mut self) { self.x = true; op().inspect_err(|_| { stringify!(self.x = false;); })?; self.x = false; }",
            "fn f(&mut self) { self.x = true; op().inspect_err(|_| { let _ = async { self.x = false; }; })?; self.x = false; }",
            "fn f(&mut self) { self.x = true; op().map_err(|e| { self.y = false; e })?; self.x = false; }",
            "fn f(&mut self) { self.x = true; op().inspect_err(|_| self.x = true)?; self.x = false; }",
            "fn f(&mut self) { self.x = true; op().inspect_err(|_| self.x = false)?; b()?; self.x = false; }",
            "fn f(&mut self) { self.x = true; a()?; op().inspect_err(|_| self.x = false)?; self.x = false; }",
            "fn f(&mut self) { self.x = true; (op(a()?).inspect_err(|_| self.x = false).map(convert))?; self.x = false; }",
            "fn f(&mut self) { self.x = true; wrap(op().inspect_err(|_| self.x = false))?; self.x = false; }",
            "fn f(&mut self) { self.x = true; if !(op()?) { run(); } self.x = false; }",
        ] {
            assert_eq!(found(R, text, FILE), [("bool-across-try", "self.x = true")]);
        }
    }

    #[test]
    fn piped_error_handlers_only_guard_their_own_site() {
        none(R, &[
            "fn f(&mut self) { self.x = true; (op() |> inspect_err(|_| self.x = false))?; self.x = false; }",
            "fn f(&mut self) { self.x = true; (op() |> Result::map_err(_, |e| { self.x = false; e }))?; self.x = false; }",
        ]);
        for text in [
            "fn f(&mut self) { self.x = true; (op() |> map_err(|e| e))?; self.x = false; }",
            "fn f(&mut self) { self.x = true; op().match { Ok(v) => use_it(v)?, Err(e) => log(e) } self.x = false; }",
            "fn f(&mut self) { self.x = true; (op() |> other::map_err(|e| { self.x = false; e }))?; self.x = false; }",
        ] {
            assert_eq!(found(R, text, FILE), [("bool-across-try", "self.x = true")]);
        }
    }

    #[test]
    fn typed_borrow_and_grouped_tuple_field_write_preserve_the_span() {
        let src = "fn f<'a>(self: &'a mut Self) { self.0 = ((true)); op()?; self.0 = (false); }";
        assert_eq!(found(R, src, FILE), [("bool-across-try", "self.0 = ((true))")]);
    }

    #[test]
    fn ignores_transitions_without_an_exposed_reset() {
        none(R, &[
            "fn f(&mut self) { self.x = true; self.y = true; op().inspect_err(|_| { self.x = false; self.y = false; })?; self.x = false; self.y = false; }",
            "fn f(&mut self) { self.x = true; op().inspect_err(|_| { self.x = true; self.x = false; })?; self.x = false; }",
            "fn f(&mut self) { self.in_tx = true; self.wal.flush()?; Ok(()) }",
            "fn f(&mut self) { self.busy = true; let r = self.step(); self.busy = false; r?; Ok(()) }",
            "fn f(&mut self) { self.x = true; self.x = saved; op()?; self.x = false; }",
            "fn f(&mut self) { self.x = true; let s = stringify!(op()?); self.x = false; }",
            "macro_rules! make { () => { fn f(&mut self) { self.x = true; op()?; self.x = false; } } }",
            "fn f(&mut self) { self.x = true; struct Local<T: ?Sized>(*const T); self.x = false; }",
            "fn f(&mut self) { self.x = true; op().or_else(|e| { self.x = false; Err(e) })?; self.x = false; }",
            "fn f(&mut self) { if on { self.x = true; a()?; } else { self.x = false; b()?; } }",
            "fn f(&mut self) { match on { A => { self.x = true; a()?; } B => { self.x = false; } } }",
            "fn f(&mut self) { self.x = true; match op() { Ok(()) => {} Err(e) => { self.x = false; return Err(e); } } self.x = false; }",
            "fn f(&mut self) { self.x = true; let r = (|| -> Result<(), E> { op()?; Ok(()) })(); self.x = false; }",
            "fn f(&mut self) { self.x = true; let r = move |i| op(i)?; self.x = false; }",
            "fn f(&mut self) { self.x = true; register(&mut || -> Result<(), E> { op()?; Ok(()) }); self.x = false; }",
            "fn f(&mut self) { self.x = true; fn g() { op()?; } self.x = false; }",
            "fn f(&mut self) { self.x = true; let r = async move { op()? }; self.x = false; }",
            "fn f(&mut self) { self.x = true; op().inspect_err(|_| { self.x = false; })?; self.x = false; }",
            "fn f(&mut self) { self.x = true; (op().inspect_err(|_| self.x = false).map(convert))?; self.x = false; }",
            "fn f(&mut self) { self.x = true; let y = (op().map_err(|e| { self.x = false; e })).map(convert)?; self.x = false; }",
            "fn f(&mut self) { self.x = false; op().map_err(|e| { self.x = true; e })?; self.x = true; }",
            "fn f(&self) { self.x = true; op()?; self.x = false; }",
            "fn f(s: &mut S) { s.x = true; op()?; s.x = false; }",
            "fn f(&mut self) { self.x == true; op()?; self.x = false; }",
            "fn f(&mut self) { self.x.y = true; op()?; self.x.y = false; }",
            "fn f(&mut self) { self.x[0] = true; op()?; self.x[0] = false; }",
        ]);
    }
}
