//! Pair literal writes to the same field in the same block. A nested block can
//! propagate an error out of the method, but cannot supply its parent's reset.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, cap::Vec};

use super::{Kind, Module, Sink, View, closure_end, find_fn_parts, nested_item_end, scope_track::is_locally_allowed};
use crate::engine::K;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::BoolStateAcrossTry,
    template: Template::BoolStateAcrossTry,
    name: "bool-state-across-try",
    lint: "bool_state_across_try",
    version: 1,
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
    v.path_ident(i + 2)
}

fn literal_value(v: &View<'_, '_>, at: usize) -> Option<bool> {
    let value = v.is_ident(at, "true");
    (value || v.is_ident(at, "false")).then_some(value)
}

// Number of distinct propagation sites guarded by a particular reset. Counting
// per field lets one error handler restore several flags without hiding other
// unguarded sites or rescanning the statements between each pair of writes.
type Guards<'u> = Map<(&'u str, bool), (usize, usize)>;

fn count_guards<'u>(v: &View<'u, '_>, mut at: usize, site: usize, guards: &mut Guards<'u>) using alloc: Alloc<'_> {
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
        if open < 2 || !v.punct(open - 2, b'.') || !matches!(v.ident(open - 1), Some("map_err" | "inspect_err" | "or_else")) {
            break;
        }
        let pipe = open + 1 + usize::from(v.is_ident(open + 1, "move"));
        if v.punct(pipe, b'|') && let Some(end) = closure_end(v, pipe, at - 1) {
            let mut j = pipe + 1;
            while j < end && !v.punct(j, b'|') {
                j += 1;
            }
            j += 1;
            while j <= end {
                if let Some(last) = nested_item_end(v, j).or_else(|| closure_end(v, j, end + 1)) {
                    j = last + 1;
                    continue;
                }
                if let Some(field) = assigned_field(v, j)
                    && let Some(value) = literal_value(v, j + 4)
                    && (j + 4 == end || matches!(v.kind(j + 5), Some(K::P(b';' | b'}'))))
                {
                    let key = (field, value);
                    let (count, last) = guards.get_or_insert_with(&key, |&k| (k, (0, 0)));
                    if *last != site {
                        *count += 1;
                        *last = site;
                    }
                }
                j += 1;
            }
        }
        at = open - 2;
    }
}

struct Write {
    at: usize,
    value: bool,
    unguarded: usize,
    previous: Option<usize>,
    report: bool,
}

pub(crate) fn check_fn(v: &View<'_, '_>, sink: &mut Sink<'_, '_>, i: usize) {
    let Some((params, params_end, body, end)) = find_fn_parts(v, i) else { return };
    let receiver = params + 2 + usize::from(v.kind(params + 2) == Some(K::Life));
    if !v.punct(params + 1, b'&') || !v.is_ident(receiver, "mut") || !v.is_ident(receiver + 1, "self")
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
            if let Some(last) = super::macro_input_end(v, j) {
                j = last + 1;
                continue;
            }
            if let Some(last) = nested_item_end(v, j).or_else(|| closure_end(v, j, end)) {
                j = last + 1;
                continue;
            }
            if v.punct(j, b'{') {
                // These blocks give `?` a different propagation target.
                if (matches!(v.ident(j - 1), Some("async" | "try"))
                    || (v.is_ident(j - 1, "move") && v.is_ident(j - 2, "async")))
                    && let Some(last) = v.closing(j)
                {
                    j = last + 1;
                    continue;
                }
                blocks.push(j);
            } else if v.punct(j, b'}') {
                let _ = blocks.pop();
            } else if v.punct(j, b'?') && !writes.is_empty() && !v.toks[j].in_attr()
                && matches!(v.kind(j - 1), Some(K::Ident | K::Raw | K::Int | K::P(b')' | b']' | b'}' | b'?')))
            {
                sites += 1;
                count_guards(v, j, sites, &mut guards);
            } else if matches!(v.kind(j - 1), Some(K::P(b'{' | b'}' | b';') | K::Hole))
                && let Some(field) = assigned_field(v, j)
                && !v.toks[j].in_attr()
            {
                let block = blocks.last().copied().unwrap_or(body);
                // Restoring a saved value also ends a literal write's lifetime.
                let Some(value) = literal_value(v, j + 4)
                    .filter(|_| matches!(v.kind(j + 5), Some(K::P(b';' | b'}'))))
                else {
                    let _ = latest.remove(&(block, field));
                    j += 1;
                    continue;
                };
                let mut previous = latest.insert((block, field), writes.len());
                if let Some(index) = previous && writes[index].value != value {
                    let now = sites - guards.get(&(field, value)).map_or(0, |pair| pair.0);
                    // Each write joins one chain and is retired at its first opposite write.
                    while let Some(index) = previous {
                        let write = &mut writes[index];
                        write.report = now > write.unguarded;
                        previous = write.previous;
                    }
                }
                let unguarded = sites - guards.get(&(field, !value)).map_or(0, |pair| pair.0);
                writes.push(Write { at: j, value, unguarded, previous, report: false });
            }
            j += 1;
        }
        for write in writes.iter() {
            if write.report && !is_locally_allowed(v, write.at, RULE.lint) {
                sink.report(v.span(write.at, write.at + 4), 0);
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
    fn ignores_transitions_without_an_exposed_reset() {
        none(R, &[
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
