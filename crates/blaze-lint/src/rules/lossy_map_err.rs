//! Both cause-loss rules share one token walk. Give underscore parameters to
//! lossy_map_err before suppression so the other rule cannot re-report them.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, cap::Vec};

use super::{Kind, Module, Sink, View, discarded_error::not_an_error};
use crate::engine::{Cand, K, Tok};
use crate::{Rule, RuleSet, Span, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::LossyMapErr,
    template: Template::LossyMapErr,
    name: "lossy-map-err",
    lint: "lossy_map_err",
    version: 4,
    exempt: TestBits::ANY,
    kinds: &[Kind {
        name: "map-err",
        message: "map_err discards the cause: attach it to the replacement or propagate it with ErrA | ErrB",
    }],
};

struct Check {
    span: Span,
    template: Template,
    kind: u8,
    used: bool,
}

enum End {
    Token(usize),
    Block(usize),
    Expression(usize),
}

struct Binding<'u> {
    name: &'u str,
    previous: Option<usize>,
    body: usize,
    end: End,
    check: Option<usize>,
}

/// Index only the innermost binding of each name. Save diagnostics in opening
/// order so nested calls neither rescan the body nor reverse the findings.
pub(crate) struct Bindings<'u> {
    checks: Vec<Check>,
    stack: Vec<Binding<'u>>,
    names: Map<&'u str, usize>,
    locals: Vec<(usize, &'u str)>,
    depth: usize,
}

impl<'u> Bindings<'u> {
    pub(crate) fn new() -> Self {
        Self {
            checks: Vec::new(), stack: Vec::new(), names: Map::new(),
            locals: Vec::new(), depth: 0,
        }
    }

    pub(crate) fn active(&self) -> bool {
        !self.stack.is_empty()
    }

    pub(crate) fn check(&mut self, v: &View<'u, '_>, i: usize, rules: &RuleSet) using alloc: Alloc<'_> {
        let target = pipe_target(v, i);
        let piped = target.is_some();
        let receiver = if let Some(root) = target {
            let Some(last) = root.checked_sub(3) else { return };
            last
        } else if i >= 2 && super::scope_track::is_method_at(v, i) {
            i - 2
        } else {
            return;
        };
        let mut open = i + 1;
        if v.colons(open) && v.punct(open + 2, b'<') {
            let Some(last) = super::scope_track::matching_angle_close(v, open + 2) else { return };
            open = last + 1;
        }
        if !v.punct(open, b'(') {
            return;
        }
        let Some(close) = v.closing(open) else { return };
        let mut start = open + 1;
        if piped && v.is_ident(start, "_") && v.punct(start + 1, b',') {
            start += 2;
        }
        let mut end = close - usize::from(v.punct(close - 1, b','));
        // Parentheses around the entire closure preserve its parameter.
        while start < end && v.punct(start, b'(') && v.closing(start) == Some(end - 1) {
            start += 1;
            end -= 1;
        }
        let pipe = start + usize::from(v.is_ident(start, "move"));
        if !v.punct(pipe, b'|') {
            return;
        }
        let param = pipe + 1 + usize::from(v.is_ident(pipe + 1, "mut"));
        let Some(name) = v.path_ident(param) else { return };
        let typed = v.punct(param + 1, b':') && !v.colons(param + 1);
        let template = if rules.runs(Rule::LossyMapErr) && name.starts_with('_') {
            if v.safety_allowed(i, Rule::LossyMapErr) {
                return;
            }
            Template::LossyMapErr
        } else if rules.runs(Rule::SwallowedErrorCause) && (!typed || !name.starts_with('_')) {
            Template::SwallowedErrorCause
        } else {
            return;
        };
        let Some(body) = body_start(v, param + 1, end) else { return };
        if body >= end || not_an_error(v, receiver) || diverges(v, body, end) {
            return;
        }
        self.track(name, v.span(param, param), template, 0, body, close);
    }

    pub(super) fn track(
        &mut self, name: &'u str, span: Span, template: Template, kind: u8, body: usize, close: usize,
    ) using alloc: Alloc<'_> {
        let index = self.checks.len();
        self.checks.push(Check { span, template, kind, used: false });
        if name != "_" {
            self.bind(name, body, End::Token(close), Some(index));
        }
    }

    fn bind(&mut self, name: &'u str, body: usize, end: End, check: Option<usize>) using alloc: Alloc<'_> {
        let previous = self.names.insert(name, self.stack.len());
        self.stack.push(Binding { name, previous, body, end, check });
    }

    fn read(&mut self, name: &str, i: usize) {
        if let Some(&index) = self.names.get(name) {
            let binding = &self.stack[index];
            if i >= binding.body {
                if let Some(check) = binding.check {
                    self.checks[check].used = true;
                }
            }
        }
    }

    pub(crate) fn observe(&mut self, v: &View<'u, '_>, i: usize, tok: Tok) using alloc: Alloc<'_> {
        let closing = matches!(tok.k, K::P(b')' | b']' | b'}'));
        let separator = matches!(tok.k, K::P(b',' | b';'));
        // Each entry is popped once. A local shadows only after its initializer.
        while self.stack.last().is_some_and(|binding| match binding.end {
            End::Token(close) => i == close,
            End::Block(depth) => closing && self.depth == depth,
            End::Expression(depth) => (closing || separator) && self.depth == depth,
        }) {
            let Some(binding) = self.stack.pop() else { break };
            if let Some(previous) = binding.previous {
                let _shadow = self.names.insert(binding.name, previous);
            } else {
                let _expired = self.names.remove(binding.name);
            }
        }
        if !self.active() {
            self.locals.clear();
            self.depth = 0;
            return;
        }
        if closing || tok.k == K::P(b';') {
            while self.locals.last().is_some_and(|&(depth, _)| depth == self.depth) {
                let Some((depth, name)) = self.locals.pop() else { break };
                if !closing {
                    self.bind(name, i + 1, End::Block(depth), None);
                }
            }
        }
        if closing {
            self.depth = self.depth.saturating_sub(1);
        } else if matches!(tok.k, K::P(b'(' | b'[' | b'{')) {
            self.depth += 1;
        }
        if tok.in_attr() || tok.after_dot() || tok.after_colons() {
            return;
        }
        if let Some(name) = v.path_ident(i) {
            let Some(&index) = self.names.get(name) else { return };
            if i < self.stack[index].body {
                return;
            }
            if (i > 0 && v.is_ident(i - 1, "let")) || (i >= 2 && v.is_ident(i - 2, "let") && v.is_ident(i - 1, "mut")) {
                self.locals.push((self.depth, name));
            } else if i >= 2 && v.punct(i - 1, b'|') && (v.punct(i + 1, b'|') || v.punct(i + 1, b':'))
                && (matches!(v.kind(i - 2), Some(K::P(b'(' | b',' | b'=' | b'{' | b'|'))) || v.is_ident(i - 2, "move"))
            {
                self.bind(name, i + 2, End::Expression(self.depth), None);
            } else if !tok.is_decl_name() && !v.punct(i + 1, b':') {
                if let Some(check) = self.stack[index].check {
                    self.checks[check].used = true;
                }
            }
        } else if tok.k == K::Lit && i >= 3 && v.punct(i - 2, b'!')
            && matches!(v.ident(i - 3), Some("format" | "format_args" | "print" | "println" | "eprint" | "eprintln" | "panic"))
        {
            self.captures(v.str_at(i), i);
        }
    }

    fn captures(&mut self, mut rest: &str, i: usize) {
        while let Some((_, tail)) = rest.split_once('{') {
            if let Some(after) = tail.strip_prefix('{') {
                rest = after;
                continue;
            }
            let Some(end) = tail.find(['{', ':', '}']) else { break };
            // `find` returned the byte offset of an ASCII delimiter.
            let (name, suffix) = tail.split_at(end);
            if !suffix.starts_with('{') {
                self.read(name, i);
            }
            rest = suffix;
        }
    }

    pub(crate) fn finish(self, cands: &mut Vec<Cand>) using alloc: Alloc<'_> {
        for check in self.checks.iter() {
            if !check.used {
                Sink { cands, template: check.template, alloc }.report(check.span, check.kind);
            }
        }
        self.checks.free();
        self.stack.free();
        self.names.free();
        self.locals.free();
    }
}

/// Operator and first handler token of a method or a piped Result handler.
/// The receiver precedes the operator. A leading placeholder is legal only
/// when it stands for the piped argument.
pub(super) fn handler_start(v: &View<'_, '_>, name: usize) -> Option<(usize, usize)> {
    if !v.punct(name + 1, b'(') {
        return None;
    }
    let mut at = name + 2;
    let operator = if name >= 2 && v.punct(name - 1, b'.') {
        name - 1
    } else {
        let root = pipe_target(v, name)?;
        if root < 3 {
            return None;
        }
        if v.is_ident(at, "_") && v.punct(at + 1, b',') {
            at += 2;
        }
        root - 2
    };
    at += usize::from(v.is_ident(at, "move"));
    Some((operator, at))
}

/// Recognize only bare pipe targets and the standard Result paths.
pub(super) fn pipe_target(v: &View<'_, '_>, i: usize) -> Option<usize> {
    if v.after_pipe(i) {
        return Some(i);
    }
    let sep = i.checked_sub(2)?;
    if !v.colons(sep) {
        return None;
    }
    let result = super::discarded_error::segment_before(v, sep)?;
    if !v.is_ident(result, "Result") {
        return None;
    }
    if v.after_pipe(result) {
        return Some(result);
    }
    let root = result.checked_sub(6)?;
    if !matches!(v.ident(root), Some("core" | "std")) || !v.colons(root + 1)
        || !v.is_ident(root + 3, "result") || !v.colons(root + 4)
    {
        return None;
    }
    let start = if root >= 2 && v.colons(root - 2) { root - 2 } else { root };
    v.after_pipe(start).then_some(start)
}

/// A single binding, optionally typed. Jump over delimited type components
/// (including const expressions) so each header token is examined at most once.
fn body_start(v: &View<'_, '_>, mut at: usize, close: usize) -> Option<usize> {
    if v.punct(at, b':') && !v.colons(at) {
        at += 1;
        let start = at;
        while at < close && !v.punct(at, b'|') {
            at = v.closing(at).unwrap_or(at) + 1;
        }
        if at == start {
            return None;
        }
    }
    if v.punct(at, b',') {
        at += 1;
    }
    if at >= close || !v.punct(at, b'|') {
        return None;
    }
    at += 1;
    // An explicit return type requires a block. References in the type
    // are not reads of the error binding.
    if v.pair(at, b'-', b'>') {
        let block = v.opening(close - 1)?;
        return (block > at + 2 && v.punct(block, b'{')).then_some(block);
    }
    Some(at)
}

fn diverges(v: &View<'_, '_>, mut at: usize, mut end: usize) -> bool {
    // Peel only groups enclosing the entire result.
    while at < end && (v.punct(at, b'{') || v.punct(at, b'(')) && v.closing(at) == Some(end - 1) {
        at += 1;
        end -= 1;
    }
    matches!(v.ident(at), Some("panic" | "unreachable" | "todo" | "unimplemented"))
        && v.punct(at + 1, b'!')
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILE, found, none};
    use crate::Rule;

    #[test]
    fn grouped_and_generic_map_err_closures() {
        let rule = Rule::LossyMapErr;
        for src in [
            "fn f() { x.map_err::<E, _>(|_| E::Bad) }",
            "fn f() { x.map_err((move |_| E::Bad),) }",
            "fn f() { x |> core::result::Result::map_err(_, |_| E::Bad) }",
            "fn f() { x |> Result::<T, E>::map_err(|_| E::Bad) }",
            "fn f() { x |> ::std::result::Result::map_err(|_| E::Bad) }",
            "fn f() { x.map_err::<E<A>, _>((|_| -> E<A> { E::Bad })) }",
        ] {
            assert_eq!(found(rule, src, FILE), [("map-err", "_")]);
        }
        none(rule, &[
            "fn f() { x.map_err::<E, _>(|_e| E::Io(_e)) }",
            "fn f() { x |> other::Result::map_err(|_| E::Bad) }",
            "fn f() { xs.binary_search(k) |> core::result::Result::map_err(|_| Missing) }",
            "fn f() { (xs.binary_search(k)).map_err(|_| E::Missing) }",
            "fn f() { x.map_err(|_| -> E { panic!() }) }",
            "fn f() { x.map_err((|_e| -> E { E::Io(_e) })) }",
        ]);
    }

    #[test]
    fn typed_named_parameters_are_checked_for_cause_loss() {
        let deny = Rule::SwallowedErrorCause;
        for src in [
            "fn f() { read().map_err(|cause: io::Error| E::Io) }",
            "fn f() { read().map_err(move |mut cause: Error<A, B>| E::Io) }",
            "fn f() { read().map_err(|cause,| E::Io) }",
        ] {
            assert_eq!(found(deny, src, FILE), [("map-err", "cause")]);
            none(Rule::LossyMapErr, &[src]);
        }
        none(deny, &[
            "fn f() { read().map_err(|cause: io::Error| E::Io(cause)) }",
            "fn f() { xs.binary_search(k).map_err(|pos: usize| E::Missing) }",
        ]);
    }
}
