//! Resolve one hop after the token walk so a helper can follow its caller.
//! Only direct scans classify a helper. Calling another helper never does.

use blaze_hash::cap::Map;
use blaze_own::{Alloc, cap::Vec};

use super::{Kind, Module, Sink, View, closure_end, find_fn_parts, find_loop_body_open, func_scan, path_end, scope_track};
use crate::engine::K;
use crate::loop_tokens::{
    is_map_or_set_type_name, parse_uint_lit, preceding_iter_chain_dot, receiver_is_small_array, small_array,
};
use crate::{Rule, Span, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::NestedLinearScan,
    template: Template::NestedLinearScan,
    name: "nested-linear-scan",
    lint: "nested_linear_scan",
    version: 13,
    exempt: TestBits::ANY,
    kinds: &[
        Kind {
            name: "ufcs-linear-scan",
            message: "linear scan inside a loop can take quadratic time: build an index before the loop",
        },
        Kind {
            name: "helper-linear-scan",
            message: "helper performs a linear scan inside a loop: index the collection once before the loop",
        },
    ],
};

struct Body<'u> {
    // Closures inherit the enclosing function's bindings. Nested fn items cannot capture them.
    function: usize,
    name: Option<&'u str>,
    previous: Option<usize>,
    visible: core::ops::Range<usize>,
    owner: Option<&'u str>,
    start: usize,
    end: usize,
    lookup: bool,
    linear: bool,
}

struct Iteration {
    open: usize,
    close: usize,
    search: bool,
}

struct Call<'u> {
    span: Span,
    at: usize,
    name: &'u str,
    owner: Option<&'u str>,
    ufcs: bool,
}

pub(crate) struct Stream<'u> {
    bodies: Vec<Body<'u>>,
    active: Vec<usize>,
    blocks: Vec<(usize, usize)>,
    loops: Vec<Iteration>,
    pending: Vec<Iteration>,
    calls: Vec<Call<'u>>,
    fields: Vec<(usize, Option<&'u str>, &'u str)>,
    field_types: Map<(&'u str, &'u str), &'u str>,
    struct_body: Option<(&'u str, usize)>,
    types: Map<(usize, &'u str), &'u str>,
    shadowed: Vec<(usize, (usize, &'u str), Option<&'u str>)>,
    implementation: Option<(&'u str, usize)>,
}

impl<'u> Stream<'u> {
    pub(crate) const fn new() -> Self {
        Self {
            bodies: Vec::new(), active: Vec::new(), blocks: Vec::new(),
            pending: Vec::new(), loops: Vec::new(), calls: Vec::new(), fields: Vec::new(),
            field_types: Map::new(), struct_body: None, types: Map::new(), shadowed: Vec::new(), implementation: None,
        }
    }

    fn record_type(&mut self, name: &'u str, ty: &'u str, right: usize) using alloc: Alloc<'_> {
        if let Some(&id) = self.active.last() {
            let end = self.bodies[id].end.min(right);
            let key = (self.bodies[id].function, name);
            let previous = self.types.insert(key, ty);
            self.shadowed.push((end, key, previous));
        } else if let Some((owner, open)) = self.struct_body {
            if self.blocks.last().is_some_and(|&(left, _)| left == open) {
                self.field_types.insert((owner, name), ty);
            }
        }
    }

    pub(crate) fn token(&mut self, v: &View<'u, '_>, i: usize) using alloc: Alloc<'_> {
        while self.shadowed.last().is_some_and(|&(end, _, _)| end < i) {
            let Some((_, key, previous)) = self.shadowed.pop() else { break };
            if let Some(ty) = previous {
                self.types.insert(key, ty);
            } else {
                let _removed = self.types.remove(&key);
            }
        }
        while self.active.last().is_some_and(|&id| self.bodies[id].end < i) {
            self.active.pop();
        }
        while self.blocks.last().is_some_and(|&(_, end)| end <= i) {
            self.blocks.pop();
        }
        while self.loops.last().is_some_and(|entry| entry.close <= i) {
            self.loops.pop();
        }
        while self.pending.last().is_some_and(|entry| entry.open <= i) {
            let Some(entry) = self.pending.pop() else { break };
            if entry.close > i {
                self.loops.push(entry);
            }
        }
        if self.implementation.is_some_and(|(_, end)| end <= i) {
            self.implementation = None;
        }
        let Some(tok) = v.tok(i) else { return };
        if tok.in_attr() || tok.in_comptime() {
            return;
        }
        if v.punct(i, b'{') {
            if let Some(end) = v.closing(i) {
                self.blocks.push((i, end));
            }
        }
        let (left, right) = self.blocks.last().copied().unwrap_or((0, v.len()));
        let function = self.active.last().map_or(0, |&id| self.bodies[id].function);
        // An uncalled closure is not work performed by the function that creates it.
        if v.punct(i, b'|') && !v.pair(i, b'|', b'>')
            && !self.active.last().and_then(|&id| self.bodies.get(id)).is_some_and(|body| body.start == i)
        {
            let Some(end) = closure_end(v, i, right) else { return };
            self.active.push(self.bodies.len());
            self.bodies.push(Body {
                function, name: None, previous: None, visible: 0..0, owner: None, start: i, end, lookup: false, linear: false,
            });
            return;
        }
        let Some(name) = v.path_ident(i) else { return };
        if !tok.after_dot() && !tok.after_colons() {
            if v.is_ident(i, "struct") && self.active.is_empty() {
                self.struct_body = v.path_ident(i + 1).zip(super::thread_bound_cache::struct_body_open(v, i));
                return;
            }
            if v.is_ident(i, "impl") && self.active.is_empty() {
                self.implementation = impl_owner(v, i);
                return;
            }
            if v.is_ident(i, "fn") {
                let Some((_, after, start, end)) = find_fn_parts(v, i) else { return };
                // Associated functions without a self parameter also belong to the impl.
                // A nested fn inside a method is a local item instead.
                let owner = if self.active.is_empty() {
                    self.implementation.map(|(ty, _)| ty)
                } else {
                    None
                };
                let lookup = (after + 1..start).find(|&k| v.pair(k, b'-', b'>'))
                    .and_then(|arrow| path_end(v, arrow + 2))
                    .is_some_and(|(ty, _)| matches!(v.ident(ty), Some("Option" | "Result" | "bool")));
                self.active.push(self.bodies.len());
                self.bodies.push(Body {
                    function: start, name: v.path_ident(i + 1), previous: None,
                    visible: if owner.is_some() { 0..v.len() } else { left..right },
                    owner, start, end, lookup, linear: false,
                });
                return;
            }
            if v.is_ident(i, "let") {
                let id = i + 1 + usize::from(v.is_ident(i + 1, "mut"));
                if let (Some(local), Some(eq)) = (v.path_ident(id), func_scan::skip_let_type_to_eq(v, id + 1)) {
                    let pipe = eq + 1 + usize::from(v.is_ident(eq + 1, "move"));
                    if let Some(end) = closure_end(v, pipe, right) {
                        self.active.push(self.bodies.len());
                        self.bodies.push(Body {
                            name: Some(local), previous: None, visible: end + 1..right, owner: None, start: pipe, end,
                            function, lookup: false, linear: false,
                        });
                    } else if let Some((ty, after)) = path_end(v, eq + 1) {
                        if v.punct(after, b';') {
                            // A local alias can shadow a function declared later in the unit.
                            self.bodies.push(Body {
                                name: Some(local), previous: None, visible: after + 1..right, owner: None, start: id, end: after,
                                function, lookup: false, linear: false,
                            });
                        }
                        if let Some(kind) = (eq + 1..=ty).find(|&k| indexed(v.str_at(k))) {
                            self.record_type(local, v.str_at(kind), right);
                        }
                    }
                }
                return;
            }
            if v.punct(i + 1, b':') && !v.colons(i + 1) {
                let mut ty = i + 2;
                if v.punct(ty, b'&') {
                    ty += 1;
                    ty += usize::from(v.kind(ty) == Some(K::Life));
                    ty += usize::from(v.is_ident(ty, "mut"));
                }
                if let Some((part, _)) = path_end(v, ty) {
                    self.record_type(name, v.str_at(part), right);
                }
            }
            if func_scan::is_for_loop_start(v, i) || v.is_ident(i, "while") || v.is_ident(i, "loop") {
                let Some(open) = find_loop_body_open(v, i + 1) else { return };
                let Some(close) = v.closing(open) else { return };
                let small = v.is_ident(i, "for") && func_scan::find_for_in_kw(v, i, open)
                    .is_some_and(|at| small_iter(v, at + 1, open));
                // A constant-size inner loop does not bound its enclosing loop.
                // The condition of a while loop is itself repeated.
                if !small && !justified(v, i) {
                    self.pending.push(Iteration {
                        open: if v.is_ident(i, "while") { i } else { open },
                        close, search: !v.is_ident(i, "loop"),
                    });
                }
                return;
            }
        }
        let current = self.active.last().copied();
        let scope = current.map_or(0, |id| self.bodies[id].start);
        if current.is_some() && i <= scope {
            return;
        }
        // An inner for's iterator is evaluated under the enclosing loop.
        let iteration = self.loops.last().filter(|entry| entry.open >= scope);
        if current.is_some_and(|id| self.bodies[id].lookup)
            && iteration.is_some_and(|entry| entry.search)
            && v.is_ident(i, "return")
            && (v.is_ident(i + 1, "true")
                || (matches!(v.ident(i + 1), Some("Some" | "Ok")) && v.punct(i + 2, b'(')))
        {
            if let Some(id) = current {
                self.bodies[id].linear = true;
            }
        }
        if tok.is_decl_name() {
            return;
        }
        let close = if v.punct(i + 1, b'(') {
            let Some(close) = v.closing(i + 1) else { return };
            close
        } else if v.after_pipe(i) && crate::loop_tokens::terminal_target(v, i) {
            i
        } else {
            return;
        };
        let ufcs = (name == "contains").then(|| ufcs_start(v, i)).flatten();
        if ufcs.is_some() {
            let arg = i + 2 + usize::from(v.punct(i + 2, b'&'));
            if v.punct(arg, b'[') && v.closing(arg).is_some_and(|end| {
                v.punct(end + 1, b',') && small_array(v.text, v.toks, v.match_pos, arg, end, 64)
            })
            {
                return;
            }
        }
        if let Some(id) = current.filter(|&id| !self.bodies[id].linear) {
            if ufcs.is_some() || (tok.after_dot() && self.dot_scan(v, i, name, function)) {
                if name == "contains" && tok.after_dot() && i >= 3 && v.punct(i - 3, b'.') {
                    // A struct declaration may come after its impl.
                    let owner = if i < 4 {
                        None
                    } else if v.is_ident(i - 4, "self") {
                        self.implementation.map(|(ty, _)| ty)
                    } else {
                        self.types.get(&(function, v.str_at(i - 4))).copied()
                    };
                    self.fields.push((id, owner, v.str_at(i - 2)));
                } else {
                    self.bodies[id].linear = true;
                }
            }
        }
        if iteration.is_none() || scope_track::is_locally_allowed(v, i, RULE.lint) {
            return;
        }
        let (start, owner) = if tok.after_dot() && i >= 2 {
            let recv = v.str_at(i - 2);
            let ty = if recv == "self" {
                self.implementation.map(|(ty, _)| ty)
            } else {
                self.types.get(&(function, recv)).copied()
            };
            let mut start = i - 2;
            while start >= 2 && v.punct(start - 1, b'.') && v.path_ident(start - 2).is_some() {
                start -= 2;
            }
            // An unknown receiver cannot uniquely resolve a same-named method.
            let Some(ty) = ty else { return };
            (start, Some(ty))
        } else if tok.after_colons() && i >= 3 {
            let ty = v.str_at(i - 3);
            let ty = if ty == "Self" {
                let Some((ty, _)) = self.implementation else { return };
                ty
            } else { ty };
            (scope_track::path_start(v, i), Some(ty))
        } else {
            // A typed parameter with this spelling wins over a sibling function.
            if self.types.contains_key(&(function, name)) {
                return;
            }
            (i, None)
        };
        self.calls.push(Call { span: v.span(ufcs.unwrap_or(start), close), at: i, name, owner, ufcs: ufcs.is_some() });
    }

    fn dot_scan(&self, v: &View<'u, '_>, i: usize, name: &str, function: usize) -> bool {
        // Cursor::position() is an accessor. Iterator::position needs a predicate.
        if i < 2 || v.punct(i + 2, b')')
            || !matches!(name, "position" | "rposition" | "scan_for" | "find" | "find_map" | "any" | "contains")
        {
            return false;
        }
        let root = preceding_iter_chain_dot(v.text, v.toks, v.match_pos, i - 1, false);
        if root.is_some_and(|dot| receiver_is_small_array(v.text, v.toks, v.match_pos, dot, 64))
        {
            return false;
        }
        if matches!(name, "position" | "rposition" | "scan_for") {
            return true;
        }
        if name != "contains" {
            return root.is_some();
        }
        if v.kind(i + 2) == Some(K::Lit) || v.kind(i - 2) == Some(K::Lit) {
            return false;
        }
        if receiver_is_small_array(v.text, v.toks, v.match_pos, i - 1, 64) {
            return false;
        }
        if let Some(open) = v.opening(i - 2).filter(|_| v.punct(i - 2, b')')) {
            // A range inside an argument or index does not make the receiver a range.
            let mut at = open + 1;
            while at < i - 2 {
                if v.pair(at, b'.', b'.') {
                    return false;
                }
                at = v.closing(at).unwrap_or(at) + 1;
            }
        }
        let recv = v.str_at(i - 2);
        if i >= 3 && v.punct(i - 3, b'.') {
            return true;
        }
        let ty = self.types.get(&(function, recv));
        !excluded_receiver(recv, ty.copied())
    }

    pub(crate) fn finish(mut self, sink: &mut Sink<'_, '_>) using alloc: Alloc<'_> {
        for &(id, owner, field) in self.fields.iter() {
            let ty = owner.and_then(|ty| self.field_types.get(&(ty, field))).copied();
            if !excluded_receiver(field, ty) {
                self.bodies[id].linear = true;
            }
        }
        // Functions are visible from the start of their block, locals only
        // after the initializer. Sweep calls in source order, pushing each
        // binding once and unlinking expired bindings at most once.
        let mut starts = Vec::new();
        for (id, body) in self.bodies.iter().enumerate() {
            if let Some(name) = body.name {
                starts.push((body.visible.start, core::cmp::Reverse(body.visible.end), id, name));
            }
        }
        starts.sort_unstable_by_key(|&(start, end, id, _)| (start, end, id));
        let mut names = Map::new();
        let mut next = 0;
        for call in self.calls.iter() {
            if call.ufcs {
                sink.report(call.span, 0);
                continue;
            }
            while next < starts.len() && starts[next].0 <= call.at {
                let (_, _, id, name) = starts[next];
                let body = &mut self.bodies[id];
                body.previous = names.insert((body.owner, name), id);
                next += 1;
            }
            let key = (call.owner, call.name);
            let Some(head) = names.get_mut(&key) else { continue };
            loop {
                let body = &self.bodies[*head];
                if body.visible.end > call.at {
                    // Equal scopes are ambiguous, deeper scopes shadow.
                    let ambiguous = body.previous.is_some_and(|id| self.bodies[id].visible == body.visible);
                    if !ambiguous && body.linear && !(body.start..=body.end).contains(&call.at) {
                        sink.report(call.span, 1);
                    }
                    break;
                }
                let Some(previous) = body.previous else { break };
                *head = previous;
            }
        }
        names.free();
        starts.free();
        self.bodies.free();
        self.active.free();
        self.blocks.free();
        self.loops.free();
        self.pending.free();
        self.calls.free();
        self.fields.free();
        self.types.free();
        self.shadowed.free();
        self.field_types.free();
    }
}

pub(super) fn impl_owner<'u>(v: &View<'u, '_>, i: usize) -> Option<(&'u str, usize)> {
    let mut at = i + 1;
    if v.punct(at, b'<') {
        at = scope_track::matching_angle_close(v, at)? + 1;
    }
    let (mut name, mut end) = path_end(v, at)?;
    if v.is_ident(end, "for") {
        (name, end) = path_end(v, end + 1)?;
    }
    Some((v.path_ident(name)?, v.closing(find_loop_body_open(v, end)?)?))
}

fn indexed(ty: &str) -> bool {
    is_map_or_set_type_name(ty) || ty == "SmallMap"
}

fn excluded_receiver(name: &str, ty: Option<&str>) -> bool {
    ty.map_or_else(
        || matches!(name, "map" | "set") || name.ends_with("_set") || name.ends_with("_map"),
        indexed,
    )
}

fn ufcs_start(v: &View<'_, '_>, i: usize) -> Option<usize> {
    if i < 3 || !v.colons(i - 2) {
        return None;
    }
    if matches!(v.ident(i - 3), Some("Vec" | "slice")) {
        return Some(scope_track::path_start(v, i - 3));
    }
    if i >= 4 && v.punct(i - 3, b'>') && v.punct(i - 4, b']') {
        let before = v.opening(i - 4)?.checked_sub(1)?;
        return v.punct(before, b'<').then_some(before);
    }
    None
}

fn justified(v: &View<'_, '_>, i: usize) -> bool {
    let Some(tok) = v.tok(i) else { return false };
    let start = i.checked_sub(1).and_then(|prev| v.tok(prev)).map_or(0, |prev| crate::index(prev.end));
    let Some(gap) = v.text.get(start..crate::index(tok.start)) else { return false };
    gap.lines().any(|line| line.trim_start().strip_prefix("//").is_some_and(|comment| {
        let text = comment.trim_start();
        text.starts_with("complexity-proof:") || text.starts_with("nested-linear-scan:")
    }))
}

fn small_iter(v: &View<'_, '_>, mut start: usize, mut end: usize) -> bool {
    while start < end {
        if v.punct(start, b'(') && v.closing(start) == Some(end - 1) {
            start += 1;
            end -= 1;
        } else if end >= start + 4 && v.punct(end - 4, b'.')
            && matches!(v.ident(end - 3), Some("iter" | "iter_mut" | "into_iter" | "rev" | "enumerate" | "copied" | "cloned"))
            && v.punct(end - 2, b'(') && v.punct(end - 1, b')')
        {
            end -= 4;
        } else if v.punct(end - 1, b')') {
            let Some(open) = v.opening(end - 1) else { break };
            if open < start + 3 || !v.punct(open - 2, b'.')
                || !matches!(v.ident(open - 1), Some("take" | "zip"))
            {
                break;
            }
            if v.is_ident(open - 1, "take") && open + 3 == end && v.kind(open + 1) == Some(K::Int)
                && parse_uint_lit(v.str_at(open + 1)).is_some_and(|n| n <= 64)
            {
                return true;
            }
            // Zip stops when either input is exhausted.
            if v.is_ident(open - 1, "zip") {
                let arg_end = end - 1 - usize::from(v.punct(end - 2, b','));
                if small_literal(v, open + 1, arg_end) {
                    return true;
                }
            }
            // Neither adapter can make a bounded left-hand iterator longer.
            end = open - 2;
        } else {
            break;
        }
    }
    small_literal(v, start, end)
}

fn small_literal(v: &View<'_, '_>, mut start: usize, end: usize) -> bool {
    if start >= end {
        return false;
    }
    if v.pair(start + 1, b'.', b'.') {
        let inclusive = v.punct(start + 3, b'=');
        if start + 4 + usize::from(inclusive) == end
            && v.kind(start) == Some(K::Int) && v.kind(end - 1) == Some(K::Int)
        {
            if let (Some(lo), Some(hi)) = (parse_uint_lit(v.str_at(start)), parse_uint_lit(v.str_at(end - 1))) {
                return hi.saturating_sub(lo).saturating_add(u64::from(inclusive)) <= 64;
            }
        }
    }
    if v.punct(start, b'&') {
        start += 1;
        start += usize::from(v.is_ident(start, "mut"));
    }
    if !v.punct(start, b'[') || v.closing(start) != Some(end - 1) {
        return false;
    }
    small_array(v.text, v.toks, v.match_pos, start, end - 1, 64)
}

#[cfg(test)]
mod tests {
    use super::RULE;
    use crate::rules::tests::{FILE, found, kinds, none};

    #[test]
    fn bare_piped_helper_runs_only_in_runtime_iteration() {
        let text = "fn has(k: K) -> bool { xs.iter().any(pred) }
            fn f() { comptime { loop { k |> has; } }
                for k in keys { k |> has; let f = has; k |> has::other; } }";
        assert_eq!(found(RULE.rule, text, FILE), [("helper-linear-scan", "has")]);
    }

    #[test]
    fn direct_calls_keep_the_receiver_and_arguments() {
        let text = "fn f() { for x in items { std::vec::Vec::contains(&xs, &x); slice::contains(xs, x); <[T]>::contains(xs, x); } }";
        assert_eq!(found(RULE.rule, text, FILE), [
            ("ufcs-linear-scan", "std::vec::Vec::contains(&xs, &x)"),
            ("ufcs-linear-scan", "slice::contains(xs, x)"),
            ("ufcs-linear-scan", "<[T]>::contains(xs, x)"),
        ]);
        assert_eq!(kinds(RULE.rule, "fn f() { for x in 0..=64 { Vec::contains(xs, x); } }"), ["ufcs-linear-scan"]);
        assert_eq!(kinds(RULE.rule, "fn f() { for x in xs.iter().take(65) { Vec::contains(xs, x); } }"), ["ufcs-linear-scan"]);
        assert_eq!(kinds(RULE.rule, "fn f() { for x in xs.iter().zip(0..=64) { Vec::contains(xs, x); } }"), ["ufcs-linear-scan"]);
    }

    #[test]
    fn resolves_forward_local_and_closure_calls_once() {
        let text = "
            fn f() {
                fn local(k: K) -> bool { Vec::contains(xs, k) }
                let lookup = move |k| xs.iter().position(|x| x == k);
                while more() { local(k); lookup(k); has_item(xs, x); }
            }
            fn has_item(xs: &[T], x: T) -> bool { xs.contains(&x) }";
        assert_eq!(found(RULE.rule, text, FILE), [
            ("helper-linear-scan", "local(k)"),
            ("helper-linear-scan", "lookup(k)"),
            ("helper-linear-scan", "has_item(xs, x)"),
        ]);
    }

    #[test]
    fn repeated_conditions_and_bounded_inner_loops() {
        let text = "fn f() {
            while Vec::contains(xs, k) { for i in 0..2 { has(i); } }
            for i in 0..2 { has(i); }
        }
        fn has(k: K) -> bool { xs.iter_mut().rev().any(pred) }";
        assert_eq!(found(RULE.rule, text, FILE), [
            ("ufcs-linear-scan", "Vec::contains(xs, k)"),
            ("helper-linear-scan", "has(i)"),
        ]);
    }

    #[test]
    fn same_named_fields_use_their_own_struct_types() {
        let text = "
            struct A { xs: Vec<K> }
            impl A {
                fn has(&self) -> bool { self.xs.contains(k) }
                fn run(&self) { loop { self.has(); } }
            }
            impl B {
                fn indexed(&self) -> bool { self.xs.contains(k) }
                fn run(&self) { loop { self.indexed(); } }
            }
            struct B { xs: HashSet<K> }";
        assert_eq!(found(RULE.rule, text, FILE), [("helper-linear-scan", "self.has()")]);
    }

    #[test]
    fn indexed_shadow_does_not_escape_its_block() {
        let nested = "fn has() -> bool { xs.contains(k) }
            fn outer(has: fn()) {
                fn inner() { loop { has(); } }
                loop { has(); }
            }";
        assert_eq!(found(RULE.rule, nested, FILE), [("helper-linear-scan", "has()")]);
        let text = "fn has(xs: &Vec<K>) -> bool {
            { let xs = HashSet::new(); xs.contains(k); }
            xs.contains(k)
        }
        fn f() { loop { has(xs); } }";
        assert_eq!(kinds(RULE.rule, text), ["helper-linear-scan"]);
    }

    #[test]
    fn resolve_the_innermost_visible_helper_and_restore_the_outer_one() {
        let text = "fn has() { xs.contains(k); }
            fn f() {
                loop { { fn has() {} has(); } has(); }
                let has = || false;
                loop { has(); }
                let has = || xs.contains(k);
                loop { has(); }
            }";
        assert_eq!(kinds(RULE.rule, text), ["helper-linear-scan"; 2]);
    }

    #[test]
    fn searches_and_iterator_scans() {
        let text = "
            fn by_id() -> Result<T, E> { while more() { if hit() { return Ok(x); } } Err(E) }
            fn has() -> bool { for item in items { if hit(item) { return true; } } false }
            fn any() -> bool { xs.iter().any(pred) }
            fn last() { xs.rposition(pred); }
            fn first() { xs.into_iter().find(pred); }
            fn mapped() { xs.iter().find_map(mapper); }
            fn scan() { xs.scan_for(x); }
            fn f() { loop { by_id(); has(); any(); last(); first(); mapped(); scan(); } }";
        assert_eq!(kinds(RULE.rule, text), ["helper-linear-scan"; 7]);
    }

    #[test]
    fn method_receiver_and_qualified_associated_calls() {
        let text = "
            impl Table {
                fn find_entry(&self, k: K) -> Option<usize> {
                    for (i, e) in self.entries.iter().enumerate() { if e.k == k { return Some(i); } }
                    None
                }
                fn layout_of(&self, id: FieldId) -> Option<Layout> {
                    for item in &self.items { if item.id == id { return Some(item.layout); } }
                    None
                }
                fn has(xs: &[K], k: K) -> bool { xs.contains(&k) }
                fn run(&self) { for f in fields {
                    self.find_entry(k); Self::find_entry(self, k); Table::find_entry(self, k); self.layout_of(f.ty);
                    Table::has(xs, k);
                } }
            }";
        assert_eq!(found(RULE.rule, text, FILE), [
            ("helper-linear-scan", "self.find_entry(k)"),
            ("helper-linear-scan", "Self::find_entry(self, k)"),
            ("helper-linear-scan", "Table::find_entry(self, k)"),
            ("helper-linear-scan", "self.layout_of(f.ty)"),
            ("helper-linear-scan", "Table::has(xs, k)"),
        ]);
    }

    #[test]
    fn bounded_and_justified_loops() {
        none(RULE.rule, &[
            "fn f() { Vec::contains(xs, x); }",
            "fn f() { quote! { for x in xs { Vec::contains(xs, x); } } }",
            "fn f() { loop { stringify!(Vec::contains(xs, x)); } }",
            "fn f() { for x in items { slice::contains(&[1, 2], x); } }",
            "fn f() { for i in 0..64 { Vec::contains(xs, i); } }",
            "fn f() { for i in (0u8..=63u8).rev() { Vec::contains(xs, i); } }",
            "fn f() { for i in [a, b, c] { Vec::contains(xs, i); } }",
            "fn f() { for i in &[0; 4] { Vec::contains(xs, i); } }",
            "fn f() { for i in xs.iter().take(64).enumerate() { Vec::contains(xs, i); } }",
            "fn f() { for i in (0..8).zip(xs.iter()) { Vec::contains(xs, i); } }",
            "fn f() { for i in xs.iter().zip(0..8) { Vec::contains(xs, i); } }",
            "fn f() { for i in xs.iter().zip([a, b]) { Vec::contains(xs, i); } }",
            "fn f() { // complexity-proof: disjoint\n for i in ids { Vec::contains(xs, i); } }",
            "fn f() { // nested-linear-scan: disjoint\n while more() { slice::contains(xs, i); } }",
            "fn has(x: K) -> bool { xs.contains(x) } fn f() { for i in 0..8 { has(i); } has(x); }",
        ]);
    }

    #[test]
    fn reject_non_scans_and_unrelated_helpers() {
        none(RULE.rule, &[
            "fn has(xs: &HashSet<K>) -> bool { xs.contains(k) } fn f() { loop { has(xs); } }",
            "fn has() -> bool { let xs = HashSet::new(); xs.contains(k) } fn f() { loop { has(); } }",
            "fn f(xs: &HashSet<K>) { let has = |k| xs.contains(k); loop { has(k); } }",
            "fn make() { register(|| xs.contains(k)); } fn f() { loop { make(); } }",
            "struct S { seen: BitSet } impl S { fn has(&self) -> bool { self.seen.contains(k) } fn f(&self) { loop { self.has(); } } }",
            "impl S { fn has(&self) -> bool { self.seen.contains(k) } fn f(&self) { loop { self.has(); } } } struct S { seen: BitSet }",
            "impl S { fn has(&self) -> bool { self.set.contains(k) } fn f(&self) { loop { self.has(); } } }",
            "fn has(x: K) -> bool { (a..b).contains(x) || [a, b].contains(x) } fn f() { loop { has(x); } }",
            r#"fn has() -> bool { s.contains("foo") || s.contains('a') } fn f() { loop { has(); } }"#,
            "fn emit() { for x in xs { visit(x); } } fn f() { loop { emit(); } }",
            "fn has() -> bool { for x in 0..8 { if pred(x) { return true; } } false } fn f() { loop { has(); } }",
            "fn a() { let f = |x| xs.contains(x); } fn b() { loop { f(x); } }",
            "fn a() { fn f() { xs.contains(x); } } fn b() { loop { f(); } }",
            "fn has() { xs.contains(k); } fn f(has: fn()) { loop { has(); } }",
            "fn f() { let has = other; loop { has(); } } fn has() { xs.contains(k); }",
            "fn has() -> bool { xs.contains(k) } fn f() { loop { self.has(); } }",
            "fn has() -> bool { xs.contains(k) } fn mid() -> bool { has() } fn f() { loop { mid(); } }",
            "fn offset() -> u64 { cursor.position() } fn f() { loop { offset(); } }",
            "fn has() -> bool { [1, 2].iter().any(pred) } fn f() { loop { has(); } }",
            "impl A { fn has(&self) -> bool { xs.contains(k) } } fn f() { loop { other.has(); } }",
            "impl A { fn has() -> bool { xs.contains(k) } } fn f() { loop { has(); } }",
            "impl A { fn has(&self) -> bool { xs.contains(k) } } impl B { fn f(&self) { loop { self.has(); } } }",
        ]);
    }
}
