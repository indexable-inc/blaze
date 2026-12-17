//! `ambiguous_positional_args` inspects signatures visible in the current lint unit.
//! For calls with two or more adjacent same-typed parameters it suggests Blaze
//! 2026.11 named-argument labels (`name: arg`). Match bare functions separately
//! from `self` calls within one inherent impl. Require a unique name and arity.

use blaze_own::{Alloc, cap::Vec};

use super::{
    ClosureBounds, Kind, Module, View, closure_expression_start, code_tokens,
    find_loop_body_open, func_scan, item_terminator, module_scopes, parameter_list,
    capability_shadowed::{each_arm, each_part, each_pattern_name, top_colon},
    replacement, scope_track, thread_bound_cache::field_separator,
};
use crate::engine::{Cand, K, Plan};
use crate::{Arg, Rule, Span, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::AmbiguousPositionalArgs,
    template: Template::AmbiguousPositionalArgs,
    name: "ambiguous-positional-args",
    lint: "ambiguous_positional_args",
    version: 7,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "ambiguous-positional-args",
        message: "Swapping this positional argument with its neighbor still type-checks because their parameter types are identical. Blaze 2026.11 requires explicit `name: value` labels for both.",
    }],
};

struct Signature<'a> {
    name: &'a str,
    decl: usize,
    first: usize,
    end: usize,
    has_self: bool,
    scope: core::ops::Range<usize>,
    parent: Option<usize>,
}

impl<'a> Signature<'a> {
    fn key(&self) -> (&'a str, bool, usize, usize) {
        (self.name, self.has_self, self.scope.start, self.end - self.first)
    }
}

/// Calls arrive in token order. Each name has its own stack of visible
/// declarations, so sibling modules cost one push and pop per signature.
struct Declarations<'a> {
    key: (&'a str, bool),
    next: usize,
    active: Option<usize>,
    shadow: Option<usize>,
}

impl Declarations<'_> {
    fn shadowed(active: &mut Option<usize>, shadows: &[Shadow<'_>], at: usize, sig: &Signature<'_>) -> bool {
        while let Some(shadow) = active.and_then(|index| shadows.get(index)) {
            if at < shadow.end {
                // A local function beats a glob even in the same block.
                // An explicit binding requires a strictly nested function.
                return match shadow.kind {
                    ShadowKind::Binding => sig.scope.start <= shadow.start || sig.scope.end > shadow.end,
                    ShadowKind::Item => sig.scope.start <= shadow.start,
                    ShadowKind::Glob => !(shadow.start..shadow.end).contains(&sig.decl),
                    ShadowKind::Method => sig.scope.start == shadow.start,
                };
            }
            *active = shadow.parent;
        }
        false
    }

    fn visible_scope(&mut self, signatures: &mut [Signature<'_>], at: usize) -> Option<usize> {
        while let Some(sig) = signatures.get_mut(self.next) {
            if (sig.name, sig.has_self) != self.key || sig.scope.start > at {
                break;
            }
            if sig.scope.end > at {
                sig.parent = self.active;
                self.active = Some(self.next);
            }
            self.next += 1;
        }
        while let Some(index) = self.active {
            let sig = signatures.get(index)?;
            if sig.scope.contains(&at) {
                return Some(sig.scope.start);
            }
            self.active = sig.parent;
        }
        None
    }
}

struct Parameter {
    name: usize,
    ambiguous: bool,
}

#[derive(Clone, Copy)]
enum Owner {
    Inherent,
    Trait,
}

pub(super) fn check(
    view: &View<'_, '_>,
    cands: &mut Vec<Cand>,
    fix_buf: &mut Vec<u8>,
) using alloc: Alloc<'_> {
    if !view.scope.blaze_edition {
        return;
    }
    let mut signatures = Vec::new();
    let mut params = Vec::new();
    let mut blocks: Vec<(usize, usize, Option<Owner>)> = Vec::new();
    let mut type_end = 0;
    let mut non_calls: Vec<core::ops::Range<usize>> = Vec::new();
    let mut closures = ClosureBounds::new();
    let mut associated: Vec<(usize, Owner)> = Vec::new();
    let mut shadows = Vec::new();
    let mut in_use = false;
    let local = super::local_macro_masks(view);
    for i in code_tokens(view, &local) {
        if i < type_end {
            continue;
        }
        while blocks.last().is_some_and(|&(_, end, _)| i >= end) {
            let _ = blocks.pop();
        }
        let (start, limit, owner) = blocks.last().copied().unwrap_or((0, view.len(), None));
        let assoc = owner.is_some() || (blocks.is_empty() && view.scope.assoc);
        if in_use {
            // Braces in a use tree group imports without opening scopes.
            in_use = !view.punct(i, b';');
            if matches!(view.kind(i + 1), Some(K::P(b',' | b'}' | b';'))) {
                if view.punct(i, b'*') {
                    shadows.push(Shadow { name: "*", kind: ShadowKind::Glob, start, end: limit, parent: None });
                } else if let Some(name) = view.path_ident(i) {
                    shadows.push(Shadow { name, kind: ShadowKind::Item, start, end: limit, parent: None });
                }
            }
            continue;
        }
        if view.is_ident(i, "use") && !view.punct(i + 1, b'<') {
            in_use = true;
            continue;
        }
        if view.punct(i, b'{') {
            let owner = associated.last().and_then(|&(open, kind)| (open == i).then_some(kind));
            blocks.push((i, view.closing(i).unwrap_or(view.len()), owner));
            continue;
        }
        // Local items are visible throughout their block, even before the
        // declaration. A const generic parameter belongs to its own item.
        if matches!(view.ident(i), Some("const" | "static" | "struct"))
            && !matches!(view.kind(i.saturating_sub(1)), Some(K::P(b'<' | b',')))
        {
            let at = i + 1 + usize::from(view.is_ident(i, "static") && view.is_ident(i + 1, "mut"));
            let local_item = !blocks.is_empty() && !assoc;
            let defines_value = if view.is_ident(i, "struct") {
                // Tuple structs introduce constructors in the value namespace.
                local_item && parameter_list(view, at + 1).is_some()
            } else {
                let colon = at + 1;
                if !view.punct(colon, b':') || view.colons(colon) || view.path_ident(at).is_none() {
                    continue;
                }
                // Associated type equalities inside generic arguments are
                // still in the type. Only a top-level '=' starts the value.
                if let Some(semi) = func_scan::find_stmt_semi(view, colon + 1, limit) {
                    if let Some(eq) = field_separator(view, colon + 1, semi, b'=') {
                        type_end = eq;
                        non_calls.push(colon..eq);
                    }
                }
                local_item
            };
            if defines_value {
                if let Some(name) = view.path_ident(at) {
                    shadows.push(Shadow { name, kind: ShadowKind::Item, start, end: limit, parent: None });
                }
            }
        }
        // Keep the constructor shadow above, but exclude the declaration
        // from both scans. Tuple structs end at a semicolon, braced types
        // include every nested group up to the matching body close.
        if matches!(view.ident(i), Some("enum" | "struct" | "union")) && view.path_ident(i + 1).is_some() {
            if let Some(body) = item_terminator(view, i + 2, false) {
                type_end = if view.punct(body, b'{') { view.closing(body).unwrap_or(limit) } else { body };
                non_calls.push(i + 1..type_end);
            }
            continue;
        }
        // Leave the opening brace visible for associated items and executable bodies.
        let assoc_item = view.is_ident(i, "trait") || (view.is_ident(i, "impl")
            && (i == 0 || matches!(view.str_at(i - 1), "{" | "}" | "]" | ";" | "unsafe" | "default" | "const")));
        if assoc_item || view.is_ident(i, "where")
            || (view.is_ident(i, "type") && view.path_ident(i + 1).is_some())
        {
            if let Some(end) = item_terminator(view, i + 1, false) {
                type_end = end;
                non_calls.push(i..end);
                if assoc_item && view.punct(end, b'{') {
                    // Inherent methods can take precedence over trait methods on self.
                    let owner = if view.is_ident(i, "impl") && super::implemented_trait(view, i).is_none() {
                        Owner::Inherent
                    } else {
                        Owner::Trait
                    };
                    associated.push((end, owner));
                }
            }
            continue;
        }
        // Bounds also occur in expression type arguments and casts.
        if matches!(view.ident(i), Some("impl" | "dyn")) {
            type_end = bounds_end(view, i + 1, limit);
            non_calls.push(i..type_end);
            continue;
        }
        if !view.is_ident(i, "fn") {
            bindings(view, i, limit, &mut closures, &mut shadows, &mut non_calls);
            continue;
        }
        let Some(name) = view.path_ident(i + 1) else { continue };
        let Some((open, close)) = parameter_list(view, i + 2) else { continue };
        let Some(body) = item_terminator(view, close + 1, true) else { continue };
        // Even unsupported parameter patterns and bodyless declarations
        // can have parenthesized bounds anywhere in their signature.
        type_end = body;
        non_calls.push(i..body);
        if let Some(end) = view.closing(body) {
            each_part(view, open + 1, close, |from, to| {
                with alloc = alloc {
                    bind(view, from, top_colon(view, from, to).unwrap_or(to), body, end, &mut shadows);
                }
            });
        }
        let first = params.len();
        let Some(has_self) = parameters(view, open, close, &mut params) else {
            params.truncate(first);
            // An unsupported pattern may hide a competing signature.
            if (open + 1..close).any(|at| view.is_ident(at, "self")) {
                shadows.push(Shadow { name, kind: ShadowKind::Method, start, end: limit, parent: None });
            } else if !assoc {
                shadows.push(Shadow { name, kind: ShadowKind::Item, start, end: limit, parent: None });
            }
            continue;
        };
        if (has_self && !matches!(owner, Some(Owner::Inherent))) || (!has_self && assoc) {
            params.truncate(first);
            continue;
        }
        let scope = start..limit;
        signatures.push(Signature { name, decl: i, first, end: params.len(), has_self, scope, parent: None });
    }
    closures.free();
    blocks.clear();
    signatures.sort_unstable_by_key(Signature::key);
    let mut names: Vec<Declarations<'_>> = Vec::new();
    for (next, sig) in signatures.iter().enumerate() {
        let key = (sig.name, sig.has_self);
        if !names.last().is_some_and(|entry| entry.key == key) {
            names.push(Declarations { key, next, active: None, shadow: None });
        }
    }
    let mut args = Vec::new();
    if params.iter().any(|p| p.ambiguous) {
        // Activate bindings in scope order, so an initializer can call the
        // original function even when it contains its own nested bindings.
        let modules = module_scopes(view);
        shadows.sort_unstable_by_key(|shadow| (shadow.start, core::cmp::Reverse(shadow.end)));
        let mut pending = 0;
        let mut glob = None;
        let mut macro_end = 0;
        // A match discovers all its arm patterns before we visit nested bindings.
        non_calls.sort_unstable_by_key(|range| range.start);
        let mut excluded = non_calls.iter().peekable();
        let mut bodies = associated.iter().copied().peekable();
        for i in code_tokens(view, &local) {
            // A nested impl or trait changes the meaning of self even if it
            // declares no method with this name.
            while blocks.last().is_some_and(|&(_, end, _)| i >= end) {
                let _ = blocks.pop();
            }
            if let Some((open, owner)) = bodies.next_if(|&(open, _)| open == i) {
                blocks.push((open, view.closing(open).unwrap_or(view.len()), Some(owner)));
            }
            // Preserve the outer invocation's boundary across nested macros.
            if i >= macro_end {
                if let Some(end) = super::macro_input_end(view, i) {
                    macro_end = end + 1;
                }
            }
            while excluded.peek().is_some_and(|range| i >= range.end) {
                let _ = excluded.next();
            }
            if excluded.peek().is_some_and(|range| range.contains(&i)) {
                continue;
            }
            while let Some(shadow) = shadows.get_mut(pending).filter(|shadow| shadow.start <= i) {
                if matches!(shadow.kind, ShadowKind::Glob) {
                    shadow.parent = glob.replace(pending);
                } else {
                    let key = (shadow.name, matches!(shadow.kind, ShadowKind::Method));
                    let first = names.partition_point(|entry| entry.key < key);
                    if let Some(entry) = names.get_mut(first).filter(|entry| entry.key == key) {
                        shadow.parent = entry.shadow.replace(pending);
                    }
                }
                pending += 1;
            }
            let Some(name) = view.path_ident(i) else { continue };
            if scope_track::is_decl_name(view, i) || (i > 0 && view.is_ident(i - 1, "fn"))
                || (i >= 2 && view.colons(i - 2)) || view.after_pipe(i) || view.safety_allowed(i, RULE.rule)
            {
                continue;
            }
            let mut open = i + 1;
            if view.colons(open) && view.punct(open + 2, b'<') {
                let Some(close) = scope_track::matching_angle_close(view, open + 2) else { continue };
                open = close + 1;
            }
            if !view.punct(open, b'(') {
                continue;
            }
            let method = scope_track::is_method_at(view, i);
            if method && (i < 2 || !view.is_ident(i - 2, "self")) {
                continue;
            }
            let first = names.partition_point(|entry| entry.key < (name, method));
            let Some(group) = names.get_mut(first) else { continue };
            if group.key != (name, method) {
                continue;
            }
            let Some(scope) = group.visible_scope(&mut signatures, i) else { continue };
            if method && !matches!(blocks.last(), Some((start, _, Some(Owner::Inherent))) if *start == scope) {
                continue;
            }
            args.clear();
            if arguments(view, open, &mut args).is_none() {
                continue;
            }
            let key = (name, method, scope, args.len());
            let at = signatures.partition_point(|sig| sig.key() < key);
            let Some(sig) = signatures.get(at).filter(|sig| sig.key() == key) else { continue };
            let hidden_free = !method && (modules.get(sig.decl) != modules.get(i)
                || Declarations::shadowed(&mut glob, &shadows, i, sig));
            if hidden_free || Declarations::shadowed(&mut group.shadow, &shadows, i, sig) {
                continue;
            }
            if signatures.get(at + 1).is_some_and(|next| next.key() == key) {
                continue;
            }
            let Some(formals) = params.get(sig.first..sig.end) else { continue };
            // Separate insertion points allow nested calls to be fixed in a single apply_all.
            for (param, &range) in formals.iter().zip(args.iter()) {
                if let Some(range) = range.filter(|_| param.ambiguous) {
                    let insert = Span::new(range.start, range.start);
                    cands.push(Cand {
                        template: RULE.template,
                        range,
                        arg: Some(Arg::Int(0)),
                        plan: if i < macro_end {
                            Plan::None
                        } else {
                            replacement(fix_buf, insert, &[view.str_at(param.name), ": "])
                        },
                    });
                }
            }
        }
        modules.free();
    }
    blocks.free();
    associated.free();
    local.free();
    non_calls.free();
    shadows.free();
    args.free();
    names.free();
    params.free();
    signatures.free();
}

fn bounds_end(view: &View<'_, '_>, mut at: usize, limit: usize) -> usize {
    while at < limit {
        if view.punct(at, b'<') {
            let Some(close) = scope_track::matching_angle_close(view, at) else { break };
            at = close + 1;
        } else if view.punct(at, b'(') {
            let Some(close) = view.closing(at) else { break };
            at = close + 1;
        } else if view.colons(at) {
            at += 2;
        } else if view.path_ident(at).is_some() || matches!(view.kind(at), Some(K::Life | K::P(b'+' | b'?'))) {
            at += 1;
        } else {
            break;
        }
    }
    at
}

enum ShadowKind {
    Binding,
    Item,
    Glob,
    Method,
}

struct Shadow<'a> {
    name: &'a str,
    kind: ShadowKind,
    start: usize,
    end: usize,
    parent: Option<usize>,
}

fn bind<'a>(
    view: &View<'a, '_>, from: usize, to: usize, start: usize, end: usize, shadows: &mut Vec<Shadow<'a>>,
) using alloc: Alloc<'_> {
    each_pattern_name(view, from, to, |at| {
        if let Some(name) = view.path_ident(at) {
            with alloc = alloc {
                shadows.push(Shadow { name, kind: ShadowKind::Binding, start, end, parent: None });
            }
        }
    });
}

fn bindings<'a>(
    view: &View<'a, '_>, i: usize, limit: usize, closures: &mut ClosureBounds, shadows: &mut Vec<Shadow<'a>>,
    non_calls: &mut Vec<core::ops::Range<usize>>,
) using alloc: Alloc<'_> {
    if matches!(view.ident(i), Some("match" | "for" | "if" | "while")) {
        control_patterns(view, i, limit, |from, to, start, end| {
            with alloc = alloc {
                // Conditional let bindings expose just the pattern to the
                // name collector, but the annotation is also non-executable.
                let header_end = if view.punct(to, b':') && !view.colons(to) {
                    field_separator(view, to + 1, start, b'=').unwrap_or(to)
                } else {
                    to
                };
                non_calls.push(from..header_end);
                bind(view, from, to, start, end, shadows);
            }
        });
    } else if view.is_ident(i, "let") {
        if conditional_let(view, i) {
            return;
        }
        let Some(semi) = func_scan::find_stmt_semi(view, i + 1, limit) else { return };
        let Some(eq) = field_separator(view, i + 1, semi, b'=') else { return };
        non_calls.push(i + 1..eq);
        bind(view, i + 1, top_colon(view, i + 1, eq).unwrap_or(eq), semi, limit, shadows);
    } else if let Some((body, last)) = closures.at(view, i, limit) {
        non_calls.push(i..body);
        each_part(view, i + 1, body - 1, |from, to| {
            with alloc = alloc {
                bind(view, from, top_colon(view, from, to).unwrap_or(to), body, last + 1, shadows);
            }
        });
    }
}

pub(super) fn conditional_let(view: &View<'_, '_>, i: usize) -> bool {
    (i > 0 && matches!(view.ident(i - 1), Some("if" | "while")))
        || (i >= 2 && view.pair(i - 2, b'&', b'&'))
}

/// Visit each control-flow pattern and its visibility interval, both half-open.
pub(super) fn control_patterns(
    view: &View<'_, '_>, i: usize, limit: usize, mut pattern: impl FnMut(usize, usize, usize, usize),
) {
    if view.is_ident(i, "match") {
        each_arm(view, i, limit, |from, to, end| {
            pattern(from, to, to, end);
            if view.is_ident(to, "if") {
                condition_patterns(view, to + 1, end, end, &mut pattern);
            }
        });
    } else if func_scan::is_for_loop_start(view, i)
        || (i > 0 && view.is_ident(i - 1, "inline") && view.is_ident(i, "for"))
    {
        let Some(open) = find_loop_body_open(view, i + 1) else { return };
        let Some(end) = view.closing(open) else { return };
        if let Some(to) = func_scan::find_for_in_kw(view, i, open) {
            pattern(i + 1, to, open, end);
        }
    } else if matches!(view.ident(i), Some("if" | "while")) {
        let Some(open) = find_loop_body_open(view, i + 1) else { return };
        let Some(end) = view.closing(open) else { return };
        condition_patterns(view, i + 1, open, end, pattern);
    }
}

/// Each successful let is visible in subsequent operands and the body.
/// A guard ends at its top-level arrow, even for a block-valued arm.
fn condition_patterns(
    view: &View<'_, '_>, mut from: usize, limit: usize, end: usize,
    mut pattern: impl FnMut(usize, usize, usize, usize),
) {
    let mut at = from;
    while at <= limit {
        let done = at == limit || view.pair(at, b'=', b'>');
        if done || view.pair(at, b'&', b'&') {
            if view.is_ident(from, "let") {
                let Some(eq) = field_separator(view, from + 1, at, b'=').filter(|&eq| eq < at) else { return };
                pattern(from + 1, top_colon(view, from + 1, eq).unwrap_or(eq), at, end);
            }
            if done {
                return;
            }
            at += 2;
            from = at;
        } else if view.colons(at) && view.punct(at + 2, b'<') {
            let Some(close) = scope_track::matching_angle_close(view, at + 2) else { return };
            at = close + 1;
        } else {
            at = view.closing(at).unwrap_or(at) + 1;
        }
    }
}

/// Compare tokens without trivia or lifetimes. A unique borrow can be spelled
/// either `&mut` or `&uniq`, while a shared borrow remains a distinct type.
fn normalized<'a, 'u>(view: &'a View<'u, '_>, ty: core::ops::Range<usize>) -> impl Iterator<Item = &'u str> + 'a {
    ty.filter_map(move |i| {
        if view.kind(i) == Some(K::Life) {
            None
        } else if view.is_ident(i, "uniq") {
            Some("mut")
        } else {
            Some(view.str_at(i))
        }
    })
}

fn parameters(
    view: &View<'_, '_>, open: usize, close: usize, params: &mut Vec<Parameter>,
) -> Option<bool> using alloc: Alloc<'_> {
    let mut at = open + 1;
    let mut receiver = false;
    let mut previous: Option<core::ops::Range<usize>> = None;
    while at < close {
        let end = field_separator(view, at, close, b',')?;
        let mut head = at;
        if view.punct(head, b'&') {
            head += 1;
            head += usize::from(view.kind(head) == Some(K::Life));
        }
        head += usize::from(matches!(view.ident(head), Some("mut" | "uniq")));
        if at == open + 1 && view.is_ident(head, "self") && (head + 1 == end || view.punct(head + 1, b':')) {
            receiver = true;
        } else {
            let name = at + usize::from(matches!(view.ident(at), Some("mut" | "uniq")));
            view.path_ident(name)?;
            if view.is_ident(name, "_") || !view.punct(name + 1, b':') || name + 2 >= end {
                return None;
            }
            let ty = name + 2..end;
            let ambiguous = previous.is_some_and(|prev| normalized(view, prev).eq(normalized(view, ty.clone())));
            if ambiguous {
                params.last_mut()?.ambiguous = true;
            }
            params.push(Parameter { name, ambiguous });
            previous = Some(ty);
        }
        at = end + 1;
    }
    Some(receiver)
}

/// One entry per argument. Skip only the closure header so commas in parameter
/// lists stay grouped and bitwise and logical operators remain ordinary tokens.
fn arguments(view: &View<'_, '_>, open: usize, args: &mut Vec<Option<Span>>) -> Option<()> using alloc: Alloc<'_> {
    let close = view.closing(open)?;
    let mut at = open + 1;
    while at < close {
        let mut end = at;
        while end < close && !view.punct(end, b',') {
            if matches!(view.kind(end), Some(K::P(b'(' | b'[' | b'{'))) {
                end = view.closing(end)?;
            } else if view.punct(end, b'<') {
                if end >= 2 && view.colons(end - 2) {
                    end = scope_track::matching_angle_close(view, end)?;
                } else if end == at || matches!(view.str_at(end - 1),
                    "(" | "," | "[" | "{" | "=" | "&" | ":" | "|" | "!" | "+" | "-" | "*" | "/" | "%" | "^"
                    | "mut" | "uniq" | "return" | "break" | "yield"
                ) {
                    // A qualified path owns its generic commas. Leave comparisons alone.
                    if let Some(last) = scope_track::matching_angle_close(view, end)
                        .filter(|&last| last < close && view.colons(last + 1))
                    {
                        end = last;
                    }
                }
            } else if let Some(body) = closure_expression_start(view, end, close) {
                end = body;
                continue;
            }
            end += 1;
        }
        if at == end || end > close {
            return None;
        }
        let labeled = view.path_ident(at).is_some() && view.punct(at + 1, b':') && !view.colons(at + 1);
        args.push((!labeled).then(|| view.span(at, end - 1)));
        at = end + 1;
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::RULE;
    use crate::rules::tests::{FILE, assert_fix, found};
    use crate::{Scope, TestBits};

    #[test]
    fn fixes_only_the_ambiguous_unlabeled_positions() {
        for (text, expected) in [
            ("fn Pair(x: T, y: T) { match e { Pair(a, b) => { let Pair(c, d) = Pair(a, b); } Pair(e, f) => () } }",
             "fn Pair(x: T, y: T) { match e { Pair(a, b) => { let Pair(c, d) = Pair(x: a, y: b); } Pair(e, f) => () } }"),
            ("fn Pair(a: u8, b: u8) {} enum E<T> { Pair(T, T) } fn f() { Pair(1, 2) }",
             "fn Pair(a: u8, b: u8) {} enum E<T> { Pair(T, T) } fn f() { Pair(a: 1, b: 2) }"),
            ("fn rect(width: u32, height: u32) {} fn f() { rect(10, 20) }",
             "fn rect(width: u32, height: u32) {} fn f() { rect(width: 10, height: 20) }"),
            ("fn f(a: u8, b: u8) {} fn g() { f(<Pair<u8, u16> as Trait>::VALUE, 0); }",
             "fn f(a: u8, b: u8) {} fn g() { f(a: <Pair<u8, u16> as Trait>::VALUE, b: 0); }"),
            ("fn f(a: T, b: T) {} fn g() { f(&x, &<Pair<A, B> as Trait>::VALUE); }",
             "fn f(a: T, b: T) {} fn g() { f(a: &x, b: &<Pair<A, B> as Trait>::VALUE); }"),
            ("impl S { fn connect(&uniq self, host: &str, path: &str) {} fn run(&uniq self) { self.connect(h, Path::ROOT); } }",
             "impl S { fn connect(&uniq self, host: &str, path: &str) {} fn run(&uniq self) { self.connect(host: h, path: Path::ROOT); } }"),
            ("fn f() { copy(x, pair(a,b), true) } fn copy(src: usize, dst: usize, ok: bool) {}",
             "fn f() { copy(src: x, dst: pair(a,b), true) } fn copy(src: usize, dst: usize, ok: bool) {}"),
            ("fn f(x: u8, y: u8) { f(a | b, c); f(a || b, c) }",
             "fn f(x: u8, y: u8) { f(x: a | b, y: c); f(x: a || b, y: c) }"),
            ("fn f(x: T, y: T) { f(move |a,b| a | b, |c,d| c + d) }",
             "fn f(x: T, y: T) { f(x: move |a,b| a | b, y: |c,d| c + d) }"),
            ("fn f(x: T, y: T) { f(|g| |a,b| g(a,b), h) }",
             "fn f(x: T, y: T) { f(x: |g| |a,b| g(a,b), y: h) }"),
            ("fn f(a: T,b: T) { { f(1,2); fn f(x: T,y: T) {} } f(3,4) }",
             "fn f(a: T,b: T) { { f(x: 1,y: 2); fn f(x: T,y: T) {} } f(a: 3,b: 4) }"),
            ("mod m { fn f(a: T,b: T) { f(1,2) } } mod n { fn f(x: T,y: T) { f(3,4) } }",
             "mod m { fn f(a: T,b: T) { f(a: 1,b: 2) } } mod n { fn f(x: T,y: T) { f(x: 3,y: 4) } }"),
            ("fn f(a: T,b: T) { if let Some(f) = f(1,2) && f(3,4) { f(5,6) } f(7,8) }",
             "fn f(a: T,b: T) { if let Some(f) = f(a: 1,b: 2) && f(3,4) { f(5,6) } f(a: 7,b: 8) }"),
            ("fn f(a: T,b: T) { call(|f| move |x,y| f(x,y), f(1,2)) }",
             "fn f(a: T,b: T) { call(|f| move |x,y| f(x,y), f(a: 1,b: 2)) }"),
            ("fn f(x:T,y:T) { { f(1,2); use E::{A,*}; } f(3,4) }",
             "fn f(x:T,y:T) { { f(1,2); use E::{A,*}; } f(x: 3,y: 4) }"),
            ("fn g() { use E::*; f(1,2); fn f(x:T,y:T) {} }",
             "fn g() { use E::*; f(x: 1,y: 2); fn f(x:T,y:T) {} }"),
            ("impl S { fn m(&self, x: u32, y: u32) { self.m(x: 1, 2) } }",
             "impl S { fn m(&self, x: u32, y: u32) { self.m(x: 1, y: 2) } }"),
            ("impl S { fn m<T>(&self, x: T, y: T) { self.m::<T>(1,2); m(1,2) } } fn m(a: T, b: T) {}",
             "impl S { fn m<T>(&self, x: T, y: T) { self.m::<T>(x: 1,y: 2); m(a: 1,b: 2) } } fn m(a: T, b: T) {}"),
            ("fn f(x: &'a str, y: &str, a: &mut T, b: &'b uniq T) { f(p,q,r,s) }",
             "fn f(x: &'a str, y: &str, a: &mut T, b: &'b uniq T) { f(x: p,y: q,a: r,b: s) }"),
            ("fn f(x: T,y: T) { { let f = f(a,b); f(a,b) } f(a,b) }",
             "fn f(x: T,y: T) { { let f = f(x: a,y: b); f(a,b) } f(x: a,y: b) }"),
            ("fn add(a: T,b: T) { add(add(x,y),z) }",
             "fn add(a: T,b: T) { add(a: add(a: x,b: y),b: z) }"),
            ("fn f(a: T,b: T) {} fn g() { let c = |f| f(1,2); if let Some(f) = opt { f(1,2) } f(1,2) }",
             "fn f(a: T,b: T) {} fn g() { let c = |f| f(1,2); if let Some(f) = opt { f(1,2) } f(a: 1,b: 2) }"),
        ] {
            assert!(found(RULE.rule, text, FILE).is_empty());
            let test = Scope::file(TestBits::ATTR, false, false).in_blaze_edition();
            assert!(!found(RULE.rule, text, test).is_empty());
            assert_fix(RULE.rule, text, expected);
            assert!(found(RULE.rule, expected, FILE.in_blaze_edition()).is_empty());
        }
    }

    #[test]
    fn methods_require_self_in_the_declaring_impl() {
        for text in [
            "impl S { fn insert(&self, row: usize, col: usize) {} } fn g(s: &mut String) { s.insert(0, 'x'); }",
            "impl S { fn insert(&self, row: usize, col: usize) { other.insert(0, 'x'); } }",
            "impl S { fn m(&self,x:T,y:T) {} } impl U { fn g(&self) { self.m(1,2) } }",
            "impl S { fn m(&self,x:T,y:T) { impl U { fn g(&self) { self.m(1,2) } } } }",
            "trait T { fn m(&self,x:T,y:T); fn g(&self) { self.m(1,2) } }",
            "trait T { fn m(&self, row: usize, col: usize); } impl T for S { fn m(&self, row: usize, col: usize) { self.m(0, 'x'); } }",
        ] {
            assert!(found(RULE.rule, text, FILE.in_blaze_edition()).is_empty(), "{text}");
        }
    }

    #[test]
    fn evaluated_macro_inputs_are_diagnostic_only() {
        let rule = RULE.rule;
        for text in [
            "fn f(x: u8, y: u8) { vec![f(1, 2)] }",
            "fn f(x: u8, y: u8) { crate::vec![f(1, 2)] }",
            "fn f(x: u8, y: u8) { assert_eq!(dbg!(0), f(1, 2)) }",
        ] {
            assert_eq!(found(rule, text, FILE.in_blaze_edition()), [(rule.name(), "1"), (rule.name(), "2")]);
            assert_fix(rule, text, text);
        }
        assert_fix(
            rule,
            "fn f(x:T,y:T) { vec![f(1,2)]; f(3,4) }",
            "fn f(x:T,y:T) { vec![f(1,2)]; f(x: 3,y: 4) }",
        );
    }

    #[test]
    fn nearest_item_wins_inside_an_outer_binding() {
        assert_fix(
            RULE.rule,
            "fn f(a:T,b:T) { { f(1,2); struct f<T>(T,T); } f(3,4) }",
            "fn f(a:T,b:T) { { f(1,2); struct f<T>(T,T); } f(a: 3,b: 4) }",
        );
        assert_fix(
            RULE.rule,
            "fn f(a:T,b:T) { match x { true if let Some(f) = f(1,2) && f(3,4) => f(5,6), false => f(7,8) } }",
            "fn f(a:T,b:T) { match x { true if let Some(f) = f(a: 1,b: 2) && f(3,4) => f(5,6), false => f(a: 7,b: 8) } }",
        );
        assert_fix(
            RULE.rule,
            "fn f(a:T,b:T) { { f(1,2); const f: fn(T,T) = other; } f(3,4) }",
            "fn f(a:T,b:T) { { f(1,2); const f: fn(T,T) = other; } f(a: 3,b: 4) }",
        );
        assert_fix(
            RULE.rule,
            "fn f(x:T,y:T) { let f = g; { f(1,2); fn f(a:u8,b:u8) {} { let f = h; f(3,4) } f(5,6) } f(7,8) }",
            "fn f(x:T,y:T) { let f = g; { f(a: 1,b: 2); fn f(a:u8,b:u8) {} { let f = h; f(3,4) } f(a: 5,b: 6) } f(7,8) }",
        );
        assert_fix(
            RULE.rule,
            "fn f(x:T,y:T) { { f(1,2); use other::{g as f}; } { use other::f as g; f(3,4) } }",
            "fn f(x:T,y:T) { { f(1,2); use other::{g as f}; } { use other::f as g; f(x: 3,y: 4) } }",
        );
        assert_fix(
            RULE.rule,
            "fn f(x:T,y:T) { if let Some(f) = { f(1,2) } && f(3,4) { f(5,6) } f(7,8) }",
            "fn f(x:T,y:T) { if let Some(f) = { f(x: 1,y: 2) } && f(3,4) { f(5,6) } f(x: 7,y: 8) }",
        );
        assert_fix(
            RULE.rule,
            "fn f(x:T,y:T) { call(|f| { value }?.map::<A,B>(|_| f(1,2)), f(3,4)) }",
            "fn f(x:T,y:T) { call(|f| { value }?.map::<A,B>(|_| f(1,2)), f(x: 3,y: 4)) }",
        );
    }

    #[test]
    fn parenthesized_bounds_are_not_calls() {
        for text in [
            "fn Fn(a: u8, b: u8) {} fn g<T: Fn(u8, u8)>(_: T) {}",
            "fn FnMut(a: T,b: T) {} fn g<T>() where T: FnMut(u8,u8) {}",
            "fn FnOnce(a: T,b: T) {} fn g(_: impl FnOnce(u8,u8)) -> impl FnOnce(u8,u8) {}",
            "fn Name(a: T,b: T) {} trait A: Name(T,T) { fn g<T>() where T: Name(T,T); }",
            "fn Name(a: T,b: T) {} impl<T: Name(T,T)> A for S<T> where T: Name(T,T) {}",
            "fn Name(a: T,b: T) {} type A = Box<dyn Name(T,T)>;",
            "fn Name(a: T,b: T) {} fn g() { let f: &dyn Name(T,T) = x; }",
            "fn Fn(a: u8, b: u8) {} static S: &dyn Sync + Fn(u8, u8) = &g;",
            "fn Fn(a: u8, b: u8) {} const C: Box<dyn Iterator<Item = Box<dyn Sync + Fn(u8, u8)>>> = g;",
            "fn Fn(a: u8, b: u8) {} type F = impl Sync + Fn(u8, u8);",
            "fn Fn(a: u8, b: u8) {} fn g() { let f: &dyn Sync + Fn(u8, u8); }",
            "fn Fn(a: u8, b: u8) {} fn g() { if let f: [u8; Fn(1, 2)] = x {} }",
            "fn Fn(a: u8, b: u8) {} fn g() { h::<Box<dyn Sync + Fn(u8, u8)>>(); }",
        ] {
            assert!(found(RULE.rule, text, FILE.in_blaze_edition()).is_empty(), "{text}");
        }
        assert_fix(
            RULE.rule,
            "fn Fn(a:T,b:T) {} static mut S: &dyn Sync + Fn(T,T) = Fn(1,2);",
            "fn Fn(a:T,b:T) {} static mut S: &dyn Sync + Fn(T,T) = Fn(a: 1,b: 2);",
        );
        assert_fix(
            RULE.rule,
            "fn Name(a:T,b:T) {} impl S { fn g<T: Name(T,T)>() { Name(1,2) } }",
            "fn Name(a:T,b:T) {} impl S { fn g<T: Name(T,T)>() { Name(a: 1,b: 2) } }",
        );
    }

    #[test]
    fn module_import_and_pattern_boundaries() {
        for text in [
            "fn Pair(a: u8, b: u8) {} fn g() { use E::*; let _ = Pair(1, 2); }",
            "fn Pair(a: u8, b: u8) {} fn g(e: E) { use E::*; let Pair(a, b) = e; }",
            "fn Pair(a: u8, b: u8) {} fn g(Pair(a, b): E) {}",
            "fn Pair(a: u8, b: u8) {} trait T { fn g(Pair(a, b): E); }",
            "fn Pair(a: u8, b: u8) {} fn g(e: E) { if let Some(Pair(a, b)) = e {} }",
            "fn Pair(a: u8, b: u8) {} fn g(e: E) { while let Pair(a, b) = e {} }",
            "fn Pair(a: u8, b: u8) {} fn g(es: E) { for Pair(a, b) in es {} }",
            "fn Pair(a: u8, b: u8) {} fn g(e: E) { match e { Pair(a, b) => (), } }",
            "fn Pair(a: u8, b: u8) {} enum E { Pair(u8, u8) }",
            "fn Pair(a: u8, b: u8) {} struct Pair(u8, u8);",
            "fn Pair(a: u8, b: u8) {} struct S { field: [u8; Pair(1, 2)] }",
            "fn Pair(a: u8, b: u8) {} union U { field: [u8; Pair(1, 2)] }",
            "fn f(a: u8, b: u8) {} fn g() { struct f(u8, u8); let _ = f(1, 2); }",
            "fn f(a: u8, b: u8) {} fn g(x: bool, y: Option<fn(u8, u8)>) { match x { true if let Some(f) = y => f(1, 2), _ => {} } }",
            "fn f(a: u8, b: u8) {} fn g() { const f: fn(u8, u8) = other; f(1, 2); }",
            "fn f(a: u8, b: u8) {} fn g() { static f: fn(u8, u8) = other; f(1, 2); }",
            "fn f(a: u8, b: u8) {} fn g(f: fn(u8, u8)) {} fn h(ok: bool) { for f in if ok { xs } else { ys } { f(1, 2); } }",
            "fn f(x:T,y:T) { for f in if ok { xs } else if alt { ys } else { zs } { f(1,2) } }",
            "fn f(x:T,y:T) { for f in match ok { true => xs, false => ys } { f(1,2) } }",
            "fn g() { let f = |a, b| a + b; f(1, 2); fn f(a: u8, b: u8) {} }",
            "fn f(x:T,y:T) {} mod child { fn g() { f(1,2) } }",
            "fn f(x:T,y:T) { use other::g as f; f(1,2) }",
            "fn g() { use other::f; f(1,2) } fn f(x:T,y:T) {}",
            "fn f(x:T,y:T) {} fn f(_:T,b:T) {} fn g() { f(1,2) }",
            "fn f(x:T,y:T) { use other::{a, nested::{f, b}}; f(1,2) }",
            "fn f(x:T,y:T) { if let Some(f) = { opt } { f(1,2) } }",
            "fn f(x:T,y:T) { let c = |f| { Some(()) }.map(|_| f(1,2)); }",
            "fn f(x:T,y:T) { let c = |f| { values }[f(1,2)]; let d = |f| { g }(f(3,4)); }",
            "fn f(x:T,y:T) { match x { None => if ready {} Some(f) => f(1,2) } }",
            "fn f(x:T,y:T) { match x { None => if ready {} else {} Some(f) => f(1,2) } }",
            "fn f(x:T,y:T) { match x { None => match y {} Some(f) => f(1,2) } }",
            "fn f(x:T,y:T) { match x { None => loop {} Some(f) => f(1,2) } }",
            "fn f(x:T,y:T) { match x { None => 'a: loop {} Some(f) => f(1, 2) } }",
            "fn f(x:T,y:T) { match x { None => while ready {} Some(f) => f(1,2) } }",
            "fn f(x:T,y:T) { match x { None => for y in ys {} Some(f) => f(1,2) } }",
            "fn f(x:T,y:T) { match x { None => unsafe {} Some(f) => f(1, 2) } }",
            "fn f(x:T,y:T) { match x { None => const {} Some(f) => f(1, 2) } }",
            "fn f(x:T,y:T) { match x { None => async {} Some(f) => f(1, 2) } }",
            "fn f(x:T,y:T) { match x { None => async move {} Some(f) => f(1, 2) } }",
            "fn f(x:T,y:T) { match x { None => async gen {} Some(f) => f(1, 2) } }",
            "fn f(x:T,y:T) { match x { None => async gen move {} Some(f) => f(1, 2) } }",
            "fn f(x:T,y:T) { match x { None => gen {} Some(f) => f(1, 2) } }",
            "fn f(x:T,y:T) { match x { None => gen move {} Some(f) => f(1, 2) } }",
            "fn f(x:T,y:T) { match x { None => try {} Some(f) => f(1, 2) } }",
            "fn f(x:T,y:T) { match x { None => {} Some(f) => f(1,2) } }",
            "fn r#if(x:T,y:T) { let r#if = g; r#if(1,2) }",
            "fn r#match(x:T,y:T) { let r#match = g; r#match(1,2) }",
        ] {
            assert!(found(RULE.rule, text, FILE.in_blaze_edition()).is_empty(), "{text}");
        }
    }

    #[test]
    fn associated_unit_does_not_export_bare_functions() {
        let scope = Scope { assoc: true, ..FILE.in_blaze_edition() };
        assert!(found(RULE.rule, "fn f(a: u8,b: u8) { f(1,2) }", scope).is_empty());
        assert!(!found(RULE.rule, "fn g() { fn f(a: u8,b: u8) {} f(1,2) }", scope).is_empty());
    }

    #[test]
    fn requires_one_matching_signature_and_respects_local_expectations() {
        for text in [
            "mod m { fn f(a: u8, b: u8) {} } fn g() { f(1, 2); }",
            "mod m { fn f(a: u8, b: u8) {} } mod n { fn g() { f(1, 2); } }",
            "fn g() { { fn f(a: u8, b: u8) {} } f(1, 2); }",
            "fn f(a: u8,b: u8) { if let Some(f) = opt && f(1, 2) {} }",
            "fn f(a: u8,b: u8) { if ready && let Some(f) = opt { f(1, 2) } }",
            "fn f(a: u8,b: u8) { while ready && let Some(f) = opt && f(1, 2) { f(3, 4) } }",
            "fn f(a: u8,b: u8) { inline for f in xs { f(1, 2); } }",
            "fn f(a: u8,b: u8) { match opt { Some(f) => pair::<A, B>(f(1, 2)), None => () } }",
            "fn f(a: u8,b: u8) { let c = |f| move |a, b| f(a, b); }",
            "fn f(a: u8,b: u8) { let c = |f| |a, b| f(a, b); }",
            "fn f() { unknown(1,2) }",
            "fn f(a: u8,b: u32,c: u8) { f(1,2,3) }",
            "fn f(a: u8,b: u8) { f(1) }",
            "fn f(a: u8,b: u8) { other::f(1, 2); ::f(1, 2); obj.f(3, 4) }",
            "fn f(a: u8,b: u8) { let f = other::f; f(1, 2) }",
            "fn f(a: u8,b: u8) {} fn g(f: fn(u8, u8)) { f(1, 2) }",
            "fn f(a: u8,b: u8) {} fn g(f: impl Fn(u8, u8)) { f(1, 2) }",
            "fn f(a: u8,b: u8) {} fn g() { let (f, _) = pair; f(1, 2) }",
            "fn f(a: u8,b: u8) {} fn g() { let S { f, .. } = s; f(1, 2) }",
            "fn f(a: u8,b: u8) {} fn g() { let c = |f| f(1, 2); }",
            "fn f(a: u8,b: u8) {} fn g() { 'out: loop { break 'out |f| f(1, 2) } }",
            "fn f(a: u8,b: u8) {} fn g() { for f in fs { f(1, 2) } }",
            "fn f(a: u8,b: u8) {} fn g() { match opt { Some(f) if f(1, 2) => f(1, 2), None => () } }",
            "impl Foo { fn f(a: u8, b: u8) {} } fn g() { f(1, 2); }",
            "trait Foo { fn f(a: u8, b: u8); } fn g() { f(1, 2); }",
            "fn f(&mut self,a: u8,b: u8) { f(1, 2); T::f(self, 1, 2) }",
            "impl A { fn f(self,x: T,y: T) {} } impl B { fn f(&self,a: T,b: T) {} } fn g() { s.f(1,2) }",
            "impl A { fn f(self,x: T,y: T) {} } impl B { fn f(&self,_: T,b: T) {} } fn g() { s.f(1,2) }",
            "fn f(a: u8,b: u8) { quote! { f(x,y) } }",
            "impl T { fn f(a: u8,b: u8) {} } impl U { fn f(x: T,y: U) {} } fn g() { T::f(x,y) }",
            r#"fn rect(w: u8,h: u8) {} #[expect(blaze::ambiguous_positional_args, reason = "test")] fn f() { rect(x,y) }"#,
        ] {
            assert!(found(RULE.rule, text, FILE.in_blaze_edition()).is_empty(), "{text}");
        }
    }
}
