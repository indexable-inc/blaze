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
use crate::{Arg, LintError, Rule, Span, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::AmbiguousPositionalArgs,
    template: Template::AmbiguousPositionalArgs,
    name: "ambiguous-positional-args",
    lint: "ambiguous_positional_args",
    version: 27,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "ambiguous-positional-args",
        message: "Swapping adjacent arguments of the same type still type-checks. Label this argument with `name: value`.",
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
) -> Result<(), LintError> using alloc: Alloc<'_> {
    if !view.scope.blaze_edition {
        return Ok(());
    }
    let local = super::local_macro_masks(view)?;
    let mut scratch = Scratch {
        signatures: Vec::new(), params: Vec::new(), blocks: Vec::new(), non_calls: Vec::new(),
        closures: ClosureBounds::new(), associated: Vec::new(), shadows: Vec::new(),
        names: Vec::new(), args: Vec::new(), modules: Vec::new(),
    };
    let result = scan(view, cands, fix_buf, &local, &mut scratch);
    local.free();
    scratch.closures.free();
    scratch.blocks.free();
    scratch.associated.free();
    scratch.non_calls.free();
    scratch.shadows.free();
    scratch.args.free();
    scratch.names.free();
    scratch.params.free();
    scratch.signatures.free();
    scratch.modules.free();
    result
}

struct Scratch<'a> {
    signatures: Vec<Signature<'a>>,
    params: Vec<Parameter>,
    blocks: Vec<(usize, usize, Option<Owner>)>,
    non_calls: Vec<core::ops::Range<usize>>,
    closures: ClosureBounds,
    associated: Vec<(usize, Owner)>,
    shadows: Vec<Shadow<'a>>,
    names: Vec<Declarations<'a>>,
    args: Vec<Option<Span>>,
    modules: Vec<usize>,
}

fn scan<'a>(
    view: &View<'a, '_>, cands: &mut Vec<Cand>, fix_buf: &mut Vec<u8>, local: &super::LocalMacros,
    scratch: &mut Scratch<'a>,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    let Scratch { signatures, params, blocks, non_calls, closures, associated, shadows, names, args, modules } = scratch;
    let mut type_end = 0;
    let mut in_use = false;
    for i in code_tokens(view, local) {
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
                    shadows.try_push(Shadow { name: "*", kind: ShadowKind::Glob, start, end: limit, parent: None })?;
                } else if let Some(name) = view.path_ident(i) {
                    shadows.try_push(Shadow { name, kind: ShadowKind::Item, start, end: limit, parent: None })?;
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
            blocks.try_push((i, view.closing(i).unwrap_or(view.len()), owner))?;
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
                        non_calls.try_push(colon..eq)?;
                    }
                }
                local_item
            };
            if defines_value {
                if let Some(name) = view.path_ident(at) {
                    shadows.try_push(Shadow { name, kind: ShadowKind::Item, start, end: limit, parent: None })?;
                }
            }
        }
        // Keep the constructor shadow above, but exclude the declaration
        // from both scans. Tuple structs end at a semicolon, braced types
        // include every nested group up to the matching body close.
        if matches!(view.ident(i), Some("enum" | "struct" | "union")) && view.path_ident(i + 1).is_some() {
            if let Some(body) = item_terminator(view, i + 2, false) {
                type_end = if view.punct(body, b'{') { view.closing(body).unwrap_or(limit) } else { body };
                non_calls.try_push(i + 1..type_end)?;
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
                non_calls.try_push(i..end)?;
                if assoc_item && view.punct(end, b'{') {
                    // Inherent methods can take precedence over trait methods on self.
                    let owner = if view.is_ident(i, "impl") && super::implemented_trait(view, i).is_none() {
                        Owner::Inherent
                    } else {
                        Owner::Trait
                    };
                    associated.try_push((end, owner))?;
                }
            }
            continue;
        }
        // Bounds also occur in expression type arguments and casts.
        if matches!(view.ident(i), Some("impl" | "dyn")) {
            type_end = bounds_end(view, i + 1, limit);
            non_calls.try_push(i..type_end)?;
            continue;
        }
        if !view.is_ident(i, "fn") {
            bindings(view, i, limit, closures, shadows, non_calls)?;
            continue;
        }
        let Some(name) = view.path_ident(i + 1) else { continue };
        let Some((open, close)) = parameter_list(view, i + 2) else { continue };
        let Some(body) = item_terminator(view, close + 1, true) else { continue };
        // Even unsupported parameter patterns and bodyless declarations
        // can have parenthesized bounds anywhere in their signature.
        type_end = body;
        non_calls.try_push(i..body)?;
        if let Some(end) = view.closing(body) {
            let mut outcome = Ok(());
            each_part(view, open + 1, close, |from, to| {
                with alloc = alloc {
                    if outcome.is_ok() {
                        outcome = bind(view, from, top_colon(view, from, to).unwrap_or(to), body, end, shadows);
                    }
                }
            });
            outcome?;
        }
        let first = params.len();
        let Some(has_self) = parameters(view, open, close, params)? else {
            params.truncate(first);
            // An unsupported pattern may hide a competing signature.
            if (open + 1..close).any(|at| view.is_ident(at, "self")) {
                shadows.try_push(Shadow { name, kind: ShadowKind::Method, start, end: limit, parent: None })?;
            } else if !assoc {
                shadows.try_push(Shadow { name, kind: ShadowKind::Item, start, end: limit, parent: None })?;
            }
            continue;
        };
        if (has_self && !matches!(owner, Some(Owner::Inherent))) || (!has_self && assoc) {
            params.truncate(first);
            continue;
        }
        let scope = start..limit;
        signatures.try_push(Signature { name, decl: i, first, end: params.len(), has_self, scope, parent: None })?;
    }
    blocks.clear();
    signatures.sort_unstable_by_key(Signature::key);
    for (next, sig) in signatures.iter().enumerate() {
        let key = (sig.name, sig.has_self);
        if !names.last().is_some_and(|entry| entry.key == key) {
            names.try_push(Declarations { key, next, active: None, shadow: None })?;
        }
    }
    if params.iter().any(|p| p.ambiguous) {
        // Activate bindings in scope order, so an initializer can call the
        // original function even when it contains its own nested bindings.
        *modules = module_scopes(view)?;
        shadows.sort_unstable_by_key(|shadow| (shadow.start, core::cmp::Reverse(shadow.end)));
        let mut pending = 0;
        let mut glob = None;
        let mut macro_end = 0;
        // A match discovers all its arm patterns before we visit nested bindings.
        non_calls.sort_unstable_by_key(|range| range.start);
        let mut excluded = non_calls.iter().peekable();
        let mut bodies = associated.iter().copied().peekable();
        for i in code_tokens(view, local) {
            // A nested impl or trait changes the meaning of self even if it
            // declares no method with this name.
            while blocks.last().is_some_and(|&(_, end, _)| i >= end) {
                let _ = blocks.pop();
            }
            if let Some((open, owner)) = bodies.next_if(|&(open, _)| open == i) {
                blocks.try_push((open, view.closing(open).unwrap_or(view.len()), Some(owner)))?;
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
            let Some(scope) = group.visible_scope(signatures, i) else { continue };
            if method && !matches!(blocks.last(), Some((start, _, Some(Owner::Inherent))) if *start == scope) {
                continue;
            }
            args.clear();
            if !arguments(view, open, args)? {
                continue;
            }
            let key = (name, method, scope, args.len());
            let at = signatures.partition_point(|sig| sig.key() < key);
            let Some(sig) = signatures.get(at).filter(|sig| sig.key() == key) else { continue };
            let hidden_free = !method && (modules.get(sig.decl) != modules.get(i)
                || Declarations::shadowed(&mut glob, shadows, i, sig));
            if hidden_free || Declarations::shadowed(&mut group.shadow, shadows, i, sig) {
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
                    cands.try_push(Cand {
                        template: RULE.template,
                        range,
                        arg: Some(Arg::Int(0)),
                        plan: if i < macro_end {
                            Plan::None
                        } else {
                            replacement(fix_buf, insert, &[view.str_at(param.name), ": "])?
                        },
                    })?;
                }
            }
        }
    }
    Ok(())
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
) -> Result<(), LintError> using alloc: Alloc<'_> {
    let mut outcome = Ok(());
    each_pattern_name(view, from, to, |at| {
        if let Some(name) = view.path_ident(at) {
            with alloc = alloc {
                if outcome.is_ok() {
                    outcome = shadows.try_push(Shadow { name, kind: ShadowKind::Binding, start, end, parent: None })
                        .map_err(LintError::from);
                }
            }
        }
    });
    outcome
}

fn bindings<'a>(
    view: &View<'a, '_>, i: usize, limit: usize, closures: &mut ClosureBounds, shadows: &mut Vec<Shadow<'a>>,
    non_calls: &mut Vec<core::ops::Range<usize>>,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    let mut outcome = Ok(());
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
                if outcome.is_ok() {
                    outcome = non_calls.try_push(from..header_end).map_err(LintError::from);
                    if outcome.is_ok() {
                        outcome = bind(view, from, to, start, end, shadows);
                    }
                }
            }
        });
    } else if view.is_ident(i, "let") {
        if conditional_let(view, i) {
            return Ok(());
        }
        let Some(semi) = func_scan::find_stmt_semi(view, i + 1, limit) else { return Ok(()) };
        let Some(eq) = field_separator(view, i + 1, semi, b'=') else { return Ok(()) };
        non_calls.try_push(i + 1..eq)?;
        bind(view, i + 1, top_colon(view, i + 1, eq).unwrap_or(eq), semi, limit, shadows)?;
    } else if let Some((body, last)) = closures.at(view, i, limit)? {
        non_calls.try_push(i..body)?;
        each_part(view, i + 1, body - 1, |from, to| {
            with alloc = alloc {
                if outcome.is_ok() {
                    outcome = bind(view, from, top_colon(view, from, to).unwrap_or(to), body, last + 1, shadows);
                }
            }
        });
    }
    outcome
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
    let mut type_end = 0;
    while at <= limit {
        let done = at == limit || view.pair(at, b'=', b'>');
        if done || (at > from && view.pair(at, b'&', b'&') && view.after_value(at, type_end)) {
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
            type_end = at;
        } else if let Some(close) = super::cast_target_close(view, at) {
            at = close + 1;
            type_end = at;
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

/// Classify the complete run so an exempt pair cannot hide a third argument.
fn mark_run(view: &View<'_, '_>, run: &mut [Parameter]) -> Option<()> {
    if let [first, second] = run {
        let a = view.path_ident(first.name)?;
        let b = view.path_ident(second.name)?;
        let natural = matches!(
            (a, b),
            ("a", "b") | ("lhs", "rhs") | ("left", "right") | ("x", "y")
                | ("lo", "hi") | ("min", "max") | ("first", "second")
        );
        first.ambiguous = !natural && !a.starts_with('_') && !b.starts_with('_');
        second.ambiguous = first.ambiguous;
    } else if run.len() >= 3 {
        for param in run {
            param.ambiguous = !view.path_ident(param.name)?.starts_with('_');
        }
    }
    Some(())
}

fn parameters(
    view: &View<'_, '_>, open: usize, close: usize, params: &mut Vec<Parameter>,
) -> Result<Option<bool>, LintError> using alloc: Alloc<'_> {
    let mut at = open + 1;
    let mut receiver = false;
    let mut run_start = params.len();
    let mut previous: Option<core::ops::Range<usize>> = None;
    while at < close {
        let Some(end) = field_separator(view, at, close, b',') else { return Ok(None) };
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
            if view.path_ident(name).is_none() || !view.punct(name + 1, b':') || name + 2 >= end {
                return Ok(None);
            }
            let ty = name + 2..end;
            if previous.is_some_and(|prev| normalized(view, prev).ne(normalized(view, ty.clone()))) {
                if params.get_mut(run_start..).and_then(|run| mark_run(view, run)).is_none() { return Ok(None); }
                run_start = params.len();
            }
            params.try_push(Parameter { name, ambiguous: false })?;
            previous = Some(ty);
        }
        at = end + 1;
    }
    if params.get_mut(run_start..).and_then(|run| mark_run(view, run)).is_none() { return Ok(None); }
    Ok(Some(receiver))
}

/// One entry per argument, including labeled arguments.
fn arguments(view: &View<'_, '_>, open: usize, args: &mut Vec<Option<Span>>) -> Result<bool, LintError> using alloc: Alloc<'_> {
    let Some(close) = view.closing(open) else { return Ok(false) };
    let mut at = open + 1;
    while at < close {
        let Some(end) = argument_end(view, at, close) else { return Ok(false) };
        let labeled = view.path_ident(at).is_some() && view.punct(at + 1, b':') && !view.colons(at + 1);
        args.try_push((!labeled).then(|| view.span(at, end - 1)))?;
        at = end + 1;
    }
    Ok(true)
}

/// A qualified path owns its generic commas. Reject comparisons even when a
/// later argument contains a matching `>` followed by `::`.
pub(super) fn qualified_path_close(view: &View<'_, '_>, start: usize, open: usize) -> Option<usize> {
    // Operators use one token per punctuation mark. Check the final mark
    // except for ranges, where both dots must touch.
    if open != start && !matches!(view.str_at(open.checked_sub(1)?),
        "(" | "," | "[" | "{" | ";" | "=" | "&" | ":" | "|" | "!" | "+" | "-" | "*" | "/" | "%" | "^"
        | ">" | "<" | "mut" | "uniq" | "return" | "break" | "yield"
        | "if" | "match" | "while" | "in" | "else" | "move" | "as" | "box"
    ) && !(open >= 2 && view.pair(open - 2, b'.', b'.')) {
        return None;
    }
    // The second '<' in 'x << y' belongs to the shift. A third can open a path.
    if open > start && view.pair(open - 1, b'<', b'<') && !(open >= 2 && view.pair(open - 2, b'<', b'<')) {
        return None;
    }
    scope_track::matching_angle_close(view, open).filter(|&last| view.colons(last + 1))
}

/// Exclusive end of a call or macro argument. Skip groups, generic arguments
/// and closure headers so their commas stay inside the expression.
pub(super) fn argument_end(view: &View<'_, '_>, at: usize, close: usize) -> Option<usize> {
    let mut end = at;
    while end < close && !view.punct(end, b',') {
        if matches!(view.kind(end), Some(K::P(b'(' | b'[' | b'{'))) {
            end = view.closing(end)?;
        } else if view.punct(end, b'<') {
            if end >= 2 && view.colons(end - 2) {
                end = scope_track::matching_angle_close(view, end)?;
            } else if let Some(last) = qualified_path_close(view, at, end).filter(|&last| last < close) {
                end = last;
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
    Some(end)
}

#[cfg(test)]
mod tests {
    use super::RULE;
    use crate::rules::tests::{FILE, assert_fix, found};
    use crate::{Scope, TestBits};

    #[test]
    fn natural_pairs_are_positional_only_in_runs_of_two() {
        let rule = RULE.rule;
        let scope = FILE.in_blaze_edition();
        for text in [
            "fn f(a: T, b: T) { f(1, 2) }",
            "fn f(lhs: T, rhs: T) { f(1, 2) }",
            "fn f(left: T, right: T) { f(1, 2) }",
            "fn f(x: T, y: T) { f(1, 2) }",
            "fn f(lo: T, hi: T) { f(1, 2) }",
            "fn f(min: T, max: T) { f(1, 2) }",
            "fn f(first: T, second: T) { f(1, 2) }",
        ] {
            assert!(found(rule, text, scope).is_empty(), "{text}");
        }
        for text in [
            "fn f(a: T, b: T, c: T) { f(1, 2, 3) }",
            "fn f(x: T, y: T, z: T) { f(1, 2, 3) }",
        ] {
            assert_eq!(found(rule, text, scope), [(rule.name(), "1"), (rule.name(), "2"), (rule.name(), "3")], "{text}");
        }
        assert_fix(rule,
            "fn f(x: T, y: T, src: U, dst: U) { f(1, 2, 3, 4) }",
            "fn f(x: T, y: T, src: U, dst: U) { f(1, 2, src: 3, dst: 4) }",
        );
    }

    #[test]
    fn underscore_opt_out_preserves_argument_positions() {
        for text in [
            "fn f(_offset: T, _len: T) { f(1, 2) }",
            "fn f(_a: T, _b: T) { f(1, 2) }",
            "fn f(mut _offset: T, len: T) { f(1, 2) }",
            "fn f(src: T, r#_dst: T) { f(1, 2) }",
        ] {
            assert!(found(RULE.rule, text, FILE.in_blaze_edition()).is_empty(), "{text}");
        }
        assert_fix(RULE.rule,
            "fn f(a: T, _skip: T, b: T, _: T) { f(1, 2, 3, 4) }",
            "fn f(a: T, _skip: T, b: T, _: T) { f(a: 1, 2, b: 3, 4) }",
        );
    }

    #[test]
    fn distinct_roles_require_both_labels() {
        let rule = RULE.rule;
        for text in [
            "fn f(offset: T, len: T) { f(1, 2) }",
            "fn f(src: T, dst: T) { f(1, 2) }",
            "fn f(start: T, end: T) { f(1, 2) }",
            "fn f(width: T, height: T) { f(1, 2) }",
            "fn f(row: T, col: T) { f(1, 2) }",
            "fn f(key: T, val: T) { f(1, 2) }",
            "fn f(from: T, to: T) { f(1, 2) }",
            "fn f(old: T, new: T) { f(1, 2) }",
            "fn f(y: T, x: T) { f(1, 2) }",
        ] {
            assert_eq!(found(rule, text, FILE.in_blaze_edition()), [(rule.name(), "1"), (rule.name(), "2")], "{text}");
        }
    }

    #[test]
    fn fixes_only_the_ambiguous_unlabeled_positions() {
        for (text, expected) in [
            ("fn Pair(src: T, dst: T) { match e { Pair(a, b) => { let Pair(c, d) = Pair(a, b); } Pair(e, f) => () } }",
             "fn Pair(src: T, dst: T) { match e { Pair(a, b) => { let Pair(c, d) = Pair(src: a, dst: b); } Pair(e, f) => () } }"),
            ("fn Pair(offset: u8, len: u8) {} enum E<T> { Pair(T, T) } fn f() { Pair(1, 2) }",
             "fn Pair(offset: u8, len: u8) {} enum E<T> { Pair(T, T) } fn f() { Pair(offset: 1, len: 2) }"),
            ("fn rect(width: u32, height: u32) {} fn f() { rect(10, 20) }",
             "fn rect(width: u32, height: u32) {} fn f() { rect(width: 10, height: 20) }"),
            ("fn f(offset: u8, len: u8) {} fn g() { f(<Pair<u8, u16> as Trait>::VALUE, 0); }",
             "fn f(offset: u8, len: u8) {} fn g() { f(offset: <Pair<u8, u16> as Trait>::VALUE, len: 0); }"),
            ("fn f(offset: T, len: T) {} fn g() { f(&x, &<Pair<A, B> as Trait>::VALUE); }",
             "fn f(offset: T, len: T) {} fn g() { f(offset: &x, len: &<Pair<A, B> as Trait>::VALUE); }"),
            ("fn f(src: T, dst: T) { f(x > <Pair<A, B>>::VAL, y < <Pair<A, B>>::VAL) }",
             "fn f(src: T, dst: T) { f(src: x > <Pair<A, B>>::VAL, dst: y < <Pair<A, B>>::VAL) }"),
            ("fn f(src: T, dst: T) { f(x << y, z > ::MAX) }",
             "fn f(src: T, dst: T) { f(src: x << y, dst: z > ::MAX) }"),
            ("fn f(src: T, dst: T) { f(x << <Pair<A, B>>::VAL, y<<<Pair<A, B>>::VAL) }",
             "fn f(src: T, dst: T) { f(src: x << <Pair<A, B>>::VAL, dst: y<<<Pair<A, B>>::VAL) }"),
            ("fn f(src: T, dst: T) { f(x..<Pair<A, B>>::VAL, y..=<Pair<A, B>>::VAL) }",
             "fn f(src: T, dst: T) { f(src: x..<Pair<A, B>>::VAL, dst: y..=<Pair<A, B>>::VAL) }"),
            ("impl S { fn connect(&uniq self, host: &str, path: &str) {} fn run(&uniq self) { self.connect(h, Path::ROOT); } }",
             "impl S { fn connect(&uniq self, host: &str, path: &str) {} fn run(&uniq self) { self.connect(host: h, path: Path::ROOT); } }"),
            ("fn f() { copy(x, pair(a,b), true) } fn copy(src: usize, dst: usize, ok: bool) {}",
             "fn f() { copy(src: x, dst: pair(a,b), true) } fn copy(src: usize, dst: usize, ok: bool) {}"),
            ("fn f(src: u8, dst: u8) { f(a | b, c); f(a || b, c) }",
             "fn f(src: u8, dst: u8) { f(src: a | b, dst: c); f(src: a || b, dst: c) }"),
            ("fn f(src: T, dst: T) { f(move |a,b| a | b, |c,d| c + d) }",
             "fn f(src: T, dst: T) { f(src: move |a,b| a | b, dst: |c,d| c + d) }"),
            ("fn f(src: T, dst: T) { f(|g| |a,b| g(a,b), h) }",
             "fn f(src: T, dst: T) { f(src: |g| |a,b| g(a,b), dst: h) }"),
            ("fn f(offset: T,len: T) { { f(1,2); fn f(src: T,dst: T) {} } f(3,4) }",
             "fn f(offset: T,len: T) { { f(src: 1,dst: 2); fn f(src: T,dst: T) {} } f(offset: 3,len: 4) }"),
            ("mod m { fn f(offset: T,len: T) { f(1,2) } } mod n { fn f(src: T,dst: T) { f(3,4) } }",
             "mod m { fn f(offset: T,len: T) { f(offset: 1,len: 2) } } mod n { fn f(src: T,dst: T) { f(src: 3,dst: 4) } }"),
            ("fn f(offset: T,len: T) { if let Some(f) = f(1,2) && f(3,4) { f(5,6) } f(7,8) }",
             "fn f(offset: T,len: T) { if let Some(f) = f(offset: 1,len: 2) && f(3,4) { f(5,6) } f(offset: 7,len: 8) }"),
            ("fn f(offset: T,len: T) { call(|f| move |x,y| f(x,y), f(1,2)) }",
             "fn f(offset: T,len: T) { call(|f| move |x,y| f(x,y), f(offset: 1,len: 2)) }"),
            ("fn f(src:T,dst:T) { { f(1,2); use E::{A,*}; } f(3,4) }",
             "fn f(src:T,dst:T) { { f(1,2); use E::{A,*}; } f(src: 3,dst: 4) }"),
            ("fn g() { use E::{*}; f(1,2); fn f(src:T,dst:T) {} }",
             "fn g() { use E::{*}; f(src: 1,dst: 2); fn f(src:T,dst:T) {} }"),
            ("impl S { fn m(&self, src: u32, dst: u32) { self.m(src: 1, 2) } }",
             "impl S { fn m(&self, src: u32, dst: u32) { self.m(src: 1, dst: 2) } }"),
            ("impl S { fn m<T>(&self, src: T, dst: T) { self.m::<T>(1,2); m(1,2) } } fn m(offset: T, len: T) {}",
             "impl S { fn m<T>(&self, src: T, dst: T) { self.m::<T>(src: 1,dst: 2); m(offset: 1,len: 2) } } fn m(offset: T, len: T) {}"),
            ("fn f(src: &'a str, dst: &str, offset: &mut T, len: &'b uniq T) { f(p,q,r,s) }",
             "fn f(src: &'a str, dst: &str, offset: &mut T, len: &'b uniq T) { f(src: p,dst: q,offset: r,len: s) }"),
            ("fn f(src: T,dst: T) { { let f = f(a,b); f(a,b) } f(a,b) }",
             "fn f(src: T,dst: T) { { let f = f(src: a,dst: b); f(a,b) } f(src: a,dst: b) }"),
            ("fn add(offset: T,len: T) { add(add(x,y),z) }",
             "fn add(offset: T,len: T) { add(offset: add(offset: x,len: y),len: z) }"),
            ("fn f(offset: T,len: T) {} fn g() { let c = |f| f(1,2); if let Some(f) = opt { f(1,2) } f(1,2) }",
             "fn f(offset: T,len: T) {} fn g() { let c = |f| f(1,2); if let Some(f) = opt { f(1,2) } f(offset: 1,len: 2) }"),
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
            "impl S { fn m(&self,src:T,dst:T) {} } impl U { fn g(&self) { self.m(1,2) } }",
            "impl S { fn m(&self,src:T,dst:T) { impl U { fn g(&self) { self.m(1,2) } } } }",
            "trait T { fn m(&self,src:T,dst:T); fn g(&self) { self.m(1,2) } }",
            "trait T { fn m(&self, row: usize, col: usize); } impl T for S { fn m(&self, row: usize, col: usize) { self.m(0, 'x'); } }",
        ] {
            assert!(found(RULE.rule, text, FILE.in_blaze_edition()).is_empty(), "{text}");
        }
    }

    #[test]
    fn evaluated_macro_inputs_are_diagnostic_only() {
        let rule = RULE.rule;
        for text in [
            "fn f(src: u8, dst: u8) { vec![f(1, 2)] }",
            "fn f(src: u8, dst: u8) { crate::vec![f(1, 2)] }",
            "fn f(src: u8, dst: u8) { assert_eq!(dbg!(0), f(1, 2)) }",
        ] {
            assert_eq!(found(rule, text, FILE.in_blaze_edition()), [(rule.name(), "1"), (rule.name(), "2")]);
            assert_fix(rule, text, text);
        }
        assert_fix(
            rule,
            "fn f(src:T,dst:T) { vec![f(1,2)]; f(3,4) }",
            "fn f(src:T,dst:T) { vec![f(1,2)]; f(src: 3,dst: 4) }",
        );
    }

    #[test]
    fn nearest_item_wins_inside_an_outer_binding() {
        assert_fix(
            RULE.rule,
            "fn f(offset:T,len:T) { { f(1,2); struct f<T>(T,T); } f(3,4) }",
            "fn f(offset:T,len:T) { { f(1,2); struct f<T>(T,T); } f(offset: 3,len: 4) }",
        );
        assert_fix(
            RULE.rule,
            "fn f(offset:T,len:T) { match x { true if let Some(f) = f(1,2) && f(3,4) => f(5,6), false => f(7,8) } }",
            "fn f(offset:T,len:T) { match x { true if let Some(f) = f(offset: 1,len: 2) && f(3,4) => f(5,6), false => f(offset: 7,len: 8) } }",
        );
        assert_fix(
            RULE.rule,
            "fn f(offset:T,len:T) { { f(1,2); const f: fn(T,T) = other; } f(3,4) }",
            "fn f(offset:T,len:T) { { f(1,2); const f: fn(T,T) = other; } f(offset: 3,len: 4) }",
        );
        assert_fix(
            RULE.rule,
            "fn f(src:T,dst:T) { let f = g; { f(1,2); fn f(offset:u8,len:u8) {} { let f = h; f(3,4) } f(5,6) } f(7,8) }",
            "fn f(src:T,dst:T) { let f = g; { f(offset: 1,len: 2); fn f(offset:u8,len:u8) {} { let f = h; f(3,4) } f(offset: 5,len: 6) } f(7,8) }",
        );
        assert_fix(
            RULE.rule,
            "fn f(src:T,dst:T) { { f(1,2); use other::{g as f}; } { use other::f as g; f(3,4) } }",
            "fn f(src:T,dst:T) { { f(1,2); use other::{g as f}; } { use other::f as g; f(src: 3,dst: 4) } }",
        );
        assert_fix(
            RULE.rule,
            "fn f(src:T,dst:T) { if let Some(f) = { f(1,2) } && f(3,4) { f(5,6) } f(7,8) }",
            "fn f(src:T,dst:T) { if let Some(f) = { f(src: 1,dst: 2) } && f(3,4) { f(5,6) } f(src: 7,dst: 8) }",
        );
        assert_fix(
            RULE.rule,
            "fn f(src:T,dst:T) { call(|f| { value }?.map::<A,B>(|_| f(1,2)), f(3,4)) }",
            "fn f(src:T,dst:T) { call(|f| { value }?.map::<A,B>(|_| f(1,2)), f(src: 3,dst: 4)) }",
        );
    }

    #[test]
    fn parenthesized_bounds_are_not_calls() {
        for text in [
            "fn Fn(offset: u8, len: u8) {} fn g<T: Fn(u8, u8)>(_: T) {}",
            "fn FnMut(offset: T,len: T) {} fn g<T>() where T: FnMut(u8,u8) {}",
            "fn FnOnce(offset: T,len: T) {} fn g(_: impl FnOnce(u8,u8)) -> impl FnOnce(u8,u8) {}",
            "fn Name(offset: T,len: T) {} trait A: Name(T,T) { fn g<T>() where T: Name(T,T); }",
            "fn Name(offset: T,len: T) {} impl<T: Name(T,T)> A for S<T> where T: Name(T,T) {}",
            "fn Name(offset: T,len: T) {} type A = Box<dyn Name(T,T)>;",
            "fn Name(offset: T,len: T) {} fn g() { let f: &dyn Name(T,T) = x; }",
            "fn Fn(offset: u8, len: u8) {} static S: &dyn Sync + Fn(u8, u8) = &g;",
            "fn Fn(offset: u8, len: u8) {} const C: Box<dyn Iterator<Item = Box<dyn Sync + Fn(u8, u8)>>> = g;",
            "fn Fn(offset: u8, len: u8) {} type F = impl Sync + Fn(u8, u8);",
            "fn Fn(offset: u8, len: u8) {} fn g() { let f: &dyn Sync + Fn(u8, u8); }",
            "fn Fn(offset: u8, len: u8) {} fn g() { if let f: [u8; Fn(1, 2)] = x {} }",
            "fn Fn(offset: u8, len: u8) {} fn g() { h::<Box<dyn Sync + Fn(u8, u8)>>(); }",
        ] {
            assert!(found(RULE.rule, text, FILE.in_blaze_edition()).is_empty(), "{text}");
        }
        assert_fix(
            RULE.rule,
            "fn Fn(offset:T,len:T) {} static mut S: &dyn Sync + Fn(T,T) = Fn(1,2);",
            "fn Fn(offset:T,len:T) {} static mut S: &dyn Sync + Fn(T,T) = Fn(offset: 1,len: 2);",
        );
        assert_fix(
            RULE.rule,
            "fn Name(offset:T,len:T) {} impl S { fn g<T: Name(T,T)>() { Name(1,2) } }",
            "fn Name(offset:T,len:T) {} impl S { fn g<T: Name(T,T)>() { Name(offset: 1,len: 2) } }",
        );
    }

    #[test]
    fn module_import_and_pattern_boundaries() {
        for text in [
            "fn Pair(offset: u8, len: u8) {} fn g() { use E::{*}; let _ = Pair(1, 2); }",
            "fn Pair(offset: u8, len: u8) {} fn g(e: E) { use E::{*}; let Pair(a, b) = e; }",
            "fn Pair(offset: u8, len: u8) {} fn g(Pair(a, b): E) {}",
            "fn Pair(offset: u8, len: u8) {} trait T { fn g(Pair(a, b): E); }",
            "fn Pair(offset: u8, len: u8) {} fn g(e: E) { if let Some(Pair(a, b)) = e {} }",
            "fn Pair(offset: u8, len: u8) {} fn g(e: E) { while let Pair(a, b) = e {} }",
            "fn Pair(offset: u8, len: u8) {} fn g(es: E) { for Pair(a, b) in es {} }",
            "fn Pair(offset: u8, len: u8) {} fn g(e: E) { match e { Pair(a, b) => (), } }",
            "fn Pair(offset: u8, len: u8) {} enum E { Pair(u8, u8) }",
            "fn Pair(offset: u8, len: u8) {} struct Pair(u8, u8);",
            "fn Pair(offset: u8, len: u8) {} struct S { field: [u8; Pair(1, 2)] }",
            "fn Pair(offset: u8, len: u8) {} union U { field: [u8; Pair(1, 2)] }",
            "fn f(offset: u8, len: u8) {} fn g() { struct f(u8, u8); let _ = f(1, 2); }",
            "fn f(offset: u8, len: u8) {} fn g(x: bool, y: Option<fn(u8, u8)>) { match x { true if let Some(f) = y => f(1, 2), true | false => {} } }",
            "fn f(offset: u8, len: u8) {} fn g() { const f: fn(u8, u8) = other; f(1, 2); }",
            "fn f(offset: u8, len: u8) {} fn g() { static f: fn(u8, u8) = other; f(1, 2); }",
            "fn f(offset: u8, len: u8) {} fn g(f: fn(u8, u8)) {} fn h(ok: bool) { for f in if ok { xs } else { ys } { f(1, 2); } }",
            "fn f(src:T,dst:T) { for f in if ok { xs } else if alt { ys } else { zs } { f(1,2) } }",
            "fn f(src:T,dst:T) { for f in match ok { true => xs, false => ys } { f(1,2) } }",
            "fn g() { let f = |a, b| a + b; f(1, 2); fn f(offset: u8, len: u8) {} }",
            "fn f(src:T,dst:T) {} mod child { fn g() { f(1,2) } }",
            "fn f(src:T,dst:T) { use other::g as f; f(1,2) }",
            "fn g() { use other::f; f(1,2) } fn f(src:T,dst:T) {}",
            "fn f(src:T,dst:T) {} fn f(_:T,b:T) {} fn g() { f(1,2) }",
            "fn f(src:T,dst:T) { use other::{a, nested::{f, b}}; f(1,2) }",
            "fn f(src:T,dst:T) { if let Some(f) = { opt } { f(1,2) } }",
            "fn f(src:T,dst:T) { let c = |f| { Some(()) }.map(|_| f(1,2)); }",
            "fn f(src:T,dst:T) { let c = |f| { values }[f(1,2)]; let d = |f| { g }(f(3,4)); }",
            "fn f(src:T,dst:T) { match src { None => if ready {} Some(f) => f(1,2) } }",
            "fn f(src:T,dst:T) { match src { None => if ready {} else {} Some(f) => f(1,2) } }",
            "fn f(src:T,dst:T) { match src { None => match dst {} Some(f) => f(1,2) } }",
            "fn f(src:T,dst:T) { match src { None => loop {} Some(f) => f(1,2) } }",
            "fn f(src:T,dst:T) { match src { None => 'a: loop {} Some(f) => f(1, 2) } }",
            "fn f(src:T,dst:T) { match src { None => while ready {} Some(f) => f(1,2) } }",
            "fn f(src:T,dst:T) { match src { None => for y in ys {} Some(f) => f(1,2) } }",
            "fn f(src:T,dst:T) { match src { None => unsafe {} Some(f) => f(1, 2) } }",
            "fn f(src:T,dst:T) { match src { None => const {} Some(f) => f(1, 2) } }",
            "fn f(src:T,dst:T) { match src { None => async {} Some(f) => f(1, 2) } }",
            "fn f(src:T,dst:T) { match src { None => async move {} Some(f) => f(1, 2) } }",
            "fn f(src:T,dst:T) { match src { None => async gen {} Some(f) => f(1, 2) } }",
            "fn f(src:T,dst:T) { match src { None => async gen move {} Some(f) => f(1, 2) } }",
            "fn f(src:T,dst:T) { match src { None => gen {} Some(f) => f(1, 2) } }",
            "fn f(src:T,dst:T) { match src { None => gen move {} Some(f) => f(1, 2) } }",
            "fn f(src:T,dst:T) { match src { None => try {} Some(f) => f(1, 2) } }",
            "fn f(src:T,dst:T) { match src { None => {} Some(f) => f(1,2) } }",
            "fn r#if(src:T,dst:T) { let r#if = g; r#if(1,2) }",
            "fn r#match(src:T,dst:T) { let r#match = g; r#match(1,2) }",
        ] {
            assert!(found(RULE.rule, text, FILE.in_blaze_edition()).is_empty(), "{text}");
        }
    }

    #[test]
    fn associated_unit_does_not_export_bare_functions() {
        let scope = Scope { assoc: true, ..FILE.in_blaze_edition() };
        assert!(found(RULE.rule, "fn f(offset: u8,len: u8) { f(1,2) }", scope).is_empty());
        assert!(!found(RULE.rule, "fn g() { fn f(offset: u8,len: u8) {} f(1,2) }", scope).is_empty());
    }

    #[test]
    fn requires_one_matching_signature_and_respects_local_expectations() {
        for text in [
            "mod m { fn f(offset: u8, len: u8) {} } fn g() { f(1, 2); }",
            "mod m { fn f(offset: u8, len: u8) {} } mod n { fn g() { f(1, 2); } }",
            "fn g() { { fn f(offset: u8, len: u8) {} } f(1, 2); }",
            "fn f(offset: u8,len: u8) { if let Some(f) = opt && f(1, 2) {} }",
            "fn f(offset: u8,len: u8) { if ready && let Some(f) = opt { f(1, 2) } }",
            "fn f(offset: u8,len: u8) { if p == q as fn() -> ! && let Some(f) = opt { f(1, 2) } }",
            "fn f(offset: u8,len: u8) { while ready && let Some(f) = opt && f(1, 2) { f(3, 4) } }",
            "fn f(offset: u8,len: u8) { inline for f in xs { f(1, 2); } }",
            "fn f(offset: u8,len: u8) { match opt { Some(f) => pair::<A, B>(f(1, 2)), None => () } }",
            "fn f(offset: u8,len: u8) { let c = |f| move |a, b| f(a, b); }",
            "fn f(offset: u8,len: u8) { let c = |f| |a, b| f(a, b); }",
            "fn f() { unknown(1,2) }",
            "fn f(a: u8,b: u32,c: u8) { f(1,2,3) }",
            "fn f(offset: u8,len: u8) { f(1) }",
            "fn f(offset: u8,len: u8) { other::f(1, 2); ::f(1, 2); obj.f(3, 4) }",
            "fn f(offset: u8,len: u8) { let f = other::f; f(1, 2) }",
            "fn f(offset: u8,len: u8) {} fn g(f: fn(u8, u8)) { f(1, 2) }",
            "fn f(offset: u8,len: u8) {} fn g(f: impl Fn(u8, u8)) { f(1, 2) }",
            "fn f(offset: u8,len: u8) {} fn g() { let (f, _) = pair; f(1, 2) }",
            "fn f(offset: u8,len: u8) {} fn g() { let S { f, .. } = s; f(1, 2) }",
            "fn f(offset: u8,len: u8) {} fn g() { let c = |f| f(1, 2); }",
            "fn f(offset: u8,len: u8) {} fn g() { 'out: loop { break 'out |f| f(1, 2) } }",
            "fn f(offset: u8,len: u8) {} fn g() { for f in fs { f(1, 2) } }",
            "fn f(offset: u8,len: u8) {} fn g() { match opt { Some(f) if f(1, 2) => f(1, 2), None => () } }",
            "impl Foo { fn f(offset: u8, len: u8) {} } fn g() { f(1, 2); }",
            "trait Foo { fn f(offset: u8, len: u8); } fn g() { f(1, 2); }",
            "fn f(&mut self,offset: u8,len: u8) { f(1, 2); T::f(self, 1, 2) }",
            "impl A { fn f(self,src: T,dst: T) {} } impl B { fn f(&self,offset: T,len: T) {} } fn g() { s.f(1,2) }",
            "impl A { fn f(self,src: T,dst: T) {} } impl B { fn f(&self,_: T,b: T) {} } fn g() { s.f(1,2) }",
            "fn f(offset: u8,len: u8) { quote! { f(x,y) } }",
            "impl T { fn f(offset: u8,len: u8) {} } impl U { fn f(x: T,y: U) {} } fn g() { T::f(x,y) }",
            r#"fn rect(w: u8,h: u8) {} #[expect(blaze::ambiguous_positional_args, reason = "test")] fn f() { rect(x,y) }"#,
        ] {
            assert!(found(RULE.rule, text, FILE.in_blaze_edition()).is_empty(), "{text}");
        }
    }
}
