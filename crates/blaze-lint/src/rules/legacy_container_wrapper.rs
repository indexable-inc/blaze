//! An unqualified Vec may already be canonical. Keep LinearGuard outside this
//! hard rule until Track 1B inserts `DropWith<Alloc<'_>>` at scope exit.
use blaze_own::{Alloc, cap::Vec};

use super::{
    Kind, Module, View, ambiguous_positional_args::{conditional_let, control_patterns},
    capability_shadowed::{each_part, each_pattern_name, top_colon},
    code_tokens, find_fn_parts, func_scan::find_stmt_semi, thread_bound_cache::field_separator,
    item_terminator, legacy_vec_in_blaze_edition::import_entry, module_scopes, scope_track::matching_angle_close,
};
use crate::engine::{Cand, K, Plan};
use crate::{Arg, LintError, Rule, Span, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::LegacyContainerWrapper,
    template: Template::LegacyContainerWrapper,
    name: "legacy-container-wrapper",
    lint: "legacy_container_wrapper",
    version: 23,
    exempt: TestBits::NONE,
    kinds: &[
        Kind {
            name: "allocator-vec",
            message: "The explicit allocator belongs in `using alloc`. Use `bstd::cap::Vec<T>` in Blaze 2026.11 and remove any allocator type argument.",
        },
        Kind {
            name: "legacy-vec",
            message: "Blaze 2026.11 stores zero allocator bytes in `Vec<T>`. Supply `using alloc` and let `DropWith` handle teardown.",
        },
        Kind {
            name: "legacy-box",
            message: "Blaze 2026.11 stores zero allocator bytes in `Box<T>`. Supply `using alloc` and let `DropWith` handle teardown.",
        },
    ],
};

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Namespace {
    Type,
    Value,
}

type Local = (usize, Namespace, u8);

// Prefix maxima are independent for each (module, namespace, name).
pub(crate) struct Locals {
    modules: Vec<usize>,
    ranges: Vec<(Local, usize, usize)>,
    extern_aliases: u8,
}

impl Locals {
    pub(crate) fn new() -> Self {
        Self { modules: Vec::new(), ranges: Vec::new(), extern_aliases: 0 }
    }

    pub(crate) fn free(self) using alloc: Alloc<'_> {
        self.modules.free();
        self.ranges.free();
    }

    fn key(name: Option<&str>) -> u8 {
        match name {
            Some("GuardedVec") => 2,
            Some("CapVec") => 4,
            Some("ABox") => 8,
            Some("blaze_own") => 16,
            Some("bstd") => 32,
            Some("blaze_std") => 64,
            Some("*") => 128,
            Some(_) | None => 0,
        }
    }

    fn shadows(&self, name: Option<&str>, i: usize, namespace: Namespace) -> bool {
        if namespace == Namespace::Type && self.extern_aliases & Self::key(name) != 0 {
            return true;
        }
        let Some(&module) = self.modules.get(i) else { return false };
        let key = (module, namespace, Self::key(name));
        let count = self.ranges.partition_point(|&(k, start, _)| (k, start) <= (key, i));
        count.checked_sub(1).and_then(|n| self.ranges.get(n))
            .is_some_and(|&(k, _, end)| k == key && i < end)
    }

    fn bind_both(&mut self, module: usize, key: u8, start: usize, end: usize) -> Result<(), LintError> using alloc: Alloc<'_> {
        for namespace in [Namespace::Type, Namespace::Value] {
            self.ranges.try_push(((module, namespace, key), start, end))?;
        }
        Ok(())
    }

    fn bind_pattern(
        &mut self, view: &View<'_, '_>, module: usize, from: usize, to: usize, start: usize, end: usize,
    ) -> Result<(), LintError> using alloc: Alloc<'_> {
        let mut outcome = Ok(());
        each_pattern_name(view, from, to, |at| {
            let key = Self::key(view.path_ident(at));
            if key != 0 && outcome.is_ok() {
                with alloc = alloc {
                    // The binding token itself is never a use, even after a field colon.
                    // Only the value namespace is shadowed once the pattern succeeds.
                    outcome = self.bind_both(module, key, at, at + 1);
                    if outcome.is_ok() {
                        outcome = self.ranges.try_push(((module, Namespace::Value, key), start, end))
                            .map_err(LintError::from);
                    }
                }
            }
        });
        outcome
    }

    pub(crate) fn collect(view: &View<'_, '_>) -> Result<Self, LintError> using alloc: Alloc<'_> {
        let local = super::local_macro_masks(view)?;
        let mut names = Self::new();
        let mut scopes = Vec::new();
        let mut imports = Vec::new();
        let result = names.populate(view, &local, &mut scopes, &mut imports);
        local.free();
        scopes.free();
        imports.free();
        match result {
            Ok(()) => Ok(names),
            Err(error) => {
                names.free();
                Err(error)
            }
        }
    }

    fn populate(
        &mut self, view: &View<'_, '_>, local: &super::LocalMacros, scopes: &mut Vec<(usize, usize)>,
        imports: &mut Vec<(usize, usize, u8, usize, usize)>,
    ) -> Result<(), LintError> using alloc: Alloc<'_> {
        module_scopes(view, &mut self.modules)?;
        let mut in_use = false;
        for i in code_tokens(view, local) {
            let Some(&module) = self.modules.get(i) else { break };
            while scopes.last().is_some_and(|&(_, end)| end <= i) {
                let _ = scopes.pop();
            }
            let (start, end) = scopes.last().copied().unwrap_or((0, view.len()));
            if in_use {
                in_use = !view.punct(i, b';');
                // In a use group, bare `self` binds the group's last path segment.
                // An explicit alias is handled at the token after `as` below.
                let imported_at = if view.is_ident(i, "self") {
                    import_entry(view, i, true)
                        .and_then(|open| open.checked_sub(3))
                        .filter(|&parent| view.colons(parent + 1))
                } else {
                    Some(i)
                };
                // Keep a glob as one possible binding until its root is resolved.
                let imported = if view.punct(i, b'*') {
                    Some("*")
                } else {
                    imported_at.and_then(|at| view.path_ident(at))
                };
                let key = Self::key(imported);
                if key != 0 && !view.colons(i + 1) && !view.is_ident(i + 1, "as") {
                    // Index every root binding before deciding whether a wrapper
                    // came from an external crate, regardless of statement order.
                    let alias = i > 0 && view.is_ident(i - 1, "as");
                    let root = path_root(view, i, true).map(|(first, _)| first);
                    if legacy_root(imported) {
                        if alias || root != imported_at {
                            self.ranges.try_push(((module, Namespace::Type, key), start, end))?;
                        }
                    } else if let Some(first) = root.filter(|&first| !alias && legacy_root(view.path_ident(first))) {
                        imports.try_push((first, module, key, start, end))?;
                    } else {
                        self.bind_both(module, key, start, end)?;
                    }
                }
            } else if view.is_ident(i, "use") {
                in_use = true;
            } else if view.is_ident(i, "extern") && view.is_ident(i + 1, "crate") {
                // Only the alias is bound when the crate is renamed.
                let renamed = view.is_ident(i + 3, "as");
                let name = if renamed { i + 4 } else { i + 2 };
                let key = Self::key(view.path_ident(name));
                if scopes.is_empty() && renamed && legacy_root(view.path_ident(name)) {
                    // A crate-root alias also rebinds `::name` in child modules.
                    self.extern_aliases |= key;
                } else if key != 0 {
                    self.ranges.try_push(((module, Namespace::Type, key), start, end))?;
                }
            } else if view.punct(i, b'{') {
                scopes.try_push((i, view.closing(i).unwrap_or(end)))?;
            } else if matches!(view.ident(i), Some("match" | "for" | "if" | "while")) {
                let mut outcome = Ok(());
                control_patterns(view, i, end, |from, to, visible, stop| {
                    with alloc = alloc {
                        if outcome.is_ok() {
                            outcome = self.bind_pattern(view, module, from, to, visible, stop);
                        }
                    }
                });
                outcome?;
            } else if view.is_ident(i, "let") && !conditional_let(view, i) {
                if let Some(semi) = find_stmt_semi(view, i + 1, end) {
                    let Some(eq) = field_separator(view, i + 1, semi, b'=') else { continue };
                    let to = top_colon(view, i + 1, eq).unwrap_or(eq);
                    self.bind_pattern(view, module, i + 1, to, semi + 1, end)?;
                }
            } else if matches!(view.ident(i), Some("struct" | "enum" | "union" | "mod" | "type" | "trait" | "fn" | "impl" | "const" | "static")) {
                let mut name = i + 1;
                while matches!(view.ident(name), Some("mut" | "uniq" | "ref")) {
                    name += 1;
                }
                let key = Self::key(view.path_ident(name));
                if key != 0 && !view.is_ident(i, "impl") {
                    if view.is_ident(i, "struct") && super::thread_bound_cache::struct_body_or_semi(view, i)
                        .is_some_and(|at| view.punct(at, b'(') || view.punct(at, b';'))
                    {
                        self.bind_both(module, key, start, end)?;
                    } else {
                        let namespace = if matches!(view.ident(i), Some("fn" | "const" | "static")) {
                            Namespace::Value
                        } else {
                            Namespace::Type
                        };
                        self.ranges.try_push(((module, namespace, key), start, end))?;
                    }
                }
                if view.is_ident(i, "fn") {
                    if let Some((open, close, body, stop)) = find_fn_parts(view, i) {
                        let mut outcome = Ok(());
                        each_part(view, open + 1, close, |from, to| {
                            let Some(colon) = top_colon(view, from, to) else { return };
                            with alloc = alloc {
                                if outcome.is_ok() {
                                    outcome = self.bind_pattern(view, module, from, colon, body, stop);
                                }
                            }
                        });
                        outcome?;
                    }
                }
                if matches!(view.ident(i), Some("fn" | "struct" | "enum" | "union" | "trait" | "impl" | "type")) {
                    let open = if view.is_ident(i, "impl") { i + 1 } else { i + 2 };
                    if let Some(close) = matching_angle_close(view, open) {
                        let stop = item_terminator(view, close + 1, view.is_ident(i, "fn"))
                            .map_or(end, |at| view.closing(at).unwrap_or(at));
                        let mut outcome = Ok(());
                        each_part(view, open + 1, close, |param, _| {
                            let key = Self::key(view.path_ident(param));
                            if key != 0 && outcome.is_ok() {
                                with alloc = alloc {
                                    outcome = self.ranges.try_push(((module, Namespace::Type, key), open, stop));
                                }
                            }
                        });
                        outcome?;
                    }
                }
            }
        }
        self.index_ranges();
        // Imports can precede the local module or alias that owns their path.
        imports.retain_mut(|(first, ..)| self.root_shadowed(view, *first));
        if !imports.is_empty() {
            for &(_, module, key, start, end) in imports.iter() {
                self.bind_both(module, key, start, end)?;
            }
            self.index_ranges();
        }
        Ok(())
    }

    fn root_shadowed(&self, view: &View<'_, '_>, first: usize) -> bool {
        let name = view.path_ident(first);
        if first >= 2 && view.colons(first - 2) {
            self.extern_aliases & Self::key(name) != 0
        } else {
            self.shadows(name, first, Namespace::Type)
        }
    }

    fn index_ranges(&mut self) {
        self.ranges.sort_unstable();
        let mut previous: Option<(Local, usize)> = None;
        for (key, _, end) in self.ranges.iter_mut() {
            if let Some((_, limit)) = previous.filter(|&(k, _)| k == *key) {
                *end = (*end).max(limit);
            }
            previous = Some((*key, *end));
        }
    }
}

fn legacy_root(name: Option<&str>) -> bool {
    matches!(name, Some("blaze_own" | "bstd" | "blaze_std"))
}

fn path_root(view: &View<'_, '_>, mut first: usize, in_use: bool) -> Option<(usize, bool)> {
    let mut grouped = false;
    loop {
        let entry = import_entry(view, first, in_use)?;
        grouped |= entry != first;
        if !view.has_path_prefix(entry) {
            return Some((first, grouped));
        }
        first = entry.checked_sub(3)?;
        view.path_ident(first)?;
    }
}

fn root<'a>(view: &View<'a, '_>, i: usize) -> Option<&'a str> {
    let start = i.checked_sub(3)?;
    if !view.colons(start + 1) || view.has_path_prefix(start) {
        return None;
    }
    view.path_ident(start)
}

pub(super) fn owns_vec(view: &View<'_, '_>, i: usize) -> bool {
    view.path_ident(i) == Some("Vec") && root(view, i) == Some("blaze_own")
        && view.scope.blaze_edition && !view.safety_allowed(i, RULE.rule)
}

// Return the preceding token, looking through complete outer attributes only.
fn before_outer_attrs(view: &View<'_, '_>, mut at: usize) -> Option<usize> {
    while at > 0 && view.punct(at - 1, b']') {
        let open = view.opening(at - 1)?;
        if open == 0 || !view.punct(open - 1, b'#') { break; }
        at = open - 1;
    }
    at.checked_sub(1)
}

// Both `S(field)` and `S { field: ... }` can introduce fields or construct
// values. Look past earlier fields and an optional enclosing enum variant.
fn declaration_context(view: &View<'_, '_>, mut at: usize) -> bool {
    let mut fields = view.punct(at, b'(').then_some(at);
    let mut variants = None;
    for _ in 0..super::MAX_HEADER_STEPS {
        let Some(prev) = before_outer_attrs(view, at) else { break };
        at = prev;
        if let Some(open) = view.opening(at) {
            at = open;
        } else if view.punct(at, b'{') {
            if let Some(open) = fields {
                if variants.is_some() || open < 2 || view.path_ident(open - 1).is_none()
                    || !before_outer_attrs(view, open - 1).is_some_and(|j| matches!(view.str_at(j), "{" | ","))
                {
                    return false;
                }
                variants = Some(at);
            } else {
                fields = Some(at);
            }
        } else if matches!(view.ident(at), Some("struct" | "enum" | "union"))
            && view.path_ident(at + 1).is_some()
        {
            let body = if view.is_ident(at, "enum") { variants } else { fields };
            return body.is_some() && super::thread_bound_cache::struct_body_open(view, at) == body;
        } else if view.punct(at, b'(') {
            // A label in a call looks like a parameter annotation. Require
            // a function header, including for generic parameter lists.
            if fields.is_some() || at == 0 { return false; }
            if view.is_ident(at - 1, "fn") { return true; }
            if !view.punct(at - 1, b'>') {
                return at >= 2 && view.is_ident(at - 2, "fn");
            }
            return (at.saturating_sub(super::MAX_HEADER_STEPS)..at).rev()
                .find(|&j| view.is_ident(j, "fn") && view.punct(j + 2, b'<'))
                .and_then(|j| super::parameter_list(view, j + 2))
                .is_some_and(|(open, _)| open == at);
        } else if matches!(view.str_at(at), "|" | ";" | "let" | "static" | "return")
            || (view.is_ident(at, "fn") && view.path_ident(at + 1).is_some())
        {
            break;
        }
    }
    false
}

// Only a paired header enclosing the annotation can justify looking past
// a comma. A closure in an earlier argument has already closed.
fn closure_parameter(view: &View<'_, '_>, colon: usize) -> bool {
    let mut at = colon;
    for _ in 0..super::MAX_HEADER_STEPS {
        if at == 0 { break; }
        at -= 1;
        if let Some(open) = view.opening(at) {
            at = open;
        } else if view.punct(at, b'|') {
            return super::closure_body_start(view, at, view.len())
                .is_some_and(|body| body > colon + 1);
        } else if matches!(view.str_at(at), "(" | "[" | "{" | ";" | "=") {
            break;
        }
    }
    false
}

// Look through tuple fields and nested type arguments. An initializer resets
// the context even when the binding itself had a type annotation.
fn type_site(view: &View<'_, '_>, mut at: usize) -> bool {
    let mut earlier_argument = false;
    let mut saw_in = false;
    let mut saw_expr_op = false;
    let mut closers = 0usize;
    let mut outer_angle = None;
    for _ in 0..super::MAX_HEADER_STEPS {
        if at == 0 { break; }
        if at >= 2 && view.colons(at - 2) {
            at -= 2;
            continue;
        }
        let Some(prev) = before_outer_attrs(view, at) else { break };
        at = prev;
        if let Some(open) = view.opening(at) {
            at = open;
        } else if view.punct(at, b'>') && !(at > 0 && view.pair(at - 1, b'-', b'>')) {
            closers += 1;
        } else if view.punct(at, b'<') && closers > 0 {
            closers -= 1;
        } else if view.punct(at, b',') {
            earlier_argument = true;
        } else if !earlier_argument && view.is_ident(at, "as") {
            // Unpaired angles are comparisons or shifts. For a nested cast
            // target, the outermost opening angle must close after the use.
            return !saw_expr_op && closers == 0
                && outer_angle.map_or(true, |open| matching_angle_close(view, open).is_some());
        } else if view.punct(at, b'|') {
            // A bare pipe can be OR or the end of a closure header. Neither
            // carries an earlier annotation into the following expression.
            return false;
        } else if matches!(view.str_at(at), "+" | "-" | "/" | "%" | "^")
            || (view.punct(at, b'*') && !matches!(view.ident(at + 1), Some("const" | "mut")))
            || (view.punct(at, b'&') && at > 0
                && !matches!(view.str_at(at - 1), "as" | "mut" | "const" | "&" | "<" | "(" | "[" | ","))
        {
            // An earlier cast ends at a binary operator. Keep looking for
            // independent type context such as a trait bound after `+`.
            saw_expr_op = true;
        } else if view.punct(at, b'(') {
            if let Some(prev) = before_outer_attrs(view, at) {
                if prev > 0 && view.pair(prev - 1, b'-', b'>') { return true; }
                if (view.path_ident(prev).is_some()
                    && !matches!(view.ident(prev), Some("fn" | "pub" | "crate" | "super" | "in" | "self")))
                    || matches!(view.str_at(prev), ")" | "]" | ">")
                {
                    return declaration_context(view, at);
                }
            }
            earlier_argument = false;
        } else if view.punct(at, b'<') {
            outer_angle = Some(at);
            // In a preceding argument this can be a comparison. Require
            // evidence from the enclosing type or generic parameter list.
            if at >= 2 && (view.colons(at - 2)
                || matches!(view.ident(at - 2), Some("fn" | "trait" | "type" | "enum")))
            {
                return true;
            }
            earlier_argument = false;
        } else if !earlier_argument && view.punct(at, b':') && at >= 2 {
            let Some(prev) = before_outer_attrs(view, at - 1) else { return false };
            if matches!(view.str_at(prev), "{" | "," | "(" | "|") {
                return declaration_context(view, at)
                    || (matches!(view.str_at(prev), "," | "|") && closure_parameter(view, at));
            }
            return true;
        } else if view.is_ident(at, "in") {
            saw_in = true;
        } else if view.is_ident(at, "for") {
            // Only the target of a trait impl is a type. A loop's iterator is a value.
            return !saw_in && !earlier_argument
                && (at.saturating_sub(super::MAX_HEADER_STEPS)..at).rev()
                    .find(|&j| matches!(view.str_at(j), "impl" | "{" | ";" | "fn" | "let"))
                    .is_some_and(|j| view.is_ident(j, "impl"));
        } else if matches!(view.str_at(at), "where" | "struct")
            || (view.is_ident(at, "union") && view.path_ident(at + 1).is_some())
            || (!earlier_argument && (matches!(view.str_at(at), ":" | "pub" | "impl")
                || (at > 0 && view.pair(at - 1, b'-', b'>'))))
        {
            return true;
        } else if matches!(view.str_at(at), "=" | "{") {
            // Type aliases and enum variants can contain unnamed fields.
            let item = if view.punct(at, b'=') { "type" } else { "enum" };
            for j in (at.saturating_sub(super::MAX_HEADER_STEPS)..at).rev() {
                if view.is_ident(j, item) { return true; }
                if matches!(view.str_at(j), "{" | "}" | ";" | "=" | "fn" | "let" | "const" | "static") { break; }
            }
            return false;
        } else if matches!(view.str_at(at), ";" | "let" | "fn" | "return") {
            return false;
        }
    }
    false
}

// Keep the element type outside both edits so nested wrappers can migrate independently.
fn type_plan(view: &View<'_, '_>, i: usize, range: Span, text: &'static str) -> Option<Plan> {
    let open = i + 1;
    let close = matching_angle_close(view, open)?;
    // A following operand can turn the angle brackets into comparisons.
    if view.colons(close + 1) || view.pair(close + 1, b'=', b'=') || !matches!(view.str_at(close + 1),
        "" | "," | ";" | ">" | ")" | "]" | "}" | "{" | "=" | ":" | "+" | "|" | "where" | "using" | "for")
    {
        return None;
    }
    let mut at = open + 1;
    let mut separator = None;
    while at < close {
        if (at == open + 1 || view.punct(at - 1, b','))
            && !matches!(view.kind(at), Some(K::Ident | K::Raw | K::Life | K::P(b'&' | b'*' | b'(' | b'[' | b'<' | b':')))
        {
            return None;
        }
        if matches!(view.str_at(at), "!" | "|" | ";" | "=")
            || view.pair(at, b'&', b'&') || view.pair(at, b'<', b'=')
        {
            return None;
        }
        if view.colons(at) {
            at += 1;
        } else if view.punct(at, b':') {
            return None;
        } else if view.punct(at, b',') {
            if at + 1 != close && separator.replace(at).is_some() {
                return None;
            }
        } else if view.punct(at, b'<') {
            at = matching_angle_close(view, at)?;
        } else if let Some(end) = view.closing(at) {
            at = end;
        }
        at += 1;
    }
    if close == open + 1 {
        return None;
    }
    if view.kind(open + 1) == Some(K::Life) {
        let comma = separator?;
        if comma != open + 2 || view.path_ident(i) != Some("ABox") || view.kind(comma + 1) == Some(K::Life) {
            return None;
        }
        let delete = Span::new(view.tok(open + 1)?.start, view.tok(comma + 1)?.start);
        return Some(Plan::ReplaceAndDelete { range, text, delete });
    }
    let Some(comma) = separator else { return Some(Plan::Replace { range, text }) };
    // Avoid deleting a range with its own independent wrapper edits.
    if (comma + 1..close).any(|j| matches!(view.path_ident(j), Some("GuardedVec" | "CapVec" | "ABox"))
        || owns_vec(view, j)) {
        return None;
    }
    Some(Plan::ReplaceAndDelete { range, text, delete: view.span(comma, close - 1) })
}

pub(super) fn check_at(
    view: &View<'_, '_>, cands: &mut Vec<Cand>, i: usize, in_use: bool, locals: &Locals,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    let (kind, replacement) = match view.path_ident(i) {
        Some("Vec") if owns_vec(view, i) => (0, "bstd::cap::Vec"),
        Some("GuardedVec" | "CapVec") => (1, "bstd::cap::Vec"),
        Some("ABox") => (2, "bstd::cap::Box"),
        Some(_) | None => return Ok(()),
    };
    let Some(tok) = view.tok(i) else { return Ok(()) };
    if !view.scope.blaze_edition || view.safety_allowed(i, RULE.rule) || tok.after_dot()
        || (tok.is_decl_name() && (in_use || i == 0 || !view.is_ident(i - 1, "as")))
        || (i > 0 && matches!(view.ident(i - 1), Some("const" | "static" | "let")))
        || (i >= 2 && matches!(view.ident(i - 1), Some("mut" | "uniq" | "ref"))
            && matches!(view.ident(i - 2), Some("let" | "static")))
        || (view.punct(i + 1, b':') && !view.colons(i + 1))
    {
        return Ok(());
    }
    // A grouped import inherits the path before its opening brace. Resolve
    // that path for ownership, but never replace a prefix shared by siblings.
    let Some((first, grouped)) = path_root(view, i, in_use) else { return Ok(()) };
    let absolute = first >= 2 && view.colons(first - 2);
    let is_type = in_use || type_site(view, first);
    if first == i {
        let name = view.path_ident(i);
        let namespace = if is_type { Namespace::Type } else { Namespace::Value };
        if absolute || locals.shadows(name, i, namespace)
            || (!is_type && view.colons(i + 1) && locals.shadows(name, i, Namespace::Type))
        {
            return Ok(());
        }
    } else if !legacy_root(view.path_ident(first)) || locals.root_shadowed(view, first) {
        return Ok(());
    }
    let ambiguous_glob = first == i && locals.shadows(Some("*"), i, Namespace::Type);
    let first = if grouped { i } else { first };
    let range = view.span(first, i);
    let plan = if in_use || !is_type || ambiguous_glob || locals.shadows(Some("bstd"), i, Namespace::Type) {
        Plan::None
    } else {
        type_plan(view, i, range, replacement).unwrap_or(Plan::None)
    };
    cands.try_push(Cand { template: RULE.template, range, arg: Some(Arg::Int(kind)), plan })?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, assert_fix, found};
    use crate::{Findings, Level, RootMarks, Rule, RuleSet, Scope, Step, Template, TestBits, Unit, lint};

    #[test]
    fn permits_manual_guards_but_reports_allocator_paths_even_in_tests() {
        let rule = Rule::LegacyContainerWrapper;
        let src = "fn f(g: LinearGuard<T>, v: blaze_own::Vec<T, A>) { blaze_own::LinearGuard::new(v, release); }";
        for scope in [FILE, Scope::file(TestBits::CFG, false, false)] {
            assert!(found(rule, src, scope).is_empty());
            assert_eq!(found(rule, src, scope.in_blaze_edition()), [
                ("allocator-vec", "blaze_own::Vec"),
            ]);
        }
    }

    #[test]
    fn deleted_wrappers_remain_edition_errors_during_guard_rollout() {
        let marks = RootMarks::NONE.with_blaze_edition(true);
        let rules = marks.rules(Step::Rust.rules());
        let levels = marks.levels(Step::Rust.levels());
        let alloc = blaze_own::testing::heap().alloc();
        let guard = Unit { text: "type G = LinearGuard<T, F>;", holes: &[], scope: marks.scope(FILE) };
        let mut out = Findings::new_in(alloc);
        assert!(lint(&rules, &guard, alloc, &mut out).is_ok());
        assert!(out.list.is_empty());
        for (text, owner) in [
            ("type V = ABox<T>;", Template::LegacyContainerWrapper),
            ("type V = UnmanagedVec<T>;", Template::LegacyVecInBlazeEdition),
            ("type V = FrameVec<T>;", Template::LegacyVecInBlazeEdition),
        ] {
            let unit = Unit { text, holes: &[], scope: marks.scope(FILE) };
            let mut out = Findings::new_in(alloc);
            assert!(lint(&rules, &unit, alloc, &mut out).is_ok());
            assert_eq!(out.list.len(), 1);
            assert_eq!(out.list.first().map(|finding| finding.template), Some(owner));
            assert_eq!(levels.of(owner.rule()), Level::Error);
        }
    }

    #[test]
    fn preserves_element_types_and_strips_only_the_allocator() {
        assert_fix(
            Rule::LegacyContainerWrapper,
            "type T = (GuardedVec<ABox<T>>, CapVec<K>, blaze_own::Vec<U, A>, ::blaze_own::Vec);",
            "type T = (bstd::cap::Vec<bstd::cap::Box<T>>, bstd::cap::Vec<K>, bstd::cap::Vec<U>, ::blaze_own::Vec);",
        );
        assert_fix(
            Rule::LegacyContainerWrapper,
            "type V = ::blaze_own::Vec<Result<(T, U), blaze_own::ABox<V>>, Pool<A, B>,>;",
            "type V = ::bstd::cap::Vec<Result<(T, U), bstd::cap::Box<V>>>;",
        );
        assert_fix(
            Rule::LegacyContainerWrapper,
            "use blaze_own::Vec; fn f() -> blaze_own::Vec<u8> { blaze_own::Vec::new() }",
            "use blaze_own::Vec; fn f() -> bstd::cap::Vec<u8> { blaze_own::Vec::new() }",
        );
    }

    #[test]
    fn type_arguments_are_migrated_only_on_type_applications() {
        let rule = Rule::LegacyContainerWrapper;
        assert_fix(
            rule,
            "struct S { #[cfg(all())] ok: ABox<T> } enum E { #[cfg(all())] X { #[cfg(all())] x: ABox<T> } }",
            "struct S { #[cfg(all())] ok: bstd::cap::Box<T> } enum E { #[cfg(all())] X { #[cfg(all())] x: bstd::cap::Box<T> } }",
        );
        assert_fix(
            rule,
            "struct S<const N: usize = 1> { f: fn(), x: ABox<T> } struct Tuple<const N: usize>(ABox<T>);",
            "struct S<const N: usize = 1> { f: fn(), x: bstd::cap::Box<T> } struct Tuple<const N: usize>(bstd::cap::Box<T>);",
        );
        assert_fix(
            rule,
            "struct S { ok: ABox<T> } union U { x: ABox<T> } struct Pair<T>(ABox<T>, T);",
            "struct S { ok: bstd::cap::Box<T> } union U { x: bstd::cap::Box<T> } struct Pair<T>(bstd::cap::Box<T>, T);",
        );
        assert_fix(
            rule,
            "enum E { A(ABox<T>), B { x: ABox<T> } } fn f(a: (), b: ABox<T>) -> (ABox<T>, T) {}",
            "enum E { A(bstd::cap::Box<T>), B { x: bstd::cap::Box<T> } } fn f(a: (), b: bstd::cap::Box<T>) -> (bstd::cap::Box<T>, T) {}",
        );
        assert_fix(
            rule,
            "type T<'a> = (blaze_own::ABox<'a, u8>, ABox<U, Pool>, CapVec<V, A>, GuardedVec<W, A>);",
            "type T<'a> = (bstd::cap::Box<u8>, bstd::cap::Box<U>, bstd::cap::Vec<V>, bstd::cap::Vec<W>);",
        );
        for src in [
            "use blaze_own::Vec; type V = Vec<u8, Pool>;",
            "use blaze_own::ABox;",
            "use bstd::GuardedVec;",
            "fn f() { blaze_own::Vec::new_in(pool); }",
            "fn f() { ABox::new_in(pool); }",
            "fn f() { GuardedVec::<T, A>::new_in(pool); }",
            "fn f() { CapVec<T>::new_in(pool); }",
            "fn f() { test(ABox < lo, hi > 0); }",
            "fn f() { test(ABox < lo, hi > !false); }",
            "fn f() { test(ABox < lo, hi > -x); }",
            "fn f() { test(ABox < lo && ready, hi > !false); }",
            "fn f() { test(x < y, ABox < lo, hi >= z); }",
            "fn f() { test(v as T, ABox < lo, hi > { false }); }",
            "fn f() { let _ = S { ok: test(ABox < lo, hi >= z) }; }",
            "fn f() { let _ = S { ok: union(ABox < lo, hi >= z) }; }",
            "fn f() { let _ = S { ok: ABox < lo, hi: x > y }; }",
            "fn f() { let _ = S { x: other(), ok: (ABox < lo, hi >= z) }; }",
            "fn f() { S { #[cfg(all())] ok: (ABox < lo, hi >= z) } }",
        ] {
            assert_fix(rule, src, src);
        }
    }

    #[test]
    fn only_impl_for_introduces_a_target_type() {
        let rule = Rule::LegacyContainerWrapper;
        let src = "fn f() { let ABox = 1; for _ in [(ABox < lo, hi >= z)] {} }";
        assert!(found(rule, src, FILE.in_blaze_edition()).is_empty());
        assert_fix(rule, "impl Trait for ABox<T> {}", "impl Trait for bstd::cap::Box<T> {}");
    }

    #[test]
    fn named_arguments_are_values_even_when_the_angles_balance() {
        let rule = Rule::LegacyContainerWrapper;
        for src in [
            "fn f() { let ABox = 1; h(ok: ABox < 2, n: 3 >= 4); }",
            "fn f() { let ABox = 1; h(x, ok: ABox < lo, hi >= z); }",
            "fn f() { let ABox = 1; let _ = S { flags: x | y, ok: (ABox < lo, hi >= z) }; }",
            "fn f() { let ABox = 1; h(x | y, ok: (ABox < lo, hi >= z)); }",
            "fn f() { let ABox = 1; h(|x: T| x, ok: (ABox < lo, hi >= z)); }",
            "fn f() { let ABox = 1; let _ = |x: T| (ABox < lo, hi >= z); }",
        ] {
            assert!(found(rule, src, FILE.in_blaze_edition()).is_empty(), "{src}");
        }
        for src in ["type X = ABox<2, A>;", "type X = ABox<T, 3>;", "type X = ABox<T, n: U>;"] {
            assert_fix(rule, src, src);
        }
        assert_fix(
            rule,
            "fn f() { let ABox = 1; let _ = |x: ABox<T>| x; }",
            "fn f() { let ABox = 1; let _ = |x: bstd::cap::Box<T>| x; }",
        );
        assert_fix(
            rule,
            "fn f() { let ABox = 1; let _ = |x: T, y: ABox<T>| y; }",
            "fn f() { let ABox = 1; let _ = |x: T, y: bstd::cap::Box<T>| y; }",
        );
        assert_fix(
            rule,
            "fn f<T>(x: ABox<m::T>, y: ABox<T>) {}",
            "fn f<T>(x: bstd::cap::Box<m::T>, y: bstd::cap::Box<T>) {}",
        );
    }

    #[test]
    fn destructured_values_shadow_only_after_matching_and_within_scope() {
        let rule = Rule::LegacyContainerWrapper;
        let scope = FILE.in_blaze_edition();
        for src in [
            "fn f() { let (ABox, _) = (1, 2); let _ = ABox + 1; }",
            "fn f() { let S { value: ABox } = s; use_value(ABox); }",
            "fn f() { if let Some(ABox) = x { use_value(ABox); } }",
            "fn f() { while let Some(ABox) = next() { use_value(ABox); } }",
            "fn f() { for (ABox, _) in pairs { use_value(ABox); } }",
            "fn f() { match x { Some(ABox) if ABox > 0 => ABox, None => 0 } }",
        ] {
            assert!(found(rule, src, scope).is_empty(), "{src}");
        }
        for src in [
            "fn f() { let (ABox, _) = (ABox, 2); use_value(ABox); }",
            "fn f() { let (ABox, _) = pair; let _: ABox<T> = ABox; }",
            "fn f() { if let Some(ABox) = x { use_value(ABox); } else { use_value(ABox); } }",
            "fn f() { match x { Some(ABox) => ABox, None => ABox } }",
        ] {
            assert_eq!(found(rule, src, scope), [("legacy-box", "ABox")], "{src}");
        }
    }

    #[test]
    fn parameter_names_shadow_only_values_in_their_body() {
        let rule = Rule::LegacyContainerWrapper;
        let scope = FILE.in_blaze_edition();
        assert!(found(rule, "fn f(ABox: u8) -> u8 { ABox }", scope).is_empty());
        assert_eq!(found(rule, "fn f(ABox: u8) { let _: ABox<T> = ABox; } fn g() { ABox }", scope),
            [("legacy-box", "ABox"), ("legacy-box", "ABox")]);
    }

    #[test]
    fn type_and_value_shadows_are_independent() {
        let rule = Rule::LegacyContainerWrapper;
        for src in [
            "fn f() { let ABox = 1; test(x as u32 + ABox < lo, hi >= z); }",
            "fn f() { let ABox = 1; test(x as u32 >> ABox < lo, hi >= z); }",
            "fn f() { let ABox = 1; test(x as u32 << ABox < lo, hi >= z); }",
            "fn f() { let ABox = 1; test(x as u32 > ABox < lo, hi >= z); }",
            "fn f() { let ABox = 1; test(x as u32 < ABox < lo, hi >= z); }",
        ] {
            assert!(found(rule, src, FILE.in_blaze_edition()).is_empty(), "{src}");
        }
        assert_fix(
            rule,
            "fn f() { let ABox = 1; test(x as Pair<Vec<u8>, ABox<u8>>); }",
            "fn f() { let ABox = 1; test(x as Pair<Vec<u8>, bstd::cap::Box<u8>>); }",
        );
        assert_fix(
            rule,
            "fn f() { let ABox = 1; test(x as &ABox<u8>); }",
            "fn f() { let ABox = 1; test(x as &bstd::cap::Box<u8>); }",
        );
        assert_fix(
            rule,
            "fn f() { let ABox = 1; let x: ABox<T> = make(ABox); }",
            "fn f() { let ABox = 1; let x: bstd::cap::Box<T> = make(ABox); }",
        );
        assert_fix(rule, "fn f() { let x: ABox<T>=make(); }", "fn f() { let x: bstd::cap::Box<T>=make(); }");
        assert_fix(
            rule,
            "fn ABox() {} const CapVec: u8 = 1; static GuardedVec: u8 = 2; type T = (ABox<U>, CapVec<U>, GuardedVec<U>);",
            "fn ABox() {} const CapVec: u8 = 1; static GuardedVec: u8 = 2; type T = (bstd::cap::Box<U>, bstd::cap::Vec<U>, bstd::cap::Vec<U>);",
        );
        for src in [
            "union ABox<T> { x: T } type X = ABox<u8>;",
            "use bstd::cap::Vec as ABox; type X = ABox<u8>;",
            "use bstd::cap::Vec as ABox; fn f() { ABox::new(); }",
            "use blaze_own::{Vec as ABox}; type X = ABox<u8>;",
        ] {
            assert!(found(rule, src, FILE.in_blaze_edition()).is_empty(), "{src}");
        }
        assert_eq!(found(rule, "type ABox = T; fn f() { ABox(); }", FILE.in_blaze_edition()),
            [("legacy-box", "ABox")]);
    }

    #[test]
    fn local_constructors_and_imports_bind_types_and_values() {
        let rule = Rule::LegacyContainerWrapper;
        let scope = FILE.in_blaze_edition();
        for src in [
            "struct ABox(u8); fn f() { let _ = ABox(1); }",
            "struct ABox; fn f() { let _: ABox = ABox; }",
            "struct ABox<T>(T); fn f() { let _: ABox<u8> = ABox(1); }",
            "mod local { pub struct ABox<T>(T); } use local as bstd; use bstd::ABox; type X = ABox<u8>;",
            "use bstd::ABox; use local as bstd; fn f() { let _: ABox<u8> = ABox(1); }",
            "use local::bstd as x; use x::ABox; fn f() { let _: ABox<u8> = ABox(1); }",
            "use local as a; use a::b::ABox; fn f() { let _: ABox<u8> = ABox(1); }",
            "use bstd::Other as ABox; fn f() { let _: ABox<u8> = ABox(1); }",
            "use blaze_std::ABox; use bstd::blaze_std; fn f() { let _: ABox<u8> = ABox(1); }",
        ] {
            assert!(found(rule, src, scope).is_empty(), "{src}");
        }
        assert_eq!(found(rule, "use bstd::ABox; fn f() { let _: ABox<u8> = ABox(1); }", scope),
            [("legacy-box", "bstd::ABox"), ("legacy-box", "ABox"), ("legacy-box", "ABox")]);
    }

    #[test]
    fn uncertain_globs_block_only_bare_rewrites_in_their_scope() {
        let rule = Rule::LegacyContainerWrapper;
        for src in [
            "mod local { pub struct ABox<T>(pub T); } use local::*; type X = ABox<u8>;",
            "type X = (ABox<T>, CapVec<T>, GuardedVec<T>); use local::{Other, *};",
            "use blaze_own::*; mod blaze_own {} type X = ABox<T>;",
        ] {
            assert_fix(rule, src, src);
        }
        assert_fix(
            rule,
            "mod m { use local::*; type X = (ABox<T>, blaze_own::ABox<T>); } use blaze_own::*; type Y = ABox<T>;",
            "mod m { use local::*; type X = (ABox<T>, bstd::cap::Box<T>); } use blaze_own::*; type Y = bstd::cap::Box<T>;",
        );
    }

    #[test]
    fn local_roots_and_aliases_stop_at_module_boundaries() {
        let rule = Rule::LegacyContainerWrapper;
        for src in [
            "extern crate self as bstd; type X = blaze_own::ABox<u8>;",
            "extern crate bstd; type X = blaze_own::ABox<u8>;",
            "use other::bstd::{self}; type X = blaze_own::ABox<u8>;",
            "use other::bstd::{self, Foo}; type X = blaze_own::ABox<u8>;",
            "use other::bstd::{Foo, self}; type X = blaze_own::ABox<u8>;",
        ] {
            assert_eq!(found(rule, src, FILE.in_blaze_edition()), [("legacy-box", "blaze_own::ABox")]);
            assert_fix(rule, src, src);
        }
        assert_fix(
            rule,
            "extern crate bstd as local; type X = blaze_own::ABox<u8>;",
            "extern crate bstd as local; type X = bstd::cap::Box<u8>;",
        );
        assert_fix(
            rule,
            "use other::bstd::{self as local}; type X = blaze_own::ABox<u8>;",
            "use other::bstd::{self as local}; type X = bstd::cap::Box<u8>;",
        );
        for src in [
            "mod bstd {} type X = blaze_own::ABox<u8>;",
            "use other as bstd; type X = blaze_own::Vec<u8, Pool>;",
        ] {
            assert_fix(rule, src, src);
        }
        for src in [
            "extern crate self as blaze_own; type X = blaze_own::Vec<u8, A>;",
            "extern crate self as blaze_own; type X = ::blaze_own::Vec<u8, u16>;",
            "extern crate other as bstd; mod child { type X = ::bstd::ABox<u8>; }",
            "extern crate self as blaze_std; use ::blaze_std::ABox; type X = ABox<u8>;",
            "mod blaze_own { pub struct ABox<T>(T); } use blaze_own::ABox; type X = ABox<u8>;",
            "use blaze_own::{ABox}; mod blaze_own { pub struct ABox<T>(T); } type X = ABox<u8>;",
            "extern crate other as blaze_own; type X = blaze_own::Vec<u8, A>;",
            "extern crate blaze_own; type X = blaze_own::Vec<u8, A>;",
            "mod bstd { pub struct CapVec<T>(T); } fn f(x: bstd::CapVec<u8>) {}",
            "mod blaze_std { pub struct ABox<T>(T); } fn f(x: blaze_std::ABox<u8>) {}",
            "use other as bstd; type X = bstd::CapVec<u8>;",
            "use other as blaze_std; type X = blaze_std::ABox<u8>;",
            "use other::blaze_std::{self}; type X = blaze_std::ABox<u8>;",
            "use other::blaze_own::{self}; type X = blaze_own::ABox<u8>;",
        ] {
            assert!(found(rule, src, FILE.in_blaze_edition()).is_empty(), "{src}");
        }
        assert_fix(
            rule,
            "struct ABox; mod child { type X = ABox<T>; } type Y = ABox<T>;",
            "struct ABox; mod child { type X = bstd::cap::Box<T>; } type Y = ABox<T>;",
        );
        assert_fix(
            rule,
            "mod blaze_own {} type X = (blaze_own::Vec<T, A>, ::blaze_own::Vec<T, A>);",
            "mod blaze_own {} type X = (blaze_own::Vec<T, A>, ::bstd::cap::Vec<T>);",
        );
        assert_fix(
            rule,
            "use other as blaze_own; type X = blaze_own::Vec<T, A>; mod child { type Y = blaze_own::Vec<T, A>; }",
            "use other as blaze_own; type X = blaze_own::Vec<T, A>; mod child { type Y = bstd::cap::Vec<T>; }",
        );
    }

    #[test]
    fn local_names_end_at_their_own_scope() {
        let rule = Rule::LegacyContainerWrapper;
        assert_fix(
            rule,
            "mod inner { struct ABox; } fn f(x: ABox<u8>) {}",
            "mod inner { struct ABox; } fn f(x: bstd::cap::Box<u8>) {}",
        );
        assert_fix(
            rule,
            "fn f<ABox>(x: ABox) {} type B = ABox<u8>;",
            "fn f<ABox>(x: ABox) {} type B = bstd::cap::Box<u8>;",
        );
        assert_fix(
            rule,
            "mod inner { use old::ABox; type X = ABox<u8>; } type B = ABox<u8>;",
            "mod inner { use old::ABox; type X = ABox<u8>; } type B = bstd::cap::Box<u8>;",
        );
    }

    #[test]
    fn declarations_and_unrelated_paths_are_never_renamed() {
        let rule = Rule::LegacyContainerWrapper;
        let declarations = "struct ABox; enum ABox {} type ABox = T; trait ABox {} fn CapVec() {}
            fn f() { let CapVec = 0; let mut ABox = 1; x.CapVec(); } const ABox: u8 = 1; mod ABox {}";
        assert!(found(rule, declarations, FILE.in_blaze_edition()).is_empty());
        for src in [
            "struct ABox; fn f(x: ABox) {}",
            "use legacy::ABox; fn f(x: ABox) {}",
            "use legacy::Other as ABox; fn f(x: ABox) {}",
            "use legacy::{Other as ABox}; fn f(x: ABox) {}",
            "fn f<ABox>(x: ABox) {}",
            "struct S<ABox>(ABox); enum E<ABox> { X(ABox) }",
            "trait T<ABox> { fn take(x: ABox); } impl<ABox> S<ABox> {}",
            "fn f() { let ABox = make(); ABox::call(); }",
            "fn ABox() {} fn g() { ABox(); }",
            "const ABox: u8 = 1; static CapVec: u8 = 2; fn g() { h(ABox, CapVec); }",
            "fn f(x: CapVec) {} enum CapVec {}",
            "type GuardedVec = T; fn f(x: GuardedVec) {}",
            "trait LinearGuard {} fn f(x: impl LinearGuard) {}",
            "type T = legacy::ABox<T>;",
            "type T = (custom::CapVec<T>, crate::ABox<T>, legacy::bstd::LinearGuard<T>);",
            "use foo::{CapVec, GuardedVec};",
        ] {
            assert!(found(rule, src, FILE.in_blaze_edition()).is_empty(), "{src}");
        }
        assert_fix(rule, "struct ABox; type X = blaze_std::ABox<T>;", "struct ABox; type X = bstd::cap::Box<T>;");
        for src in [
            "use bstd::{CapVec, GuardedVec};",
            "type V = blaze_own::Vec<T, A;",
            "type V = blaze_own::Vec<T,,A>;",
            "type V = blaze_own::Vec<T,A,B>;",
            "type V = blaze_own::Vec<>;",
        ] {
            assert_fix(rule, src, src);
        }
    }

    #[test]
    fn explicit_vec_has_one_owner_even_with_a_local_expectation() {
        let rules = RuleSet::only(&[Rule::LegacyContainerWrapper, Rule::LegacyVecInBlazeEdition]);
        let alloc = blaze_own::testing::heap().alloc();
        for (text, owner) in [
            ("type V = blaze_own::Vec<u8, A>;", Template::LegacyContainerWrapper),
            (r#"#[expect(blaze::legacy_container_wrapper, reason = "adapter")]
                fn f(x: blaze_own::Vec<u8, A>) {}"#, Template::LegacyVecInBlazeEdition),
        ] {
            let unit = Unit { text, holes: &[], scope: FILE.in_blaze_edition() };
            let mut out = Findings::new_in(alloc);
            assert!(lint(&rules, &unit, alloc, &mut out).is_ok());
            assert_eq!(out.list.len(), 1);
            assert_eq!(out.list.first().map(|finding| finding.template), Some(owner));
        }
    }

    #[test]
    fn ignores_canonical_types_quoted_tokens_and_expected_uses() {
        let src = r#"
            #[expect(blaze::legacy_container_wrapper, reason = "boundary")]
            fn f(x: GuardedVec<ABox<T>>) {}
            type T = (Vec<T>, Box<T>, bstd::cap::Vec<U>, local::blaze_own::Vec<U>);
            #[doc = "CapVec"] fn g() { quote! { LinearGuard }; }
        "#;
        assert!(found(Rule::LegacyContainerWrapper, src, FILE.in_blaze_edition()).is_empty());
    }
}
