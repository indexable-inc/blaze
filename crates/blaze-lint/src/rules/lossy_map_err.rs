//! Both cause-loss rules share one token walk. Prefer lossy_map_err where
//! it applies and honor explicit suppressions before reporting.

use blaze_hash::cap::{Map, Set};
use blaze_own::{Alloc, cap::Vec};

use super::{
    ClosureBounds, Kind, LocalMacros, MacroSet, Module, Sink, View,
    ambiguous_positional_args::{argument_end, conditional_let, control_patterns, qualified_path_close},
    capability_shadowed::{each_part, each_pattern_name, top_colon},
    discarded_error::{assigns, not_an_error}, func_scan, thread_bound_cache::field_separator,
};
use crate::engine::{Cand, K, Tok};
use crate::{LintError, Rule, RuleSet, Span, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::LossyMapErr,
    template: Template::LossyMapErr,
    name: "lossy-map-err",
    lint: "lossy_map_err",
    version: 49,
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
}

struct Binding<'u> {
    name: &'u str,
    previous: Option<usize>,
    body: usize,
    end: End,
    check: Option<usize>,
    overwritten_until: usize,
}

enum Statement<'u> {
    Local(&'u str),
    Assign { index: usize, until: usize },
}

enum Arm {
    Conditional,
    CfgGated,
    StraightPrefix,
    Alternative { previous: Option<usize>, last: bool },
}

enum Control {
    Branch(usize, Arm),
    GuardEnd(Arm),
    Pattern { to: usize, start: usize, end: usize, arm: Option<Arm> },
    Format { fmt: usize, close: usize },
    Quote { close: usize },
}

/// Index only the innermost binding of each name. Save diagnostics in opening
/// order so nested calls neither rescan the body nor reverse the findings.
pub(crate) struct Bindings<'u> {
    checks: Vec<Check>,
    // Associated calls nest in their receiver. Activate each handler at its comma.
    pending: Vec<(usize, usize, Template)>,
    stack: Vec<Binding<'u>>,
    names: Map<&'u str, usize>,
    locals: Vec<(usize, Statement<'u>)>,
    // Bare places already queued by destructure and named format labels.
    skipped_names: Set<usize>,
    // A named argument overrides captures only in its own invocation.
    format_labels: Set<(usize, &'u str)>,
    refused: Option<LintError>,
    branches: Vec<(usize, Arm)>,
    // (arm end, binding) written in every alternative through this one.
    writes: Set<(usize, usize)>,
    items: Vec<(usize, usize)>,
    controls: Map<usize, Control>,
    token_macros: Option<LocalMacros>,
    format_macros: Option<LocalMacros>,
    alloc_failure_shadows: Option<Vec<AllocFailureShadow<'u>>>,
    // Innermost scope end per name. Each distinct binding saves its parent once.
    macro_shadows: Map<&'u str, usize>,
    macro_shadow_exits: Vec<(usize, &'u str, Option<usize>)>,
    closures: ClosureBounds,
    header_end: usize,
    depth: usize,
}

// Token callbacks cannot return errors. Keep the first failure until finish
// releases all scratch storage and returns it to the engine.
fn record_growth<T, U>(refused: &mut Option<LintError>, result: Result<T, blaze_own::Refused<U>>) {
    if let Err(error) = result {
        if refused.is_none() {
            *refused = Some(error.into());
        }
    }
}

impl<'u> Bindings<'u> {
    pub(crate) fn new() -> Self {
        Self {
            checks: Vec::new(), pending: Vec::new(), stack: Vec::new(), names: Map::new(),
            locals: Vec::new(), skipped_names: Set::new(), format_labels: Set::new(),
            controls: Map::new(), token_macros: None, format_macros: None,
            alloc_failure_shadows: None,
            macro_shadows: Map::new(), macro_shadow_exits: Vec::new(),
            closures: ClosureBounds::new(), refused: None,
            branches: Vec::new(), writes: Set::new(), items: Vec::new(), header_end: 0, depth: 0,
        }
    }

    pub(crate) fn refusal(&self) -> Option<LintError> {
        self.refused
    }

    pub(crate) fn active(&self) -> bool {
        self.refused.is_none() && (!self.stack.is_empty() || !self.pending.is_empty())
    }

    // An evaluated block can introduce a matcher or import before the first
    // handler and keep it across several handlers.
    pub(crate) fn observe_macro_scope(&mut self, v: &View<'u, '_>, i: usize, scope_end: usize) using alloc: Alloc<'_> {
        if self.refused.is_some() {
            return;
        }
        if v.is_ident(i, "use") {
            if v.punct(i + 1, b'<') || super::disabled_cfg(v, i) {
                return;
            }
            let _end = super::each_import(v, i + 1, |path, binding| {
                if let Some(name) = binding {
                    // Formatting and token macros share the same identity import rule.
                    if !MacroSet::Formatting.canonical_import(path, binding) {
                        with alloc = alloc { self.shadow_macro(name, scope_end); }
                    }
                }
            });
        } else if let (Some(name), Some(end)) = (v.path_ident(i + 2), v.closing(i + 3)) {
            if !super::disabled_cfg(v, i) {
                self.shadow_macro(name, scope_end);
            }
            self.header_end = self.header_end.max(end + 1);
        }
    }

    fn shadow_macro(&mut self, name: &'u str, scope_end: usize) using alloc: Alloc<'_> {
        if self.refused.is_some()
            || (MacroSet::Tokens.bit(Some(name)) == 0 && MacroSet::Formatting.bit(Some(name)) == 0)
        {
            return;
        }
        let previous = self.macro_shadows.get(name).copied();
        if previous == Some(scope_end) {
            return;
        }
        // Queue the exit first so a refused insertion needs only a non-allocating pop.
        if let Err(blaze_own::Refused { why, .. }) = self.macro_shadow_exits.try_push((scope_end, name, previous)) {
            self.refused = Some(LintError::Refused(why));
        } else if let Err(blaze_own::Refused { why, .. }) = self.macro_shadows.try_insert(name, scope_end) {
            let _uncommitted = self.macro_shadow_exits.pop();
            self.refused = Some(LintError::Refused(why));
        }
    }

    pub(crate) fn end_macro_scope(&mut self, i: usize) using alloc: Alloc<'_> {
        if self.refused.is_some() {
            return;
        }
        while self.macro_shadow_exits.last().is_some_and(|&(end, ..)| end <= i) {
            let Some((_, name, previous)) = self.macro_shadow_exits.pop() else { break };
            if let Some(parent) = previous {
                if let Err(blaze_own::Refused { why, .. }) = self.macro_shadows.try_insert(name, parent) {
                    self.refused = Some(LintError::Refused(why));
                    return;
                }
            } else {
                let _expired = self.macro_shadows.remove(name);
            }
        }
    }

    pub(crate) fn check(&mut self, v: &View<'u, '_>, i: usize, rules: &RuleSet, test: TestBits) using alloc: Alloc<'_> {
        if self.refused.is_some() {
            return;
        }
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
        let template = if rules.runs(Rule::LossyMapErr) && !test.meets(RULE.exempt) {
            if v.safety_allowed(i, Rule::LossyMapErr) {
                return;
            }
            Template::LossyMapErr
        } else if rules.runs(Rule::SwallowedErrorCause) {
            Template::SwallowedErrorCause
        } else {
            return;
        };
        let receiver = if i >= 2 && super::scope_track::is_method_at(v, i) {
            i - 2
        } else {
            let Some(root) = target_root(v, i) else { return };
            if !v.after_pipe(root) {
                let Some(comma) = argument_end(v, start, close) else { return };
                if comma < close && !not_an_error(v, comma - 1) {
                    record_growth(&mut self.refused, self.pending.try_push((comma, close, template)));
                }
                return;
            }
            if v.is_ident(start, "_") && v.punct(start + 1, b',') {
                start += 2;
            }
            let Some(last) = root.checked_sub(3) else { return };
            last
        };
        if !not_an_error(v, receiver) {
            self.handler(v, start, close, template);
        }
    }

    fn handler(&mut self, v: &View<'u, '_>, mut start: usize, close: usize, template: Template) using alloc: Alloc<'_> {
        let mut end = close - usize::from(v.punct(close - 1, b','));
        // Parentheses around the entire closure preserve its parameter.
        while start < end && v.punct(start, b'(') && v.closing(start) == Some(end - 1) {
            start += 1;
            end -= 1;
        }
        let pipe = super::after_capture_modifiers(v, start);
        let Some(bar) = func_scan::closure_close(v, pipe, end) else { return };
        let param = pipe + 1 + usize::from(v.is_ident(pipe + 1, "mut"));
        let last = bar - usize::from(v.punct(bar - 1, b','));
        let stop = top_colon(v, param, last).unwrap_or(last);
        if param >= stop {
            return;
        }
        let Some(body) = body_start(v, bar + 1, end) else { return };
        if body >= end || self.diverges(v, body, end) || self.refused.is_some() {
            return;
        }
        // A wildcard can re-tag a unit allocation failure. Require the path to
        // fill the whole body so constructors and other expressions still report.
        if stop == param + 1 && v.is_ident(param, "_")
            && v.path_ident(end - 1) == Some("AllocFailure")
            && super::path_end(v, body) == Some((end - 1, end))
        {
            if self.alloc_failure_shadows.is_none() {
                self.alloc_failure_shadows = Some(shadows_alloc_failure(v, &mut self.refused));
            }
            let owner = if body == end - 1 {
                None
            } else {
                end.checked_sub(3).and_then(|sep| super::discarded_error::associated_owner(v, sep))
                    .and_then(|(name, _)| v.path_ident(name))
            };
            let shadowed = self.alloc_failure_shadows.as_ref()
                .is_some_and(|shadows| has_shadow(shadows, owner, body));
            if !shadowed && !(owner.is_none() && self.visible("AllocFailure", body).is_some()) {
                return;
            }
        }
        // A second closure can begin immediately after this parameter list.
        self.closures.body = Some(body);
        if !self.stack.is_empty() {
            record_growth(&mut self.refused, self.branches.try_push((close, Arm::Conditional)));
        }
        self.track(v, param..stop, v.span(param, stop - 1), template, 0, body, close);
    }

    /// Any component can carry the cause. Report the whole pattern once.
    pub(super) fn track(
        &mut self, v: &View<'u, '_>, pattern: core::ops::Range<usize>, span: Span,
        template: Template, kind: u8, body: usize, close: usize,
    ) using alloc: Alloc<'_> {
        if self.refused.is_some() {
            return;
        }
        let index = self.checks.len();
        if let Err(error) = self.checks.try_push(Check { span, template, kind, used: false }) {
            self.refused = Some(error.into());
            return;
        }
        self.header_end = body;
        each_pattern_name(v, pattern.start, pattern.end, |at| {
            if let Some(name) = v.path_ident(at) {
                with alloc = alloc { self.bind(name, body, End::Token(close), Some(index)); }
            }
        });
    }

    fn bind(&mut self, name: &'u str, body: usize, end: End, check: Option<usize>) using alloc: Alloc<'_> {
        if self.refused.is_some() {
            return;
        }
        let index = self.stack.len();
        let previous = self.names.get(name).copied();
        let binding = Binding { name, previous, body, end, check, overwritten_until: 0 };
        if let Err(error) = self.stack.try_push(binding) {
            self.refused = Some(error.into());
        } else if let Err(error) = self.names.try_insert(name, index) {
            let _uncommitted = self.stack.pop();
            self.refused = Some(error.into());
        }
    }

    fn binding_index(&self, name: &str, i: usize) -> Option<usize> {
        let mut next = self.names.get(name).copied();
        while let Some(index) = next {
            if self.items.last().is_some_and(|&(_, floor)| index < floor) {
                return None;
            }
            let binding = self.stack.get(index)?;
            if i >= binding.body {
                return Some(index);
            }
            // Conditional initializers still see the previous binding.
            next = binding.previous;
        }
        None
    }

    fn visible(&self, name: &str, i: usize) -> Option<usize> {
        let index = self.binding_index(name, i)?;
        (i >= self.stack.get(index)?.overwritten_until).then_some(index)
    }

    fn read(&mut self, name: &str, i: usize) {
        let Some(index) = self.visible(name, i) else { return };
        let Some(binding) = self.stack.get(index) else { return };
        self.mark_used(binding.check);
    }

    fn mark_used(&mut self, check: Option<usize>) {
        if let Some(check) = check {
            self.checks[check].used = true;
        }
    }

    fn assign(&mut self, name: &str, i: usize) using alloc: Alloc<'_> {
        // A guard may already have overwritten this binding locally. A second
        // write in the body still counts toward the exhaustive match.
        let Some(index) = self.binding_index(name, i) else { return };
        if !self.stack.get(index).is_some_and(|binding| binding.check.is_some()) {
            return;
        }
        // Only the last alternative can extend a write into the enclosing scope.
        // A nested exhaustive conditional can in turn complete its parent arm.
        let mut until = usize::MAX;
        for (end, arm) in self.branches.iter().rev() {
            match arm {
                Arm::Conditional | Arm::CfgGated => {}
                Arm::StraightPrefix => continue,
                Arm::Alternative { previous, last } => {
                    if previous.map_or(true, |prev| self.writes.contains(&(prev, index))) {
                        if *last {
                            continue;
                        }
                        record_growth(&mut self.refused, self.writes.try_insert((*end, index)));
                    }
                }
            }
            until = *end;
            break;
        }
        // The original value remains visible throughout the RHS.
        record_growth(&mut self.refused, self.locals.try_push((self.depth, Statement::Assign { index, until })));
    }

    pub(crate) fn observe(&mut self, v: &View<'u, '_>, i: usize, tok: Tok) using alloc: Alloc<'_> {
        let closing = matches!(tok.k, K::P(b')' | b']' | b'}'));
        // Each entry is popped once. A local shadows only after its initializer.
        while self.stack.last().is_some_and(|binding| match binding.end {
            End::Token(close) => i >= close,
            End::Block(depth) => closing && self.depth == depth,
        }) {
            let Some(binding) = self.stack.pop() else { break };
            if let Some(previous) = binding.previous {
                record_growth(&mut self.refused, self.names.try_insert(binding.name, previous));
            } else {
                let _expired = self.names.remove(binding.name);
            }
        }
        if self.pending.last().is_some_and(|&(comma, ..)| comma == i) {
            if let Some((_, close, template)) = self.pending.pop() {
                self.handler(v, i + 1, close, template);
            }
        }
        if self.stack.is_empty() {
            self.locals.clear();
            self.branches.clear();
            self.items.clear();
            self.depth = 0;
            return;
        }
        while self.items.last().is_some_and(|&(end, _)| i > end) {
            let _ = self.items.pop();
        }
        while self.branches.last().is_some_and(|&(end, _)| i >= end) {
            let _ = self.branches.pop();
        }
        // An assignment in one argument takes effect before the next argument.
        // A let binding still waits for the entire initializer.
        let comma = tok.k == K::P(b',') && i >= self.header_end;
        if closing || tok.k == K::P(b';') || comma {
            while self.locals.last().is_some_and(|(depth, statement)| {
                *depth == self.depth && (!comma || matches!(statement, Statement::Assign { .. }))
            }) {
                let Some((depth, statement)) = self.locals.pop() else { break };
                match statement {
                    Statement::Local(name) => {
                        if !closing {
                            self.bind(name, i + 1, End::Block(depth), None);
                        }
                    }
                    Statement::Assign { index, until } => {
                        // A write changes the existing binding across plain
                        // blocks. Only a branch or deferred body can end it.
                        if let Some(binding) = self.stack.get_mut(index) {
                            binding.overwritten_until = binding.overwritten_until.max(until);
                        }
                    }
                }
            }
        }
        let skip = i < self.header_end || tok.in_attr()
            || self.items.last().is_some_and(|&(_, floor)| self.stack.len() == floor);
        // A cfg can remove the whole statement, including a destructuring
        // write queued at its opening delimiter. Limit writes to that target.
        let cfg_gated = !skip && i > 0 && v.punct(i - 1, b']') && !v.punct(i, b'#')
            && (super::macro_attr(v, i, "cfg") || super::macro_attr(v, i, "cfg_attr"));
        if cfg_gated {
            let end = super::scope_track::annotated_end(v, i);
            record_growth(&mut self.refused, self.branches.try_push((end + 1, Arm::CfgGated)));
        }
        if closing {
            self.depth = self.depth.saturating_sub(1);
        } else if matches!(tok.k, K::P(b'(' | b'[' | b'{')) {
            // Queue the places at the depth of the assignment, before entering
            // its left side. Index and dereference operands remain value reads.
            if !skip && i > 0 && !self.controls.contains_key(&i)
                && !matches!(v.kind(i - 1), Some(K::P(b'*' | b'!')))
            {
                if let Some(close) = v.closing(i).filter(|&end| assigns(v, end + 1)) {
                    let prev = v.kind(i - 1);
                    let index = tok.k == K::P(b'[')
                        && !v.tok(i - 1).is_some_and(|t| t.in_attr())
                        && matches!(prev, Some(K::Ident | K::Raw | K::Lit | K::P(b')' | b']' | b'}' | b'?')));
                    let block = tok.k == K::P(b'{') && !matches!(prev, Some(K::Ident | K::Raw | K::P(b'>')));
                    if !index && !block {
                        self.destructure(v, i, close);
                    }
                }
            }
            self.depth += 1;
        }
        // Keep delimiters balanced but skip the item for enclosing bindings.
        // Independent checks inside it start above the saved stack floor.
        if skip || self.refused.is_some() {
            return;
        }
        // Type commas in casts, turbofish and qualified paths cannot end an
        // assignment. Resume before the call so its arguments still count as reads.
        let type_close = if tok.k == K::P(b'<') {
            if i >= 2 && v.colons(i - 2) {
                super::scope_track::matching_angle_close(v, i)
            } else {
                qualified_path_close(v, self.header_end, i)
            }
        } else {
            super::cast_target_close(v, i)
        };
        if let Some(last) = type_close {
            self.header_end = last + 1;
            return;
        }
        if let Some(control) = self.controls.remove(&i) {
            match control {
                Control::Branch(end, arm) => record_growth(&mut self.refused, self.branches.try_push((end, arm))),
                Control::GuardEnd(body) => {
                    if let Some((_, arm)) = self.branches.last_mut() {
                        *arm = body;
                    }
                }
                Control::Format { fmt, close } => self.literal_captures(v.str_at(fmt), close),
                Control::Quote { close } => {
                    // Only interpolations read bindings, even inside nested groups.
                    for at in i + 1..close {
                        if v.punct(at, b'#') {
                            if let Some(name) = v.path_ident(at + 1) {
                                self.read(name, at + 1);
                            }
                        }
                    }
                    self.header_end = close + 1;
                }
                Control::Pattern { to, start, end, arm } => {
                    if let Some(arm) = arm {
                        record_growth(&mut self.refused, self.branches.try_push((end, arm)));
                    }
                    // The guard keyword does not introduce an ordinary if body.
                    self.header_end = to + usize::from(to == start && v.is_ident(to, "if"));
                    self.shadow(v, i, to, start, end);
                }
            }
            return;
        }
        // Loops and labeled blocks run unconditionally up to the first split or exit.
        let labeled_block = tok.k == K::P(b':') && i > 0
            && v.kind(i - 1) == Some(K::Life) && v.punct(i + 1, b'{');
        let closure = match self.closures.at(v, i, v.len()) {
            Ok(closure) => closure,
            Err(error) => {
                self.refused = Some(error);
                return;
            }
        };
        let lazy = closure.is_none() && is_lazy_op(v, i, self.header_end);
        if labeled_block || lazy || v.punct(i, b'?')
            || matches!(v.ident(i), Some("if" | "match" | "break" | "return" | "continue" | "while" | "for" | "loop"))
        {
            // A cfg gate limits writes but lets exits reach the surrounding
            // loop or labeled block. Stop at other scopes, including closures.
            for (_, arm) in self.branches.iter_mut().rev() {
                match arm {
                    Arm::CfgGated => continue,
                    Arm::StraightPrefix => *arm = Arm::Conditional,
                    Arm::Conditional | Arm::Alternative { .. } => {}
                }
                break;
            }
        }
        if labeled_block || matches!(v.ident(i), Some("else" | "loop" | "async")) {
            let open = i + 1 + usize::from(v.is_ident(i, "async") && v.is_ident(i + 1, "move"));
            if let Some(end) = v.closing(open).filter(|_| v.punct(open, b'{')) {
                let arm = if i > 0 && v.is_ident(i, "else") {
                    Arm::Alternative { previous: Some(i - 1), last: true }
                } else if labeled_block || v.is_ident(i, "loop") {
                    Arm::StraightPrefix
                } else {
                    Arm::Conditional
                };
                record_growth(&mut self.refused, self.branches.try_push((end, arm)));
            }
        } else if matches!(v.ident(i), Some("if" | "while" | "for")) {
            // The condition or iterator is evaluated before entering the body.
            if let Some(open) = super::find_loop_body_open(v, i + 1) {
                if let Some(end) = v.closing(open) {
                    let previous = i.checked_sub(2).filter(|&prev| v.is_ident(prev + 1, "else"));
                    if previous.is_some() {
                        record_growth(&mut self.refused, self.branches.try_push((open, Arm::Conditional)));
                    }
                    let arm = if v.is_ident(i, "if") && v.is_ident(end + 1, "else") {
                        Arm::Alternative { previous, last: false }
                    } else {
                        Arm::Conditional
                    };
                    record_growth(&mut self.refused, self.controls.try_insert(open, Control::Branch(end, arm)));
                }
            }
        }
        if matches!(v.ident(i), Some("match" | "if" | "while" | "for")) {
            let mut previous = None;
            control_patterns(v, i, v.len(), |from, to, start, end| {
                // Each arm ends at the next pattern or the match close.
                // Guard writes stay local through the selected body. Only
                // writes after the arrow participate in the match join.
                let arm = if to == start {
                    let body = Arm::Alternative { previous, last: v.punct(end, b'}') };
                    previous = Some(end);
                    if v.is_ident(to, "if") {
                        if let Some(arrow) = super::string_dispatch::find_top_level_arrow(v, to + 1, end) {
                            with alloc = alloc {
                                record_growth(&mut self.refused, self.controls.try_insert(arrow, Control::GuardEnd(body)));
                            }
                        }
                        Some(Arm::Conditional)
                    } else {
                        Some(body)
                    }
                } else {
                    None
                };
                with alloc = alloc {
                    let control = Control::Pattern { to, start, end, arm };
                    record_growth(&mut self.refused, self.controls.try_insert(from, control));
                }
            });
        } else if v.is_ident(i, "let") && !conditional_let(v, i) {
            let Some(semi) = func_scan::find_stmt_semi(v, i + 1, v.len()) else { return };
            let Some(eq) = field_separator(v, i + 1, semi, b'=') else { return };
            self.header_end = eq;
            // Scan the initializer normally. A gated let may disappear, so
            // its pattern cannot shadow the cause after the semicolon.
            if cfg_gated {
                return;
            }
            each_pattern_name(v, i + 1, top_colon(v, i + 1, eq).unwrap_or(eq), |at| {
                if let Some(name) = v.path_ident(at).filter(|name| self.names.get(*name).is_some()) {
                    with alloc = alloc {
                        record_growth(&mut self.refused, self.locals.try_push((self.depth, Statement::Local(name))));
                    }
                }
            });
        } else if v.is_ident(i, "fn") {
            if let Some((_, _, _, end)) = super::find_fn_parts(v, i) {
                record_growth(&mut self.refused, self.items.try_push((end, self.stack.len())));
            }
        } else if let Some((body, last)) = closure {
            record_growth(&mut self.refused, self.branches.try_push((last + 1, Arm::Conditional)));
            self.parameters(v, i, body - 1, body, last + 1);
        } else if lazy {
            // Skip whole groups, including calls with block arguments. Stop at
            // the next lazy operator so each flat operand is scanned just once.
            // A chained let pattern and its scrutinee belong to the operand.
            // Only the branch body starts a separate control region.
            let mut end = i + 2;
            let mut type_end = 0;
            while end < v.len() && !matches!(v.kind(end), Some(K::P(b';' | b',' | b')' | b']' | b'}')))
                && !is_lazy_op(v, end, type_end)
                && !v.pair(end, b'=', b'>') && !matches!(self.controls.get(&end), Some(Control::Branch(..)))
            {
                if v.colons(end) && v.punct(end + 2, b'<') {
                    let Some(last) = super::scope_track::matching_angle_close(v, end + 2) else { break };
                    end = last + 1;
                    type_end = end;
                } else if v.punct(end, b'<') {
                    end = qualified_path_close(v, i + 2, end).unwrap_or(end) + 1;
                } else if let Some(last) = super::cast_target_close(v, end) {
                    end = last + 1;
                    type_end = end;
                } else {
                    end = v.closing(end).unwrap_or(end) + 1;
                }
            }
            record_growth(&mut self.refused, self.branches.try_push((end, Arm::Conditional)));
        } else if tok.k == K::P(b'!') && i > 0 {
            self.macro_args(v, i);
        } else if let Some(name) = v.path_ident(i) {
            if !self.skipped_names.remove(&i) && !tok.after_dot() && !tok.after_colons() && !tok.is_decl_name()
                && !v.punct(i + 1, b':') && !(v.punct(i + 1, b'!') && !v.punct(i + 2, b'='))
            {
                if !assigns(v, i + 1) || i > 0 && v.punct(i - 1, b'*') {
                    self.read(name, i);
                } else {
                    self.assign(name, i);
                }
            }
        }
    }

    /// Queue bare places at the assignment depth so the RHS still sees the
    /// original binding. The normal walk reads projections and dereferences.
    fn destructure(&mut self, v: &View<'u, '_>, open: usize, close: usize) using alloc: Alloc<'_> {
        let mut groups = Vec::new();
        record_growth(&mut self.refused, groups.try_push((open, close)));
        while let Some((start, end)) = groups.pop() {
            if self.refused.is_some() {
                break;
            }
            each_part(v, start + 1, end, |from, to| {
                if self.refused.is_some() {
                    return;
                }
                let at = if v.punct(start, b'{') {
                    top_colon(v, from, to).map_or(from, |colon| colon + 1)
                } else {
                    from
                };
                with alloc = alloc {
                    if at + 1 == to {
                        if let Some(name) = v.path_ident(at) {
                            record_growth(&mut self.refused, self.skipped_names.try_insert(at));
                            self.assign(name, at);
                        }
                    } else if let Some(group) = assignee_group(v, at).filter(|&(_, last)| last + 1 == to) {
                        record_growth(&mut self.refused, groups.try_push(group));
                    }
                }
            });
        }
        groups.free();
    }

    fn parameters(
        &mut self, v: &View<'u, '_>, open: usize, close: usize, body: usize, end: usize,
    ) using alloc: Alloc<'_> {
        self.header_end = body;
        each_part(v, open + 1, close, |from, to| {
            with alloc = alloc {
                self.shadow(v, from, top_colon(v, from, to).unwrap_or(to), body, end);
            }
        });
    }

    fn shadow(&mut self, v: &View<'u, '_>, from: usize, to: usize, start: usize, end: usize) using alloc: Alloc<'_> {
        each_pattern_name(v, from, to, |at| {
            if let Some(name) = v.path_ident(at).filter(|name| self.names.get(*name).is_some()) {
                with alloc = alloc { self.bind(name, start, End::Token(end), None); }
            }
        });
    }

    fn diverges(&mut self, v: &View<'u, '_>, mut at: usize, mut end: usize) -> bool using alloc: Alloc<'_> {
        // Peel only groups enclosing the entire result.
        while at < end && (v.punct(at, b'{') || v.punct(at, b'(')) && v.closing(at) == Some(end - 1) {
            at += 1;
            end -= 1;
        }
        matches!(v.ident(at), Some("panic" | "unreachable" | "todo" | "unimplemented"))
            && v.punct(at + 1, b'!')
            && self.known_macro(v, at + 1, MacroSet::Formatting)
    }

    fn known_macro(&mut self, v: &View<'u, '_>, bang: usize, set: MacroSet) -> bool using alloc: Alloc<'_> {
        let leaf = v.path_ident(bang - 1);
        if !v.has_path_prefix(bang - 1) && leaf.is_some_and(|name| self.macro_shadows.contains_key(name)) {
            return false;
        }
        let masks = if matches!(set, MacroSet::Tokens) { &mut self.token_macros } else { &mut self.format_macros };
        if masks.is_none() {
            match super::macro_masks(v, set) {
                Ok(local) => *masks = Some(local),
                Err(error) => {
                    self.refused = Some(error);
                    return false;
                }
            }
        }
        masks.as_ref().is_some_and(|local| super::known_macro(v, bang, local))
    }

    fn macro_args(&mut self, v: &View<'u, '_>, bang: usize) using alloc: Alloc<'_> {
        let Some(close) = v.closing(bang + 1) else { return };
        let leaf = v.path_ident(bang - 1);
        if MacroSet::Tokens.bit(leaf) != 0 {
            if !self.known_macro(v, bang, MacroSet::Tokens) {
                return;
            }
            if let Some(name @ ("quote" | "quote_spanned")) = leaf {
                // Walk the span expression normally before entering quoted tokens.
                let start = if name == "quote_spanned" {
                    let Some(arrow) = super::string_dispatch::find_top_level_arrow(v, bang + 2, close) else { return };
                    arrow
                } else {
                    bang + 1
                };
                record_growth(&mut self.refused, self.controls.try_insert(start, Control::Quote { close }));
            } else {
                // Built-in token macros cannot read or overwrite a runtime binding.
                self.header_end = close + 1;
            }
            return;
        }
        if MacroSet::Formatting.bit(leaf) == 0 || !self.known_macro(v, bang, MacroSet::Formatting) {
            return;
        }
        let (preceding, conditional_message) = match leaf {
            Some("assert_eq" | "assert_ne") => (2, true),
            Some("assert") => (1, true),
            Some(name @ ("debug_assert" | "debug_assert_eq" | "debug_assert_ne")) => {
                // Disabled debug assertions skip even the operands, with or without a message.
                let branch = Control::Branch(close + 1, Arm::Conditional);
                record_growth(&mut self.refused, self.controls.try_insert(bang + 1, branch));
                (1 + usize::from(name != "debug_assert"), false)
            }
            Some("write" | "writeln") => (1, false),
            Some("format" | "format_args" | "print" | "println" | "eprint" | "eprintln"
                | "panic" | "unreachable" | "todo" | "unimplemented") => (0, false),
            Some(_) | None => return,
        };
        let mut fmt = bang + 2;
        for _ in 0..preceding {
            let Some(end) = argument_end(v, fmt, close) else { return };
            fmt = end + 1;
        }
        if fmt >= close {
            return;
        }
        // Assertion messages run only on failure. Activate the branch at
        // the separating comma so the condition and operands stay eager.
        // Keep assertion branches live through the capture read at close.
        if conditional_message {
            let branch = Control::Branch(close + 1, Arm::Conditional);
            record_growth(&mut self.refused, self.controls.try_insert(fmt - 1, branch));
        }
        let Some(fmt_end) = argument_end(v, fmt, close) else { return };
        // Register labels before the walk can mistake them for assignments.
        let mut at = fmt_end + 1;
        while at < close && self.refused.is_none() {
            let Some(end) = argument_end(v, at, close) else { break };
            if assigns(v, at + 1) {
                if let Some(name) = v.path_ident(at) {
                    record_growth(&mut self.refused, self.format_labels.try_insert((close, name)));
                    record_growth(&mut self.refused, self.skipped_names.try_insert(at));
                }
            }
            at = end + 1;
        }
        // Implicit captures read the binding after every explicit argument.
        if fmt_end == fmt + 1 && v.kind(fmt) == Some(K::Lit) {
            record_growth(&mut self.refused, self.controls.try_insert(close, Control::Format { fmt, close }));
        }
    }

    fn literal_captures(&mut self, literal: &str, i: usize) using alloc: Alloc<'_> {
        if self.refused.is_some() {
            return;
        }
        if let Some(raw) = literal.strip_prefix('r') {
            if let Some((hashes, tail)) = raw.split_once('"') {
                if let Some(body) = tail.strip_suffix(hashes).and_then(|s| s.strip_suffix('"')) {
                    self.captures(body, i);
                }
            }
            return;
        }
        let mut joined = blaze_own::cap::String::new();
        let parsed = match Self::fold_continuations(literal, &mut joined) {
            Ok(quoted) => blaze_text::parse_quoted(quoted),
            Err(failure) => Err(blaze_own::ParseIn::Refused(failure)),
        };
        match parsed {
            Ok((decoded, suffix)) => {
                if suffix.is_empty() {
                    self.captures(decoded.as_str(), i);
                }
                decoded.free();
            }
            Err(blaze_own::ParseIn::Invalid(_)) => {}
            Err(blaze_own::ParseIn::Refused(why)) => self.refused = Some(LintError::Refused(why)),
        }
        joined.free();
    }

    // Consume paired backslashes together so a literal backslash immediately
    // before a newline cannot start a continuation.
    fn fold_continuations<'a>(
        mut rest: &'a str, joined: &'a mut blaze_own::cap::String,
    ) -> Result<&'a str, blaze_own::AllocFailure> using alloc: Alloc<'_> {
        if !rest.contains("\\\n") && !rest.contains("\\\r\n") {
            return Ok(rest);
        }
        while let Some((prefix, tail)) = rest.split_once('\\') {
            joined.try_push_str(prefix)?;
            if let Some(after) = tail.strip_prefix('\n').or_else(|| tail.strip_prefix("\r\n")) {
                rest = after.trim_start_matches([' ', '\t', '\r', '\n']);
            } else if let Some(after) = tail.strip_prefix('\\') {
                joined.try_push_str("\\\\")?;
                rest = after;
            } else {
                joined.try_push('\\')?;
                rest = tail;
            }
        }
        joined.try_push_str(rest)?;
        Ok(joined.as_str())
    }

    fn captures(&mut self, mut rest: &str, i: usize) {
        while let Some((_, tail)) = rest.split_once('{') {
            if let Some(after) = tail.strip_prefix('{') {
                rest = after;
                continue;
            }
            let Some((field, after)) = tail.split_once('}') else { break };
            rest = after;
            let (argument, spec) = field.split_once(':').unwrap_or((field, ""));
            // Exact lookup against lexed binding names rejects indices, internal
            // whitespace and punctuation without duplicating identifier syntax.
            let mut capture = |candidate: &str| {
                let Some(index) = self.visible(candidate.trim(), i) else { return };
                let Some(binding) = self.stack.get(index) else { return };
                if !self.format_labels.contains(&(i, binding.name)) {
                    self.mark_used(binding.check);
                }
            };
            capture(argument);
            if !spec.contains('$') {
                continue;
            }
            // A fill character can itself be '.' or '$'. Remove fill and
            // alignment before separating the width from the precision.
            let mut chars = spec.chars();
            let counts = if matches!(chars.nth(1), Some('<' | '^' | '>')) {
                chars.as_str()
            } else {
                spec.strip_prefix(['<', '^', '>']).unwrap_or(spec)
            };
            let counts = counts.trim_start_matches(['+', '-', '#', '0']);
            let (width, precision) = counts.split_once('.').unwrap_or((counts, ""));
            for count in [width, precision] {
                if let Some((name, _)) = count.split_once('$') {
                    capture(name);
                }
            }
        }
    }

    pub(crate) fn finish(self, cands: &mut Vec<Cand>) -> Result<(), LintError> using alloc: Alloc<'_> {
        let mut refused = None;
        if self.refused.is_none() {
            for check in self.checks.iter() {
                if !check.used {
                    Sink { cands, template: check.template, alloc, refused: &mut refused }.report(check.span, check.kind);
                    if refused.is_some() {
                        break;
                    }
                }
            }
        }
        self.checks.free();
        self.pending.free();
        self.stack.free();
        self.names.free();
        self.locals.free();
        if let Some(shadows) = self.alloc_failure_shadows {
            shadows.free();
        }
        self.macro_shadows.free();
        self.macro_shadow_exits.free();
        self.skipped_names.free();
        self.format_labels.free();
        self.branches.free();
        self.writes.free();
        self.items.free();
        self.controls.free();
        if let Some(local) = self.token_macros {
            local.free();
        }
        if let Some(local) = self.format_macros {
            local.free();
        }
        self.closures.free();
        match self.refused.or_else(|| refused.map(LintError::Refused)) {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }
}

struct AllocFailureShadow<'u> {
    // None is the bare value namespace. Qualified paths are indexed separately.
    owner: Option<&'u str>,
    scope: core::ops::Range<usize>,
}

struct OwnerAlias<'u> {
    name: &'u str,
    target: &'u str,
    scope: core::ops::Range<usize>,
}

fn has_shadow(shadows: &[AllocFailureShadow<'_>], owner: Option<&str>, body: usize) -> bool {
    let at = shadows.partition_point(|s| s.owner < owner || (s.owner == owner && s.scope.end <= body));
    shadows.get(at).is_some_and(|s| s.owner == owner && s.scope.start <= body)
}

fn index_shadows(shadows: &mut [AllocFailureShadow<'_>]) {
    // Prefix maxima make both bounds monotone within each owner, including
    // nested pattern scopes that close before their parent.
    shadows.sort_unstable_by_key(|s| (s.owner, s.scope.start));
    let mut previous = None;
    let mut end = 0;
    for s in shadows.iter_mut() {
        if s.owner != previous {
            previous = s.owner;
            end = 0;
        }
        end = end.max(s.scope.end);
        s.scope.end = end;
    }
}

// Items can follow the handler. Parameters and lets can precede the first
// tracked cause, so collect their visibility ranges once alongside the items.
fn shadows_alloc_failure<'u>(
    v: &View<'u, '_>, refused: &mut Option<LintError>,
) -> Vec<AllocFailureShadow<'u>> using alloc: Alloc<'_> {
    let mut shadows = Vec::new();
    let mut owners: Vec<OwnerAlias<'u>> = Vec::new();
    let mut modules: Vec<(usize, usize)> = Vec::new();
    let mut module_constants = Set::new();
    let mut qualified = Vec::new();
    let mut blocks: Vec<(usize, usize, Option<&'u str>)> = Vec::new();
    let mut closures = ClosureBounds::new();
    let mut import_end = 0;
    for i in 0..v.len() {
        if refused.is_some() {
            break;
        }
        if i < import_end || v.tok(i).is_some_and(|t| t.in_attr()) {
            continue;
        }
        if v.is_ident(i, "use") && !v.punct(i + 1, b'<') {
            let mut renamed = false;
            import_end = super::each_import(v, i + 1, |path, binding| {
                renamed |= binding == Some("AllocFailure") && path.leaf != binding;
            });
            if renamed {
                let (start, end, _) = blocks.last().copied().unwrap_or((0, v.len(), None));
                record_growth(refused, shadows.try_push(AllocFailureShadow { owner: None, scope: start..end }));
            }
        } else if v.punct(i, b'}') {
            let _closed = blocks.pop();
            if modules.last().is_some_and(|&(_, end)| end == i) {
                let _closed_module = modules.pop();
            }
        } else if v.punct(i, b'{') {
            let end = v.closing(i).unwrap_or(v.len());
            if super::module_open(v, i) {
                record_growth(refused, modules.try_push((i + 1, end)));
            }
            let owner = owners.last().filter(|s| s.scope.start == i + 1).map(|s| s.target);
            record_growth(refused, blocks.try_push((i + 1, end, owner)));
        } else if matches!(v.ident(i), Some("impl" | "trait"))
            && (i == 0 || matches!(v.kind(i - 1), Some(K::P(b'{' | b'}' | b';' | b']' | b')') | K::Hole))
                || matches!(v.ident(i - 1), Some("pub" | "unsafe" | "default" | "auto")))
        {
            let header = if v.is_ident(i, "impl") {
                super::nested_linear_scan::impl_owner(v, i)
            } else {
                v.path_ident(i + 1).zip(super::nested_item_end(v, i))
            };
            if let Some((name, end)) = header {
                if let Some(open) = v.opening(end) {
                    record_growth(refused, owners.try_push(OwnerAlias {
                        name: "Self", target: name, scope: open + 1..end,
                    }));
                }
            }
        } else if v.is_ident(i, "type") && v.punct(i + 2, b'=') && v.punct(i + 4, b';') {
            let (start, end, owner) = blocks.last().copied().unwrap_or((0, v.len(), None));
            if let (None, Some(name), Some(target)) = (owner, v.path_ident(i + 1), v.path_ident(i + 3)) {
                record_growth(refused, owners.try_push(OwnerAlias { name, target, scope: start..end }));
            }
        }
        // Module paths bypass local values. Save the target module at the use
        // site and resolve after the walk, including constants declared later.
        if matches!(v.ident(i), Some("crate" | "self" | "super"))
            && v.colons(i + 1) && v.path_ident(i + 3) == Some("AllocFailure")
        {
            let target = if v.is_ident(i, "crate") {
                0
            } else if v.is_ident(i, "super") {
                modules.iter().rev().nth(1).map_or(0, |&(start, _)| start)
            } else {
                modules.last().map_or(0, |&(start, _)| start)
            };
            record_growth(refused, qualified.try_push((i, target)));
        }
        if matches!(v.ident(i), Some("static" | "const"))
            && v.path_ident(i + 1 + usize::from(v.is_ident(i + 1, "mut"))) == Some("AllocFailure")
        {
            let (start, end, owner) = blocks.last().copied().unwrap_or((0, v.len(), None));
            let parent = blocks.len().checked_sub(2).and_then(|at| blocks.get(at))
                .map_or(0..v.len(), |&(left, right, _)| left..right);
            if start == modules.last().map_or(0, |&(open, _)| open) {
                record_growth(refused, module_constants.try_insert(start));
                // A named module is visible in its enclosing block, including
                // before its declaration. Keep the bare value inside the module.
                if let Some(name) = start.checked_sub(2).and_then(|at| v.path_ident(at)) {
                    record_growth(refused, shadows.try_push(AllocFailureShadow {
                        owner: Some(name), scope: parent.clone(),
                    }));
                }
            }
            let scope = if owner.is_some() { parent } else { start..end };
            record_growth(refused, shadows.try_push(AllocFailureShadow { owner, scope }));
        }
        let mut pattern = |from, to, start, end: Option<usize>| {
            let mut binds = false;
            each_pattern_name(v, from, top_colon(v, from, to).unwrap_or(to), |at| {
                binds |= v.path_ident(at) == Some("AllocFailure");
            });
            if binds {
                let end = end.unwrap_or_else(|| blocks.last().map_or(v.len(), |&(_, close, _)| close));
                with alloc = alloc {
                    record_growth(refused, shadows.try_push(AllocFailureShadow { owner: None, scope: start..end }));
                }
            }
        };
        if v.is_ident(i, "fn") {
            if let Some((open, close, body, end)) = super::find_fn_parts(v, i) {
                each_part(v, open + 1, close, |from, to| pattern(from, to, body, Some(end)));
            }
        } else if v.punct(i, b'|') {
            match closures.at(v, i, v.len()) {
                Ok(Some((body, last))) => {
                    each_part(v, i + 1, body - 1, |from, to| pattern(from, to, body, Some(last + 1)));
                }
                Ok(None) => {}
                Err(error) => {
                    refused.get_or_insert(error);
                    break;
                }
            }
        } else if matches!(v.ident(i), Some("if" | "while" | "match" | "for")) {
            control_patterns(v, i, v.len(), |from, to, start, end| pattern(from, to, start, Some(end)));
        } else if v.is_ident(i, "let") && !conditional_let(v, i) {
            if let Some(semi) = func_scan::find_stmt_semi(v, i + 1, v.len()) {
                if let Some(eq) = field_separator(v, i + 1, semi, b'=') {
                    pattern(i + 1, eq, semi + 1, None);
                }
            }
        }
    }
    closures.free();
    blocks.free();
    modules.free();
    for &(at, target) in qualified.iter() {
        if module_constants.contains(&target) {
            record_growth(refused, shadows.try_push(AllocFailureShadow {
                owner: v.ident(at), scope: at..at + 1,
            }));
        }
    }
    qualified.free();
    module_constants.free();
    index_shadows(&mut shadows);
    // Resolve each hop where the alias was declared, independent of item order.
    // Bound cyclic or excessively deep chains in incomplete source.
    let indexed = shadows.len();
    owners.sort_unstable_by_key(|s| (s.name, s.scope.start));
    for owner in owners.iter() {
        let mut alias = owner;
        for _ in 0..owners.len().min(64) {
            let at = alias.scope.start;
            let target = alias.target;
            if shadows.get(..indexed).is_some_and(|items| has_shadow(items, Some(target), at)) {
                record_growth(refused, shadows.try_push(AllocFailureShadow {
                    owner: Some(owner.name), scope: owner.scope.clone(),
                }));
                break;
            }
            let end = owners.partition_point(|s| (s.name, s.scope.start) <= (target, at));
            let Some(next) = owners.get(..end).and_then(|items| items.iter().rev()
                .take_while(|s| s.name == target).find(|s| at < s.scope.end)) else { break };
            alias = next;
        }
    }
    owners.free();
    if shadows.len() != indexed {
        index_shadows(&mut shadows);
    }
    shadows
}

fn is_lazy_op(v: &View<'_, '_>, i: usize, type_end: usize) -> bool {
    if v.pair(i, b'|', b'|') {
        // Operand lookahead runs ahead of the closure scanner.
        return v.after_value(i, type_end) && !matches!(v.ident(i - 1),
            Some("move" | "async" | "static" | "const" | "return" | "break" | "yield" | "in"
                | "match" | "if" | "while" | "else"));
    }
    v.pair(i, b'&', b'&') && v.after_value(i, type_end)
}

/// Parentheses, tuples, arrays and constructor patterns. A bracket after
/// a path is an index expression, so its base and index remain reads.
fn assignee_group(v: &View<'_, '_>, mut at: usize) -> Option<(usize, usize)> {
    if !matches!(v.kind(at), Some(K::P(b'(' | b'['))) {
        at = super::path_end(v, at)?.1;
        if !matches!(v.kind(at), Some(K::P(b'(' | b'{'))) {
            return None;
        }
    }
    Some((at, v.closing(at)?))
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

pub(super) fn pipe_target(v: &View<'_, '_>, i: usize) -> Option<usize> {
    target_root(v, i).filter(|&root| v.after_pipe(root))
}

/// Recognize only bare pipe targets and the standard Result paths.
fn target_root(v: &View<'_, '_>, i: usize) -> Option<usize> {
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
    if result < 2 || !v.colons(result - 2) {
        return Some(result);
    }
    let root = result.checked_sub(6)?;
    if !matches!(v.ident(root), Some("core" | "std")) || !v.colons(root + 1)
        || !v.is_ident(root + 3, "result") || !v.colons(root + 4)
    {
        return None;
    }
    if v.has_path_prefix(root) {
        return None;
    }
    Some(if root >= 2 && v.colons(root - 2) { root - 2 } else { root })
}

fn body_start(v: &View<'_, '_>, at: usize, close: usize) -> Option<usize> {
    // An explicit return type requires a block. References in the type
    // are not reads of the error binding.
    if v.pair(at, b'-', b'>') {
        let block = v.opening(close - 1)?;
        return (block > at + 2 && v.punct(block, b'{')).then_some(block);
    }
    Some(at)
}

/// Refuse allocations during continuation folding and decoding, leaving reporting available.
#[cfg(test)]
pub(crate) fn captures_without_space(literal: &str) -> Result<bool, LintError> {
    let empty = blaze_own::Inline::<0>::new();
    let decoder = blaze_own::Erased::new(&empty);
    with alloc = blaze_own::testing::heap().alloc() {
        let mut bindings = Bindings::new();
        let check = Check { span: Span::new(0, 1), template: Template::LossyMapErr, kind: 0, used: false };
        record_growth(&mut bindings.refused, bindings.checks.try_push(check));
        bindings.bind("e", 0, End::Token(1), Some(0));
        with alloc = decoder.handle() { bindings.literal_captures(literal, 0); }
        let mut findings = Vec::new();
        let result = bindings.finish(&mut findings);
        let captured = findings.is_empty();
        findings.free();
        result.map(|()| captured)
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::{FILE, found, none};
    use crate::{Level, Rule, Step};

    #[test]
    fn wildcard_allocation_retag_requires_a_unit_path() {
        for rule in [Rule::LossyMapErr, Rule::SwallowedErrorCause] {
            none(rule, &[
                "fn f() { r.map_err(|_| VerifyError::AllocFailure) }",
                "fn f() { r.map_err(|_| AllocFailure) }",
                "fn f() { r.map_err(|_| crate::Error::AllocFailure) }",
                "fn f() { r.map_err(|_| Self::AllocFailure) }",
            ]);
        }
        let rule = Rule::LossyMapErr;
        assert_eq!(Step::Edition.levels().of(rule), Level::Error);
        for src in [
            "fn f() { r.map_err(|_| VerifyError::OtherUnit) }",
            "fn f() { r.map_err(|_| boom) }",
            r#"fn f() { r.map_err(|_| "boom") }"#,
            "fn f() { r.map_err(|_| VerifyError::AllocFailure(42)) }",
            "fn f() { r.map_err(|_| VerifyError::AllocFailure { bytes: 8 }) }",
            "fn f() { r.map_err(|_| other + VerifyError::AllocFailure) }",
        ] {
            assert_eq!(found(rule, src, FILE.in_blaze_edition()), [("map-err", "_")], "{src}");
        }
        let named = "fn f() { r.map_err(|cause| VerifyError::AllocFailure) }";
        assert_eq!(found(rule, named, FILE), [("map-err", "cause")]);
    }

    #[test]
    fn alloc_failure_bindings_and_associated_constants() {
        let rule = Rule::LossyMapErr;
        for src in [
            "use Error::Other as AllocFailure; fn f() { r.map_err(|_| AllocFailure) }",
            "use Error::{Other as AllocFailure}; fn f() { r.map_err(|_| AllocFailure) }",
            "const AllocFailure: Error = Error::Payload(42); fn f() { r.map_err(|_| AllocFailure) }",
            "mod m { fn f() { r.map_err(|_| crate::AllocFailure) } } const AllocFailure: Error = Error::Payload(42);",
            "mod m { const AllocFailure: Error = Error::Payload(42); fn f() { r.map_err(|_| self::AllocFailure) } }",
            "mod m { const AllocFailure: Error = Error::Payload(42); mod n { fn f() { r.map_err(|_| super::AllocFailure) } } }",
            "fn f() { r.map_err(|_| m::AllocFailure) } mod m { pub const AllocFailure: u32 = 42; }",
            "fn f() { r.map_err(|_| AllocFailure) } static AllocFailure: Error = Error::Payload(42);",
            "fn f() { let AllocFailure = Error::Payload(42); r.map_err(|_| AllocFailure) }",
            "fn f(AllocFailure: Error) { r.map_err(|_| AllocFailure) }",
            "fn f() { let _ = |AllocFailure: Error| r.map_err(|_| AllocFailure); }",
            "fn f() { let _ = |AllocFailure| r.map_err(|_| AllocFailure); }",
            "fn f() { let (AllocFailure, _) = pair; r.map_err(|_| AllocFailure) }",
            "fn f() { if let Some(AllocFailure) = err { r.map_err(|_| AllocFailure) } }",
            "fn f() { r.map_err(|_| Error::AllocFailure) } impl Error { const AllocFailure: Self = Self::Payload(42); }",
            "fn f() { type Alias = Error; r.map_err(|_| Alias::AllocFailure) } impl Error { const AllocFailure: Self = Self::Payload(42); }",
            "type B = A; type A = E; fn f() { r.map_err(|_| B::AllocFailure) } impl E { const AllocFailure: u32 = 42; }",
            "impl r#Error { const AllocFailure: Self = Self::Payload(42); } fn f() { r.map_err(|_| Error::AllocFailure) }",
            "impl Error { fn f() { r.map_err(|_| Self::AllocFailure) } } impl Error { const AllocFailure: Self = Self::Payload(42); }",
            "impl<T> Error<T> { const AllocFailure: Self = Self::Payload(42); } fn f() { r.map_err(|_| Error::<u8>::AllocFailure) }",
        ] {
            assert_eq!(found(rule, src, FILE.in_blaze_edition()), [("map-err", "_")], "{src}");
        }
        none(rule, &[
            "use Error::Other as AllocFailure; fn f() { r.map_err(|_| VerifyError::AllocFailure) }",
            "impl Other { const AllocFailure: Self = Self::Payload(42); } fn f() { r.map_err(|_| VerifyError::AllocFailure) }",
            "impl Other { const AllocFailure: Self = Self::Payload(42); } impl Error { fn f() { r.map_err(|_| Self::AllocFailure) } }",
            "fn g() { const AllocFailure: Error = Error::Payload(42); } fn f() { r.map_err(|_| AllocFailure) }",
            "const AllocFailure: Error = Error::Payload(42); fn f() { r.map_err(|_| crate::VerifyError::AllocFailure) }",
            "fn f() { const AllocFailure: Error = Error::Payload(42); r.map_err(|_| self::AllocFailure) }",
            "const AllocFailure: Error = Error::Payload(42); mod m { fn f() { r.map_err(|_| self::AllocFailure) } }",
            "mod m { const AllocFailure: Error = Error::Payload(42); fn f() { r.map_err(|_| crate::AllocFailure) } }",
            "mod m { pub const AllocFailure: u32 = 42; } fn f() { r.map_err(|_| other::AllocFailure) }",
            "type A = B; type B = A; fn f() { r.map_err(|_| B::AllocFailure) }",
            "impl Error { const AllocFailure: Self = Self::Payload(42); } fn g() { type Alias = Error; } fn f() { r.map_err(|_| Alias::AllocFailure) }",
            "fn f() { let AllocFailure = Error::Payload(42); r.map_err(|_| Self::AllocFailure) }",
            "use VerifyError::AllocFailure; fn f() { r.map_err(|_| AllocFailure) }",
            "fn g(AllocFailure: Error) {} fn f() { r.map_err(|_| AllocFailure) }",
            "fn f() { let _ = |AllocFailure: Error| AllocFailure; r.map_err(|_| AllocFailure) }",
        ]);
    }

    #[test]
    fn binding_growth_refusal_reaches_finish() {
        let empty = blaze_own::Inline::<0>::new();
        let storage = blaze_own::Erased::new(&empty);
        with alloc = storage.handle() {
            let mut bindings = super::Bindings::new();
            bindings.bind("e", 0, super::End::Token(1), None);
            let mut findings = blaze_own::cap::Vec::new();
            let result = bindings.finish(&mut findings);
            findings.free();
            assert!(matches!(result, Err(crate::LintError::Refused(blaze_own::AllocFailure::Refused { .. }))));
        }
    }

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
    fn discarded_patterns_and_shadowed_causes() {
        let rule = Rule::LossyMapErr;
        for (src, pattern) in [
            ("fn f() { r.map_err(|(_)| E::Bad) }", "(_)"),
            ("fn f() { r.map_err(|(_, _): (A, B)| E::Bad) }", "(_, _)"),
            ("fn f() { r.map_err(|(x, (_, y))| E::Bad) }", "(x, (_, y))"),
            ("fn f() { r.map_err(|Fault { code: _, .. }| E::Bad) }", "Fault { code: _, .. }"),
            ("fn f() { r.map_err(|[_, _]| E::Bad) }", "[_, _]"),
            ("fn f() { r.map_err(|_err| E::Bad) }", "_err"),
            ("fn f() { r\n.map_err(\n |e| {\n log(\"fail\"); E::Fail\n },\n) }", "e"),
            ("fn f() { r.map_err(|e| E { e: other.e }) }", "e"),
            ("fn f() { r.map_err(|e| other.e()) }", "e"),
            ("fn f() { r.map_err(|e| m::e()) }", "e"),
            ("fn f() { r.map_err(|e| { let e = other(); wrap(e) }) }", "e"),
            ("fn f() { r.map_err(|e| { let (e, _) = other(); wrap(e) }) }", "e"),
            ("fn f() { r.map_err(|e| xs.map(|(e, _)| wrap(e))) }", "e"),
            ("fn f() { r.map_err(|e| xs.fold(0, |acc, e| acc + e)) }", "e"),
            ("fn f() { r.map_err(|e| |e| wrap(e)) }", "e"),
            ("fn f() { r.map_err(|e| match x { Some(e) => wrap(e), None => Bad }) }", "e"),
            ("fn f() { r.map_err(|e| if let Some(e) = x { wrap(e) } else { Bad }) }", "e"),
            ("fn f() { r.map_err(|e| { for e in xs { log(e); } Bad }) }", "e"),
        ] {
            assert_eq!(found(rule, src, FILE), [("map-err", pattern)], "{src}");
        }
        let chain = "fn f() { foo().map_err(|_| E1).map_err(|_x| E2) }";
        assert_eq!(found(rule, chain, FILE), [("map-err", "_"), ("map-err", "_x")]);
        let nested = "fn f() { r.map_err(|e| s.map_err(|e| Bad)) }";
        assert_eq!(found(rule, nested, FILE), [("map-err", "e"), ("map-err", "e")]);
    }

    #[test]
    fn conversions_and_reads_of_the_original_binding() {
        none(Rule::LossyMapErr, &[
            "fn f() { r.map_err(MyErr::Wrap) }",
            "fn f() { r.map_err(Into::into) }",
            "fn f() { r.map_err(|e| MyErr::Wrap(e)) }",
            "fn f() { r.map_err(|e| { let msg = e.to_string(); MyErr::Other(msg) }) }",
            "fn f() { r.map_err(|e| E { e }) }",
            "fn f() { r.map_err(|_err| E::Wrap(_err)) }",
            "fn f() { r.map_err(|(_, cause)| wrap(cause)) }",
            "fn f() { r.map_err(|Fault { code: e, .. }| wrap(e)) }",
            "fn f() { r.map_err(|e| { let e = wrap(e); e }) }",
            "fn f() { r.map_err(|e| { { let e = other(); log(e); } wrap(e) }) }",
            "fn f() { r.map_err(|e| if let Some(e) = e { wrap(e) } else { Bad }) }",
            "fn f() { r.map_err(|e| match x { Some(e) => wrap(e), None => wrap(e) }) }",
            "fn f() { r.map_err(|e| pair(xs.map(|e| wrap(e)), e)) }",
            "fn f() { r.map_err(|e| other.map_err(|x| wrap(e, x))) }",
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
            assert_eq!(found(Rule::LossyMapErr, src, FILE), [("map-err", "cause")]);
        }
        none(deny, &[
            "fn f() { read().map_err(|cause: io::Error| E::Io(cause)) }",
            "fn f() { xs.binary_search(k).map_err(|pos: usize| E::Missing) }",
        ]);
    }
}
