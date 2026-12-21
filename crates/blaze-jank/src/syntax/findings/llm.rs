//! Declaration-aware source checks. Collect signatures before inspecting calls
//! so forward references and all-named callers suppress the header fallback.
#![blaze::sans_io]

use super::{
    FailureClass, Hit, Token, after_test_item, at, cast_start, close, detect, ident, keyword,
    macro_end, receiver, seek,
};
use crate::syntax::{Context, attrs, item_head, parts, test_attr};
use std::collections::{BTreeMap, BTreeSet};

fn hit(tokens: &[Token<'_>], first: usize, last: usize, class: FailureClass) -> Hit {
    Hit {
        first,
        end: tokens[last].end,
        class,
    }
}

// Split at top-level commas, compare the token sequences (not their source
// whitespace), and retain only the positions involved in a matching pair.
fn ambiguous(tokens: &[Token<'_>], params: usize) -> Vec<bool> {
    let mut result = Vec::new();
    let mut previous: Option<(usize, usize)> = None;
    parts(tokens, params, |start, param| {
        let colon = param
            .iter()
            .position(|t| t.text == ":")
            .unwrap_or(param.len());
        if param[..colon].iter().any(|t| t.text == "self") {
            return;
        }
        let end = start + param.len();
        let ty = (colon + 1 < param.len()).then_some((start + colon + 1, end));
        let same = previous.zip(ty).is_some_and(|((a, b), (c, d))| {
            tokens[a..b]
                .iter()
                .map(|t| t.text)
                .eq(tokens[c..d].iter().map(|t| t.text))
        });
        if same && let Some(last) = result.last_mut() {
            *last = true;
        }
        result.push(same);
        previous = ty;
    });
    result
}

struct Signature {
    header: Hit,
    positions: Vec<bool>,
    called: bool,
}

// An expression comparison never opens a type argument list.
fn positional(tokens: &[Token<'_>], open: usize, positions: &[bool]) -> Option<bool> {
    let end = tokens[open].mate;
    let mut index = 0;
    let mut found = false;
    let mut start = open + 1;
    let mut angle = 0usize;
    let mut i = start;
    while i <= end {
        let token = tokens[i];
        if i == end || (angle == 0 && token.text == ",") {
            if i > start {
                let named = ident(at(tokens, start)) && at(tokens, start + 1) == ":";
                found |= *positions.get(index)? && !named;
                index += 1;
            }
            start = i + 1;
        } else if token.text == "<" && (angle > 0 || at(tokens, i - 1) == "::") {
            angle += 1;
        } else {
            angle = angle.saturating_sub(crate::syntax::generic_closers(token.text));
        }
        i = token.mate.max(i) + 1;
    }
    (index == positions.len()).then_some(found)
}

fn effect_end(tokens: &[Token<'_>], last: usize) -> usize {
    let f = item_head(tokens, last + 1);
    if at(tokens, f) != "fn" {
        return last;
    }
    let end = seek(tokens, f + 1, tokens.len(), &["{", ";", "!"]);
    if matches!(at(tokens, end), "{" | ";") { end - 1 } else { last }
}

// Restrict the search to the first top-level group after a parameter list.
// A never type has '-> !', while a body macro is outside this range.
pub(super) fn effect_row(tokens: &[Token<'_>], params_end: usize, open: usize) -> bool {
    let Some(end) = close(tokens, open) else {
        return false;
    };
    if open <= params_end + 1
        || at(tokens, open) != "{"
        || at(tokens, open - 1) != "!"
        || at(tokens, open - 2) == "->"
        || !matches!(at(tokens, end + 1), "{" | "where" | ";")
        || (open > params_end + 2 && at(tokens, params_end + 1) != "->")
    {
        return false;
    }
    tokens[open + 1..end].iter().enumerate().all(|(n, token)| {
        if n % 2 == 0 {
            ident(token.text)
        } else {
            token.text == ","
        }
    })
}

fn glob_end(tokens: &[Token<'_>], i: usize) -> Option<usize> {
    let end = seek(tokens, i + 1, tokens.len(), &[";"]);
    if at(tokens, end) != ";" {
        return None;
    }
    // Track the inherited path in nested use trees such as
    // use std::{prelude::*, collections::{abc::*, def}};
    let mut path = Vec::new();
    let mut bases = Vec::new();
    for token in &tokens[i + 1..end] {
        match token.text {
            "{" => bases.push(path.len()),
            "}" => path.truncate(bases.pop()?),
            "," => path.truncate(bases.last().copied().unwrap_or_default()),
            "*" if !matches!(
                path.as_slice(),
                ["std" | "core" | "alloc" | "bstd" | "blaze", "prelude", ..]
            ) =>
            {
                return Some(end);
            }
            name if ident(name) => path.push(name),
            _punctuation => {}
        }
    }
    None
}

mod math;

// Scan raw tokens, including macro arguments. A write anywhere invalidates
// the entry bound even at earlier uses reachable via a loop backedge.
fn written_names<'a>(tokens: &[Token<'a>], start: usize, end: usize) -> BTreeSet<&'a str> {
    let mut written = BTreeSet::new();
    for i in start..end {
        if matches!(at(tokens, i), "&" | "&&") && at(tokens, i + 1) == "mut" {
            let mut name = i + 2;
            while at(tokens, name) == "(" {
                name += 1;
            }
            written.insert(at(tokens, name));
        } else if matches!(
            at(tokens, i),
            "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
        ) {
            // Cross paired patterns, including the braces in `S { x } = ...`.
            // An initializer introduces bindings instead of writing to them.
            let mut first = i;
            while first > start {
                let prev = tokens[first - 1];
                if matches!(prev.text, ";" | "{" | "(" | "[" | "=" | "=>")
                    || (prev.text == "}" && first != i)
                {
                    break;
                }
                if matches!(prev.text, "let" | "const" | "static") {
                    first = i;
                    break;
                }
                first = prev.mate.min(first - 1);
            }
            for token in &tokens[first..i] {
                if ident(token.text) {
                    written.insert(token.text);
                }
            }
        }
    }
    written
}

// Only a plain immutable parameter can carry an entry bound. Keep just the
// index across visitor calls so the returned type borrows from the source.
fn parameter_type<'a>(tokens: &[Token<'a>], open: usize, name: &str) -> Option<&'a str> {
    let mut index = None;
    parts(tokens, open, |pos, param| {
        if let [binding, colon, _ty] = param
            && binding.text == name && colon.text == ":"
        {
            index = Some(pos + 2);
        }
    });
    Some(at(tokens, index?))
}

fn body_after_operand(tokens: &[Token<'_>], start: usize) -> Option<(usize, usize)> {
    let after = math::operand(tokens, start).map_or(start, |last| last + 1);
    let open = math::branch(tokens, after)?;
    Some((open, close(tokens, open)?))
}

fn opaque_macro_end(tokens: &[Token<'_>], i: usize) -> Option<usize> {
    macro_end(tokens, i).filter(|_end| !matches!(
        at(tokens, i), "assert" | "assert_eq" | "assert_ne" | "debug_assert" | "debug_assert_eq" | "debug_assert_ne"
    ))
}

#[derive(Default)]
struct Snapshot<'a> {
    enums: BTreeSet<&'a str>,
    functions: BTreeMap<(usize, &'a str), Vec<Signature>>,
    module: Vec<usize>,
    children: BTreeMap<(usize, &'a str), usize>,
    interval: Vec<usize>,
    scopes: Vec<Vec<usize>>,
    bounds: Vec<math::Interval<'a>>,
    hits: Vec<Hit>,
    test: Vec<bool>,
    body: Vec<bool>,
}

impl<'a> Snapshot<'a> {
    fn function(&mut self, tokens: &[Token<'a>], i: usize, attrs: &[usize]) {
        let open = seek(tokens, i + 2, tokens.len(), &["(", ";", "{"]);
        if at(tokens, open) != "(" {
            return;
        }
        let Some(end) = close(tokens, open) else {
            return;
        };
        let positions = ambiguous(tokens, open);
        if positions.contains(&true) && !self.test[i] {
            self.functions
                .entry((self.module[i], at(tokens, i + 1)))
                .or_default()
                .push(Signature {
                    header: hit(tokens, i, end, FailureClass::AmbiguousPositionalArgs),
                    positions,
                    called: false,
                });
        }
        let mut body = seek(tokens, end + 1, tokens.len(), &["{", ";"]);
        if effect_row(tokens, end, body) {
            let last = tokens[body].mate;
            if !self.test[i] {
                self.hits
                    .push(hit(tokens, body - 1, last, FailureClass::LegacyEffectAttr));
            }
            body = seek(tokens, last + 1, tokens.len(), &["{", ";"]);
        }
        // Nested function signatures aren't expressions in the outer body.
        self.body[i..body].fill(false);
        if at(tokens, body) == "{"
            && let Some(last) = close(tokens, body)
        {
            self.body[body + 1..last].fill(true);
            let written = if attrs.is_empty() {
                BTreeSet::new()
            } else {
                written_names(tokens, body + 1, last)
            };
            let mut active = Vec::new();
            for &attr in attrs {
                parts(tokens, attr, |start, arg| {
                    let end = if start == attr + 1 && arg.len() == 1 {
                        tokens[attr].mate
                    } else {
                        start + arg.len()
                    };
                    let name = at(arg, 0);
                    if !written.contains(name)
                        && let Some(ty) = parameter_type(tokens, open, name)
                        && let Some(bound) = math::interval(&tokens[start..end], ty)
                    {
                        active.push(self.bounds.len());
                        self.bounds.push(bound);
                    }
                });
            }
            let scope = if active.is_empty() {
                0
            } else {
                self.scopes.push(active);
                self.scopes.len() - 1
            };
            self.interval[body + 1..last].fill(scope);
        }
    }

    fn shadow(&mut self, tokens: &[Token<'a>], i: usize) {
        let active = self.interval[i];
        if active == 0 || self.scopes[active].is_empty() {
            return;
        }
        let arm = at(tokens, i) == "=>";
        let closure = at(tokens, i) == "|";
        let for_loop = at(tokens, i) == "for";
        let (first, end) = if closure || for_loop {
            let delimiter = if closure { "|" } else { "in" };
            let end = seek(tokens, i + 1, tokens.len(), &[delimiter, ";", "}"]);
            if at(tokens, end) != delimiter {
                return;
            }
            (i + 1, end)
        } else if arm {
            let mut first = i;
            while first > 0 && !matches!(at(tokens, first - 1), "{" | ",") {
                if at(tokens, first - 1) == "}" && at(tokens, tokens[first - 1].mate.saturating_sub(1)) == "=>" {
                    break;
                }
                first = tokens[first - 1].mate.min(first - 1);
            }
            (first, seek(tokens, first, i, &["if"]))
        } else {
            let end = seek(tokens, i + 1, tokens.len(), &["=", ":", ";", "}"]);
            // The '=' in a binding is not a write to the parameter.
            self.interval[i + 1..end].fill(0);
            (i + 1, end)
        };
        let pattern = &tokens[first..end];
        let mut remaining = self.scopes[active].clone();
        remaining.retain(|&id| !pattern.iter().any(|t| t.text == self.bounds[id].name));
        if remaining.len() == self.scopes[active].len() {
            return;
        }
        let scope = self.scopes.len();
        self.scopes.push(remaining);
        if for_loop {
            if let Some((open, last)) = body_after_operand(tokens, end + 1) {
                self.interval[open + 1..last].fill(scope);
            }
            return;
        }
        if arm || closure {
            let mut stop = if closure { end + 1 } else { i + 1 };
            if at(tokens, stop) == "{" {
                stop = tokens[stop].mate + 1;
            } else {
                while let Some(t) = tokens.get(stop) {
                    if t.mate < stop || matches!(t.text, "," | ";") {
                        break;
                    }
                    stop = t.mate + 1;
                }
            }
            self.interval[end..stop].fill(scope);
            return;
        }
        if i > 0 && matches!(at(tokens, i - 1), "if" | "while" | "&&") {
            if at(tokens, end) == "="
                && let Some((open, last)) = body_after_operand(tokens, end + 1)
            {
                // Later conditions in a let chain already see this binding.
                let mut start = end;
                while start < open && at(tokens, start) != "&&" {
                    start = tokens[start].mate + 1;
                }
                self.interval[start + 1..last].fill(scope);
            }
            return;
        }
        let mut cursor = end;
        // The initializer still sees the parameter. Skip nested groups so
        // their delimiters cannot end this statement or scope.
        let mut start = None;
        while let Some(token) = tokens.get(cursor) {
            if token.mate < cursor {
                break;
            }
            if token.text == ";" && start.is_none() {
                start = Some(cursor + 1);
            }
            cursor = token.mate + 1;
        }
        if let Some(start) = start {
            self.interval[start..cursor].fill(scope);
        }
    }

    fn call_module(&self, tokens: &[Token<'a>], i: usize) -> Option<usize> {
        let mut first = i;
        while first >= 2 && at(tokens, first - 1) == "::" {
            first -= 2;
        }
        let mut owner = self.module[i];
        for segment in (first..i).step_by(2) {
            owner = match at(tokens, segment) {
                "crate" => 0,
                "self" => owner,
                "super" if owner != 0 => self.module[owner],
                name => *self.children.get(&(owner, name))?,
            };
        }
        Some(owner)
    }

    fn declarations(tokens: &[Token<'a>]) -> Self {
        let mut index = Self {
            module: vec![0; tokens.len()],
            interval: vec![0; tokens.len()],
            scopes: vec![Vec::new()],
            test: vec![false; tokens.len()],
            body: vec![false; tokens.len()],
            ..Self::default()
        };
        let mut pending_bounds = Vec::new();
        let mut i = 0;
        while let Some(t) = tokens.get(i) {
            if t.text == "#" {
                let mut attr_end = i;
                let mut context = Context::default();
                attrs(tokens, &mut attr_end, &mut context);
                let inner = at(tokens, i + 1) == "!" && at(tokens, i + 2) == "[";
                if inner && let Some(end) = close(tokens, i + 2) {
                    attr_end = end + 1;
                    context.test = test_attr(tokens, i + 3, end);
                }
                if attr_end > i {
                    let mut stop = attr_end;
                    if inner {
                        while let Some(item) = tokens.get(stop) {
                            if item.mate < stop {
                                break;
                            }
                            stop = item.mate + 1;
                        }
                    } else {
                        stop = after_test_item(tokens, attr_end);
                    }
                    if context.test {
                        index.test[i..stop].fill(true);
                    }
                    while i < attr_end {
                        let open = i + 1 + usize::from(inner);
                        let last = tokens[open].mate;
                        if at(tokens, open + 1) == "blaze" && at(tokens, open + 2) == "::" {
                            let name = at(tokens, open + 3);
                            if !index.test[i]
                                && matches!(
                                    name,
                                    "pure" | "noalloc" | "nopanic" | "nonblocking" | "expect"
                                )
                            {
                                index.hits.push(hit(
                                    tokens,
                                    i,
                                    if name == "pure" || inner { last } else { effect_end(tokens, last) },
                                    FailureClass::LegacyEffectAttr,
                                ));
                            }
                            if name == "interval" && !inner && at(tokens, open + 4) == "(" {
                                let f = item_head(tokens, attr_end);
                                if at(tokens, f) == "fn" {
                                    pending_bounds.push(open + 4);
                                }
                            }
                        }
                        i = last + 1;
                    }
                    continue;
                }
            }
            if t.text == "fn" && ident(at(tokens, i + 1)) {
                index.function(tokens, i, &pending_bounds);
                pending_bounds.clear();
            } else if matches!(t.text, "let" | "=>" | "for")
                || (t.text == "|" && i > 0 && matches!(at(tokens, i - 1),
                    "=" | "(" | "[" | "{" | "," | ";" | "=>" | "move" | "return" | "async" | "|"))
            {
                index.shadow(tokens, i);
            } else if t.text == "mod" && at(tokens, i + 2) == "{"
                && let Some(end) = close(tokens, i + 2)
            {
                index.children.insert((index.module[i], at(tokens, i + 1)), i + 2);
                index.module[i + 3..end].fill(i + 2);
            } else if t.text == "enum" {
                index.enums.insert(at(tokens, i + 1));
            }
            i = opaque_macro_end(tokens, i).unwrap_or(i) + 1;
        }
        index
    }
}

pub(super) fn collect(tokens: &[Token<'_>]) -> Vec<Hit> {
    let mut snapshot = Snapshot::declarations(tokens);
    let mut i = 0;
    while let Some(t) = tokens.get(i) {
        if t.text == "#" {
            let open = i + 1 + usize::from(at(tokens, i + 1) == "!");
            if at(tokens, open) == "["
                && let Some(end) = close(tokens, open)
            {
                i = end + 1;
                continue;
            }
        }
        let invocation = opaque_macro_end(tokens, i);
        if let Some(end) = invocation
            && !matches!(
                t.text,
                "macro_rules"
                    | "panic"
                    | "todo"
                    | "unimplemented"
                    | "unreachable"
                    | "format_in"
                    | "format_into"
            )
        {
            i = end + 1;
            continue;
        }
        let test = snapshot.test[i];
        if at(tokens, i + 1) == "("
            && (i == 0 || !matches!(at(tokens, i - 1), "fn" | "."))
            && let Some(end) = close(tokens, i + 1)
            && let Some(owner) = snapshot.call_module(tokens, i)
            && let Some(signatures) = snapshot.functions.get_mut(&(owner, t.text))
        {
            let mut flag = false;
            for signature in signatures {
                if let Some(ambiguous) = positional(tokens, i + 1, &signature.positions) {
                    signature.called = true;
                    flag |= ambiguous;
                }
            }
            if flag && !test {
                snapshot
                    .hits
                    .push(hit(tokens, i, end, FailureClass::AmbiguousPositionalArgs));
            }
        }
        if (!test || matches!(t.text, "." | "Option" | "Result" | "use"))
            && let Some(result) = detect(tokens, i, &snapshot.enums)
                .or_else(|| math::expression(
                    tokens, i, snapshot.body[i], &snapshot.scopes[snapshot.interval[i]], &snapshot.bounds,
                ))
            && (!test
                || matches!(
                    result.class,
                    FailureClass::GlobImport | FailureClass::ProductionPanic
                ))
        {
            snapshot.hits.push(result);
        }
        i = invocation.unwrap_or(i) + 1;
    }
    for signature in snapshot.functions.into_values().flatten() {
        if !signature.called {
            snapshot.hits.push(signature.header);
        }
    }
    snapshot.hits.sort_by_key(|item| (item.first, item.end));
    snapshot.hits
}

#[cfg(test)]
mod tests {
    use super::FailureClass;
    use crate::scan_source;

    pub(super) fn check(source: &str, expected: &[(FailureClass, &str)]) {
        let result = scan_source("src/sample.rs", source);
        assert!(result.is_ok());
        if let Ok(rows) = result {
            let actual: Vec<_> = rows
                .iter()
                .map(|row| (row.rule.as_str(), row.item_target.as_str()))
                .collect();
            let expected: Vec<_> = expected
                .iter()
                .map(|(class, target)| (class.rule(), *target))
                .collect();
            assert_eq!(actual, expected);
        }
    }

    #[test]
    fn grouped_globs_and_test_scope_boundaries() {
        use super::FailureClass::{GlobImport, ProductionPanic};
        check(
            r#"
            use std::prelude::rust_2024::*;
            use ::alloc::prelude::*;
            use core::prelude::v1::*;
            use bstd::prelude::*;
            use blaze::prelude::*;
            pub use crate::foo::{bar::*, baz};
            #[cfg(test)] mod tests {
                use super::*;
                fn f() { panic!(); x.unwrap(); 3 + 4; }
            }
            mod nested { #![cfg(test)] fn f() { Result::unwrap(x); todo!() } }
            #[test] fn unit() { Result::expect(x, "msg"); unreachable!() }
            fn live() { panic!() }
        "#,
            &[
                (GlobImport, "use crate::foo::{bar::*, baz};"),
                (GlobImport, "use super::*;"),
                (ProductionPanic, "x.unwrap()"),
                (ProductionPanic, "Result::unwrap(x)"),
                (ProductionPanic, r#"Result::expect(x, "msg")"#),
                (ProductionPanic, "panic!()"),
            ],
        );
    }

    #[test]
    fn effect_rows_are_signature_only() {
        use super::FailureClass::LegacyEffectAttr;
        check(
            "#![blaze::pure] #[blaze::noalloc] #[blaze::nonblocking] fn f() ! {io} {}
               #[blaze::nopanic] #[blaze::expect(io, alloc)] fn g() -> u32 ! {io, alloc};
               fn h() -> ! { loop {} }
               fn j() { foo! { io }; }",
            &[
                (LegacyEffectAttr, "#![blaze::pure]"),
                (LegacyEffectAttr, "#[blaze::noalloc]"),
                (LegacyEffectAttr, "#[blaze::nonblocking]"),
                (LegacyEffectAttr, "! {io}"),
                (LegacyEffectAttr, "#[blaze::nopanic]"),
                (LegacyEffectAttr, "#[blaze::expect(io, alloc)]"),
                (LegacyEffectAttr, "! {io, alloc}"),
            ],
        );
    }

    #[test]
    fn effect_attributes_include_the_signature() {
        use super::FailureClass::LegacyEffectAttr;
        for header in [
            "#[blaze::noalloc] fn f()",
            "#[blaze::nonblocking] pub fn f(x: u8)",
            "#[blaze::nopanic] fn f()",
            "#[blaze::expect(diverge)] fn f() -> u32",
        ] {
            check(&format!("{header} {{}}"), &[(LegacyEffectAttr, header)]);
        }
    }

    #[test]
    fn conditional_bindings_shadow_the_interval_in_their_branch() {
        use super::FailureClass::UncheckedIntArith;
        for body in [
            "if let Some(x) = arg { x + 1 } else { 0 }",
            "while let Some(x) = arg { return x + 1; } x + 2",
            "match arg { Some(x) => x + 1, None => x + 2 }",
        ] {
            check(
                &format!("#[blaze::interval(x: 0..=1)] fn f(x: u8, arg: Option<u8>) -> u8 {{ {body} }}"),
                &[(UncheckedIntArith, "x + 1")],
            );
        }
    }

    #[test]
    fn conditional_bindings_shadow_after_a_block_scrutinee() {
        use super::FailureClass::UncheckedIntArith;
        for body in [
            "if let Some(x) = match b { true => Some(255u8), false => None } { x + 1 } else { x + 2 }",
            "if let Some(x) = match { b } { true => Some(255u8), false => None } { x + 1 } else { 0 }",
            "while let Some(x) = { Some(x + 2) } { return x + 1; } x + 3",
        ] {
            check(
                &format!("#[blaze::interval(x: 0..=1)] fn f(x: u8, b: bool) -> u8 {{ {body} }}"),
                &[(UncheckedIntArith, "x + 1")],
            );
        }
    }

    #[test]
    fn closure_and_loop_bindings_shadow_only_in_the_body() {
        use super::FailureClass::UncheckedIntArith;
        check(
            "#[blaze::interval(x: 0..=1)] fn f(x: u8) -> u8 { let add = |x: u8| x + 1; add(255) }",
            &[(UncheckedIntArith, "x + 1")],
        );
        check(
            "#[blaze::interval(x: 0..=1)] fn g(x: u8) { for x in [255u8] { x + 1; } x + 2; }",
            &[(UncheckedIntArith, "x + 1")],
        );
        check(
            "#[blaze::interval(x: 0..=1)] fn h(x: u8) { let add = |(x,)| { x + 1 }; x + 2; }",
            &[(UncheckedIntArith, "x + 1")],
        );
    }

    #[test]
    fn loop_pattern_shadows_the_parameter_after_a_block_iterator() {
        use super::FailureClass::UncheckedIntArith;
        check(
            "#[blaze::interval(x: 0..=1)] fn f(x: u8, b: bool) {
                for x in match b { true => [255u8], false => [254u8] } { x + 1; } x + 2;
            }",
            &[(UncheckedIntArith, "x + 1")],
        );
        check(
            "#[blaze::interval(x: 0..=1)] fn f(x: u8) { for x in { [255u8] } { x + 1; } {} }",
            &[(UncheckedIntArith, "x + 1")],
        );
        check(
            "#[blaze::interval(x: 0..=1)] fn f(x: u8) { for x in { [255u8] } { x + 1; } }",
            &[(UncheckedIntArith, "x + 1")],
        );
        check(
            "#[blaze::interval(x: 0..=1)] fn f(x: u8) {
                for x in { [x + 2] }.into_iter() { x + 1; } x + 3;
            }",
            &[(UncheckedIntArith, "x + 1")],
        );
    }

    #[test]
    fn assertion_blocks_shadow_parameters() {
        check(
            "#[blaze::interval(x: 0..=1)] fn f(x: u8) { assert!({ let x = 255u8; x + 1 == 0 }); }",
            &[(FailureClass::UncheckedIntArith, "x + 1")],
        );
    }

    #[test]
    fn mutable_parameters_never_carry_entry_bounds() {
        use super::FailureClass::UncheckedIntArith;
        for function in [
            "fn f(mut x: u8) -> u8 { x + 1 }",
            "fn f(mut x: u8) -> u8 { assert!({ (x,) = (255u8,); true }); x + 1 }",
            "fn f(mut x: u8) { for _ in 0..2 { x + 1; x = 255; } }",
            "fn f(mut x: u8) -> u8 { (x) |= 255; x + 1 }",
        ] {
            check(
                &format!("#[blaze::interval(x: 0..=1)] {function}"),
                &[(UncheckedIntArith, "x + 1")],
            );
        }
    }

    #[test]
    fn writes_and_mutable_borrows_expire_the_parameter_bound() {
        use super::FailureClass::UncheckedIntArith;
        for write in [
            "x = 255u8", "(x,) = (255u8,)", "S { x } = make()", "x += 1", "x -= 1",
            "x *= 2", "x /= 2", "x %= 2", "x &= 1", "(x) |= 255", "x ^= 1",
            "x <<= 1", "x >>= 1", "change(&mut x)", "if x == 0 { x = 255 }",
            "assert!({ (x,) = (255u8,); true })", "change!(&mut (x))", "change!(&&mut x)",
        ] {
            check(
                &format!("#[blaze::interval(x: 0..=1)] fn f(x: u8) {{ x + 1; {write}; x + 2; }}"),
                &[(UncheckedIntArith, "x + 1"), (UncheckedIntArith, "x + 2")],
            );
        }
        check(
            "#[blaze::interval(x: 0..=1, y: 0..=5)] fn f(mut x: u8, y: u16) {
                x + 1; { x = 255; } y + 1; x + 2;
            }",
            &[(UncheckedIntArith, "x + 1"), (UncheckedIntArith, "x + 2")],
        );
    }

    #[test]
    fn interval_expires_after_a_local_binding_in_its_scope() {
        use super::FailureClass::UncheckedIntArith;
        check(
            "#[blaze::interval(x: 0..=1)] fn f(x: u8) -> u8 { let x = 255u8; x + 1 }",
            &[(UncheckedIntArith, "x + 1")],
        );
        for binding in ["mut x", "ref x", "ref mut x"] {
            check(
                &format!("#[blaze::interval(x: 0..=1, y: 0..=2)] fn f(x: u8, y: u16) {{
                    {{ let {binding} = {{ x + 1 }}; x + 2; y + 1; }} x + 3;
                }}"),
                &[(UncheckedIntArith, "x + 2")],
            );
        }
    }

    #[test]
    fn destructuring_expires_each_shadowed_interval() {
        use super::FailureClass::UncheckedIntArith;
        check(
            "#[blaze::interval(x: 0..=1)] fn f(x: u8) -> u8 { let (x,) = (255u8,); x + 1 }",
            &[(UncheckedIntArith, "x + 1")],
        );
        check(
            "#[blaze::interval(x: 0..=1, y: 0..=2)] fn f(x: u8, y: u16) {
                let (Point { x, .. }, y) = make(x + 1, y + 1); x + 2; y + 3;
            }",
            &[(UncheckedIntArith, "x + 2"), (UncheckedIntArith, "y + 3")],
        );
    }

    #[test]
    fn attributes_cover_restricted_visibility_and_qualifiers() {
        use super::FailureClass::LegacyEffectAttr;
        check(
            "#[blaze::noalloc] pub(crate) fn f() {}
             #[blaze::interval(x: 0..=1)] pub(crate) fn g(x: u8) -> u8 { x + 1 }
             #[blaze::interval(x: 0..=1)] pub(super) const fn h(x: u8) -> u8 { x + 1 }
             #[blaze::nopanic] pub(in crate::m) async fn j() {}",
            &[
                (LegacyEffectAttr, "#[blaze::noalloc] pub(crate) fn f()"),
                (LegacyEffectAttr, "#[blaze::nopanic] pub(in crate::m) async fn j()"),
            ],
        );
    }

    #[test]
    fn method_call_leaves_the_free_function_uncalled() {
        check(
            "fn f(x: u8, y: u8) {} fn g(s: S) { s.f(1, 2); }",
            &[(FailureClass::AmbiguousPositionalArgs, "fn f(x: u8, y: u8)")],
        );
    }

    #[test]
    fn calls_match_the_declaration_module_and_arity() {
        use super::FailureClass::AmbiguousPositionalArgs;
        check(
            "mod a { pub fn f(x: u8, y: u8) {} } fn g() { a::f(1, 2); }",
            &[(AmbiguousPositionalArgs, "f(1, 2)")],
        );
        for source in [
            "mod a { fn f(x: u8, y: u8) {} } mod b { fn f(x: u8) {} fn g() { f(1) } }",
            "mod a { fn f(x: u8, y: u8) {} } mod b { fn g() { f(1, 2) } }",
            "fn f(x: u8, y: u8) {} fn g() { f(1) }",
        ] {
            check(source, &[(AmbiguousPositionalArgs, "fn f(x: u8, y: u8)")]);
        }
    }

    #[test]
    fn call_arguments_distinguish_comparisons_from_turbofish() {
        use super::FailureClass::AmbiguousPositionalArgs;
        check(
            "fn f(a: bool, b: bool, c: bool) {} fn g() {
                f(a: x < y, true, false); f(a: g::<X, Y>(), true, false);
            }",
            &[(AmbiguousPositionalArgs, "f(a: x < y, true, false)"),
              (AmbiguousPositionalArgs, "f(a: g::<X, Y>(), true, false)")],
        );
    }

    #[test]
    fn positional_fallback_and_named_calls() {
        use super::FailureClass::AmbiguousPositionalArgs;
        check(
            "fn foo(x: u32, y: u32) {} fn use_it() { foo(x: 1, y: 2); }",
            &[],
        );
        check(
            "fn before() { foo(1, 2); foo(x: 1, 2); }
               fn foo(x: u32, y: u32) {}
               fn alone(&self, a: Vec <u8>, b: Vec<u8>) {}",
            &[
                (AmbiguousPositionalArgs, "foo(1, 2)"),
                (AmbiguousPositionalArgs, "foo(x: 1, 2)"),
                (
                    AmbiguousPositionalArgs,
                    "fn alone(&self, a: Vec <u8>, b: Vec<u8>)",
                ),
            ],
        );
    }

    #[test]
    fn permitted_syntax_and_non_arithmetic_operators() {
        check(
            r#"
            fn f<T: A + B>(p: *const T, q: *mut T) -> impl A + B where T: C + D {
                let p: *const T = p;
                let q: &dyn C + D = &*q;
                let a = -7;
                let b = *p;
                x |> f;
                x.match { A => 1, B => 2 };
                x.match { E::A => 1, _ => 2 };
                quote! { x * y };
                x.y().Variant;
                self.Item;
                (x).Foo;
                y.checked_add(3);
                z.saturating_sub(2);
                k.wrapping_mul(4);
            }
            #[blaze::interval(a, 0, 1)] fn g(a: u32) { a + 1 }
        "#,
            &[],
        );
    }

    #[test]
    fn expression_and_type_spans() {
        use super::FailureClass::{
            LegacyFormattingOrGuard, ReversedSyntaxSugar, UncheckedIntArith,
        };
        check(
            r#"
            fn f() {
                let a = .Variant;
                let b = Some(7) ?: foo(1).default();
                let c = f"hello {x}";
                let n = 3u8 + 4u8;
                let m = x - y;
                let p = lhs.val() * rhs;
                format_in!(buf, "{}", x);
                format_into!(buf, "ok");
                let a: ABox<u8> = create();
                let b: CapVec<u32> = create();
                let c: LinearGuard = create();
                let d: GuardedVec<Thing<u8>> = create();
            }
        "#,
            &[
                (ReversedSyntaxSugar, ".Variant"),
                (ReversedSyntaxSugar, "Some(7) ?: foo(1).default()"),
                (ReversedSyntaxSugar, r#"f"hello {x}""#),
                (UncheckedIntArith, "3u8 + 4u8"),
                (UncheckedIntArith, "x - y"),
                (UncheckedIntArith, "lhs.val() * rhs"),
                (LegacyFormattingOrGuard, r#"format_in!(buf, "{}", x)"#),
                (LegacyFormattingOrGuard, r#"format_into!(buf, "ok")"#),
                (LegacyFormattingOrGuard, "ABox<u8>"),
                (LegacyFormattingOrGuard, "CapVec<u32>"),
                (LegacyFormattingOrGuard, "LinearGuard"),
                (LegacyFormattingOrGuard, "GuardedVec<Thing<u8>>"),
            ],
        );
    }
}
