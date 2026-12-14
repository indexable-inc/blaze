//! Matches on compiler IR must name the variants so a new variant requires an explicit decision.
//! Variant paths in top-level arm patterns identify the enum syntactically. Custom enum
//! declarations participate when their marker is visible among the current unit's tokens.

use super::{Kind, Module, Sink, View, scope_track::matching_angle_close};
use crate::engine::K;
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::WildcardInIrMatch,
    template: Template::WildcardInIrMatch,
    name: "wildcard-in-ir-match",
    lint: "wildcard_in_ir_match",
    version: 2,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "wildcard",
        message: "matches every remaining IR variant: name the variants explicitly so new variants require a decision",
    }],
};

const CORE_IR: [&str; 8] = ["Expr", "Pat", "Def", "Op", "PNode", "StmtKind", "AirOp", "ZirTag"];

pub(crate) fn check_match(v: &View<'_, '_>, i: usize, saw_marker: bool, sink: &mut Sink<'_, '_>) {
    let Some(open) = match_body(v, i + 1) else { return };
    let Some(close) = v.closing(open) else { return };
    // Resolve the enum before reporting, since the wildcard can precede the variant path.
    let Some((core_ir, Some(wildcard))) = scan(v, open + 1, close, false) else { return };
    if core_ir
        || (saw_marker
            && scan(v, open + 1, close, true).is_some_and(|(marked_ir, _)| marked_ir))
    {
        sink.report(v.span(wildcard, wildcard), 0);
    }
}

fn match_body(v: &View<'_, '_>, mut at: usize) -> Option<usize> {
    let directly_nested = at >= 2 && v.is_ident(at - 2, "match");
    let mut nested = 0usize;
    at = after_closure_params(v, at, v.len())?;
    while at < v.len() {
        match v.kind(at)? {
            K::Ident if v.is_ident(at, "match") => {
                nested += 1;
                at = after_closure_params(v, at + 1, v.len())?;
                continue;
            }
            K::P(b'{') => {
                let close = v.closing(at)?;
                let prev = at.checked_sub(1)?;
                // A branch, record or block expression can be followed by any
                // operator. Only an arm list has a top-level => outside a macro.
                // An empty match on an uninhabited type has no arrow.
                let empty_match = close == at + 1
                    && (nested > 0 || directly_nested || !v.punct(close + 1, b'{'))
                    && !v.is_ident(close + 1, "else")
                    && !matches!(v.ident(prev), Some("match" | "else" | "unsafe" | "const" | "async" | "loop"));
                if !v.punct(prev, b'!')
                    && (empty_match || arm_arrow(v, at + 1, close).is_some())
                {
                    if nested == 0 {
                        return Some(at);
                    }
                    nested -= 1;
                }
                at = close;
            }
            K::P(b'(' | b'[') => at = v.closing(at)?,
            K::P(b'=') if v.pair(at, b'=', b'>') => return None,
            K::P(b'<') if at > 1 && v.colons(at - 2) => at = matching_angle_close(v, at)?,
            K::P(b';' | b',' | b'}' | b')' | b']') | K::Hole => return None,
            _ => {}
        }
        at += 1;
    }
    None
}

/// Visit each pattern and track the first unconditional wildcard in the match.
fn scan(
    v: &View<'_, '_>,
    mut start: usize,
    close: usize,
    check_marked: bool,
) -> Option<(bool, Option<usize>)> {
    let mut wildcard = None;
    let mut ir = false;
    while start < close {
        while v.punct(start, b'#') && v.punct(start + 1, b'[') {
            start = v.closing(start + 1)? + 1;
        }
        let (arrow, guard) = arm_arrow(v, start, close)?;
        if !ir {
            ir = alternatives(v, start, guard.unwrap_or(arrow))
                .any(|(from, to)| ir_variant(v, from, to, check_marked));
        }
        if wildcard.is_none() && guard.is_none() {
            wildcard = alternatives(v, start, arrow).find_map(|(from, to)| wildcard_token(v, from, to));
        }
        if ir && wildcard.is_some() {
            break;
        }
        start = next_arm(v, arrow + 2, close)?;
    }
    Some((ir, wildcard))
}

fn arm_arrow(v: &View<'_, '_>, mut at: usize, close: usize) -> Option<(usize, Option<usize>)> {
    let mut guard = None;
    while at < close {
        if v.pair(at, b'=', b'>') {
            return Some((at, guard));
        }
        if v.is_ident(at, "if") {
            guard = guard.or(Some(at));
        }
        match v.kind(at)? {
            K::P(b'(' | b'[' | b'{') => at = v.closing(at)?,
            K::P(b'<') if at > 1 && v.colons(at - 2) => at = matching_angle_close(v, at)?,
            K::P(b',' | b';') | K::Hole => return None,
            _ => {}
        }
        at += 1;
    }
    None
}

fn wildcard_token(v: &View<'_, '_>, from: usize, to: usize) -> Option<usize> {
    let (from, to) = pattern_bounds(v, from, to);
    (from + 1 == to && v.ident(from).is_some_and(|name| name.starts_with('_'))).then_some(from)
}

fn pattern_bounds(v: &View<'_, '_>, mut from: usize, mut to: usize) -> (usize, usize) {
    while from < to {
        if v.punct(from, b'(') && v.closing(from) == Some(to - 1) {
            from += 1;
            to -= 1;
        } else if v.punct(from, b'&') || matches!(v.ident(from), Some("ref" | "mut")) {
            from += 1;
        } else if from + 1 < to && v.path_ident(from).is_some() && v.punct(from + 1, b'@') {
            from += 2;
        } else {
            break;
        }
    }
    (from, to)
}

fn alternatives<'v, 'u, 't>(
    v: &'v View<'u, 't>,
    from: usize,
    end: usize,
) -> impl Iterator<Item = (usize, usize)> + use<'v, 'u, 't> {
    let (mut from, end) = pattern_bounds(v, from, end);
    core::iter::from_fn(move || {
        if v.punct(from, b'|') {
            from += 1;
        }
        if from >= end {
            return None;
        }
        let start = from;
        while from < end && !v.punct(from, b'|') {
            match v.kind(from)? {
                K::P(b'(' | b'[' | b'{') => from = v.closing(from)?,
                K::P(b'<') if from > 1 && v.colons(from - 2) => from = matching_angle_close(v, from)?,
                _ => {}
            }
            from += 1;
        }
        Some((start, from))
    })
}

/// Commas between closure parameters do not end a scrutinee or arm.
fn after_closure_params(v: &View<'_, '_>, body: usize, close: usize) -> Option<usize> {
    let mut at = body;
    if v.is_ident(at, "async") {
        at += 1;
    }
    if v.is_ident(at, "move") {
        at += 1;
    }
    if !v.punct(at, b'|') {
        return Some(body);
    }
    at += 1;
    while at < close {
        match v.kind(at)? {
            K::P(b'|') => return Some(at + 1),
            K::P(b'(' | b'[' | b'{') => at = v.closing(at)?,
            K::P(b';' | b'}' | b')' | b']') | K::Hole => return None,
            _ => {}
        }
        at += 1;
    }
    None
}

fn next_arm(v: &View<'_, '_>, body: usize, close: usize) -> Option<usize> {
    let mut at = after_closure_params(v, body, close)?;
    let block_expr = v.punct(body, b'{')
        || matches!(v.ident(body), Some("if" | "match" | "loop" | "while" | "for" | "unsafe" | "const" | "async"));
    while at < close {
        match v.kind(at)? {
            K::P(b',') => return Some(at + 1),
            K::P(b'(' | b'[') => at = v.closing(at)?,
            K::P(b'<') if at > 1 && v.colons(at - 2) => at = matching_angle_close(v, at)?,
            K::P(b'{') => {
                at = v.closing(at)?;
                let next = at + 1;
                if block_expr
                    && !v.punct(next, b'{')
                    && !matches!(v.ident(next), Some("else" | "as"))
                    && arm_arrow(v, next, close).is_some()
                {
                    return Some(next);
                }
            }
            _ => {}
        }
        at += 1;
    }
    Some(close)
}

fn ir_variant(v: &View<'_, '_>, at: usize, end: usize, check_marked: bool) -> bool {
    // Inspect only the outer path. For example, Some(Expr::A) matches an Option.
    let (mut at, end) = pattern_bounds(v, at, end);
    if v.colons(at) {
        at += 2;
    }
    let mut enum_name = None;
    while at < end {
        let Some(segment) = v.ident(at) else { return false };
        if !v.colons(at + 1) {
            let suffix = at + 1;
            let whole_variant = suffix == end
                || (matches!(v.kind(suffix), Some(K::P(b'(' | b'{')))
                    && v.closing(suffix) == Some(end - 1));
            return whole_variant && enum_name.is_some_and(|name| {
                CORE_IR.contains(&name) || (check_marked && marked_enum(v, name))
            });
        }
        enum_name = Some(segment);
        at += 3;
        if v.punct(at, b'<') {
            let Some(close) = matching_angle_close(v, at) else { return false };
            at = close + 1;
            if !v.colons(at) {
                return false;
            }
            at += 2;
        }
    }
    false
}

fn marked_enum(v: &View<'_, '_>, name: &str) -> bool {
    (0..v.len()).any(|at| {
        v.is_ident(at, "enum") && v.is_ident(at + 1, name) && has_marker(v, at)
    })
}

fn has_marker(v: &View<'_, '_>, mut end: usize) -> bool {
    // Walk backward over the declaration's visibility and outer attributes.
    if let Some(start) = end.checked_sub(1).and_then(|i| v.opening(i))
        && v.punct(start, b'(')
    {
        end = start;
    }
    if end > 0 && v.is_ident(end - 1, "pub") {
        end -= 1;
    }
    while end > 0 && v.punct(end - 1, b']') {
        let Some(open) = v.opening(end - 1) else { return false };
        if open == 0 || !v.punct(open - 1, b'#') {
            return false;
        }
        if end == open + 6
            && v.is_ident(open + 1, "blaze")
            && v.colons(open + 2)
            && v.is_ident(open + 4, "exhaustive_ir")
        {
            return true;
        }
        end = open - 1;
    }
    false
}

#[cfg(test)]
mod tests {
    use alloc::format;
    use super::super::tests::{FILE, found, none};
    use crate::Rule;

    const R: Rule = Rule::WildcardInIrMatch;

    #[test]
    fn catches_core_variants_and_wildcard_alternatives() {
        for ir in super::CORE_IR {
            let bad = format!("fn f(x: {ir}) {{ match x {{ crate::ir::{ir}::A(_) => {{}} _ => {{}} }} }}");
            let clean = format!("fn f(x: {ir}) {{ match x {{ crate::ir::{ir}::A(_) => {{}} {ir}::B => {{}} }} }}");
            assert_eq!(found(R, &bad, FILE), [("wildcard", "_")]);
            none(R, &[&clean]);
        }
        assert_eq!(
            found(R, "fn f() { match x { _ | Expr::A => () } }", FILE),
            [("wildcard", "_")]
        );
        assert_eq!(
            found(R, "fn f() { match read::<A, B>() { Expr::<T>::A | _ => () } }", FILE),
            [("wildcard", "_")]
        );
        assert_eq!(
            found(R, "fn f() { match x { (Expr::A | _) => () } }", FILE),
            [("wildcard", "_")]
        );
        none(R, &["fn f() { match x { Expr::B | Expr::A => () } }"]);
    }

    #[test]
    fn skips_blocks_in_the_scrutinee_but_keeps_match_results() {
        for expr in [
            "if c { a } else { b }",
            "if c { a } else if d { b } else { c }",
            "if { flag() } && enabled { a } else { b }",
            "{ x }",
            "Foo { a: 1 }",
            "Foo {}",
            "choose! { condition => a }",
            "move |a, b| { a + b }",
            "read(|a, b| { a + b })",
            "match never {}",
            "match if c { a } else { b } { 0 => a, _ => b }",
            "if match x { A => true, _ => false } { a } else { b }",
        ] {
            let bad = format!("fn f() {{ match {expr} {{ Expr::A => 0, _ => 1 }} }}");
            assert_eq!(found(R, &bad, FILE), [("wildcard", "_")]);
        }
        assert_eq!(
            found(R, "fn f() { match x { Expr::A => a, _ => b }.get() }", FILE),
            [("wildcard", "_")]
        );
        assert_eq!(
            found(R, "fn f() { match x { Expr::A => match { n } { 0 => a, _ => b } _rest => c } }", FILE),
            [("wildcard", "_rest")]
        );
    }

    #[test]
    fn catches_unconditional_wildcard_bindings_only() {
        for (pat, token) in [
            ("_other", "_other"), ("&_rest", "_rest"), ("x @ _", "_"),
            ("ref _", "_"), ("mut _", "_"), ("ref mut _", "_"),
            ("ref x @ (_)", "_"),
        ] {
            let bad = format!("fn f() {{ match x {{ ZirTag::Bind => {{}} {pat} => {{}} }} }}");
            assert_eq!(found(R, &bad, FILE), [("wildcard", token)]);
        }
        assert_eq!(
            found(R, "fn f() { match x { ref v @ ZirTag::Bind => 0, rest @ (ref _tail) => 1 } }", FILE),
            [("wildcard", "_tail")]
        );
        none(R, &[
            "fn f() { match x { ZirTag::Bind => 0, x @ _ if c => 1, ZirTag::Call => 2 } }",
            "fn f() { match x { Expr::A => 0, _other if c => 1, Expr::B => 2 } }",
            "fn f() { match x { Expr::A => 0, x @ Expr::B(_) => 1 } }",
            "fn f() { match x { Expr::A => 0, Expr::B(_rest) => 1 } }",
            "fn f() { match x { Ok(Expr::A) => 0, _rest => 1 } }",
            "fn f() { match x { Other::A => 0, x @ _ => 1 } }",
        ]);
    }

    #[test]
    fn marker_applies_to_the_declared_enum() {
        let bad = "#[blaze::exhaustive_ir] #[derive(Copy)] pub(crate) enum Tree { A, B }
                   fn f() { match tree { Tree::A => 0, _ => 1 } }";
        assert_eq!(found(R, bad, FILE), [("wildcard", "_")]);
        let unmarked = bad.replace("exhaustive_ir", "another_marker");
        none(R, &[&unmarked]);
    }

    #[test]
    fn ignores_nested_patterns_guards_and_unrelated_matches() {
        none(R, &[
            "fn f() { match n { 0 => 0, _ => 1 } }",
            "fn f() { match x { Some(Expr::A) => 0, _ => 1 } }",
            "fn f() { match x { (Expr::A, _) => 0, _ => 1 } }",
            "fn f() { match x { other::Tree::A => Expr::A, _ => Expr::B } }",
            "fn f() { match x { _ if flag => 0, Expr::A(_) | Expr::B => 1 } }",
            "fn f() { match x { Expr::A => match n { 0 => 0, _ => 1 }, Expr::B => 2 } }",
        ]);
    }

    #[test]
    fn separates_nested_matches_and_closure_parameters_from_arms() {
        assert_eq!(
            found(R, "fn f() { match match x { Expr::A => 0, _ => 1 } { 0 => 2, _ => 3 } }", FILE),
            [("wildcard", "_")]
        );
        assert_eq!(
            found(R, "fn f() { match match x { 0 => a, _ => b } { (Expr::A) => |a, b| a + b, (_) => g } }", FILE),
            [("wildcard", "_")]
        );
        assert_eq!(
            found(R, "fn f() { match x { Expr::A => {} (_) => {} } }", FILE),
            [("wildcard", "_")]
        );
    }
}
