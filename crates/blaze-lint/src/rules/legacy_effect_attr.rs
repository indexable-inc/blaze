//! Migrate effect annotations at attribute and function boundaries only.
use blaze_own::{Alloc, cap::Vec};

use super::{Kind, MAX_HEADER_STEPS, Module, View, buffered_text, item_terminator, parameter_list, primitive_integer};
use super::scope_track::matching_angle_close;
use crate::engine::{Cand, K, Plan, is_fn_modifier};
use crate::redundant_auto_derive::full_attr_delete_span;
use crate::{Arg, LintError, Rule, Span, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::LegacyEffectAttr,
    template: Template::LegacyEffectAttr,
    name: "legacy-effect-attr",
    lint: "legacy_effect_attr",
    version: 14,
    exempt: TestBits::NONE,
    kinds: &[
        Kind {
            name: "legacy-effect-attr",
            message: "Blaze 2026.11 functions are pure and total by default. Remove this redundant attribute and list only positive effects in `/ { ... }`",
        },
        Kind {
            name: "legacy-effect-list",
            message: "Blaze 2026.11 declares positive effects in the signature. Move this list to `/ { io, alloc }` before the body or semicolon, omitting the row for pure functions",
        },
        Kind {
            name: "legacy-effect-clause",
            message: "Blaze 2026.11 uses `/` to introduce effects. Replace the legacy `!` with `/` as in `fn read() / { io }`",
        },
    ],
};

pub(super) fn check_at(
    view: &View<'_, '_>,
    cands: &mut Vec<Cand>,
    fix_buf: &mut Vec<u8>,
    i: usize,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    if view.safety_allowed(i, RULE.rule) {
        return Ok(());
    }
    let hit = if view.is_ident(i, "fn") {
        clause(view, i)
    } else if view.punct(i, b'#') {
        attribute(view, fix_buf, i)?
    } else {
        None
    };
    if let Some((range, kind, plan)) = hit {
        cands.try_push(Cand { template: RULE.template, range, arg: Some(Arg::Int(kind)), plan })?;
    }
    Ok(())
}

/// Start after the parameters, skipping any generic declaration as one group.
fn after_params(view: &View<'_, '_>, function: usize) -> Option<usize> {
    view.path_ident(function + 1)?;
    Some(parameter_list(view, function + 2)?.1 + 1)
}

/// Both old syntaxes require a nonempty list of positive effects. In particular,
/// a type macro's braced input can occupy the same position as an effect row.
fn effect_list(view: &View<'_, '_>, mut at: usize, end: usize) -> bool {
    while at < end {
        if !matches!(view.ident(at), Some(
            "io" | "alloc" | "panic" | "state" | "block" | "diverge" | "async" | "suspend" | "unsafe"
                | "fs" | "net" | "clock" | "env" | "rand" | "ffi" | "sync" | "gpu" | "time" | "proc"
        )) {
            return false;
        }
        if at + 1 == end {
            return true;
        }
        if !view.punct(at + 1, b',') {
            return false;
        }
        at += 2;
    }
    false
}

fn clause(view: &View<'_, '_>, function: usize) -> Option<(Span, u32, Plan)> {
    let mut at = after_params(view, function)?;
    if view.pair(at, b'-', b'>') {
        at += 2;
        // A bang in type position (including after a function pointer's
        // arrow) denotes the never type. Stop at predicates or the body.
        let mut remaining = MAX_HEADER_STEPS;
        while !view.punct(at, b'!') {
            remaining = remaining.checked_sub(1)?;
            if matches!(view.ident(at), Some("where" | "requires" | "ensures" | "using")) {
                return None;
            }
            at = if view.punct(at, b'<') {
                matching_angle_close(view, at)? + 1
            } else if view.punct(at, b'(') || view.punct(at, b'[') {
                view.closing(at)? + 1
            } else if view.colons(at) || view.pair(at, b'-', b'>') {
                at + 2
            } else if matches!(view.kind(at), Some(K::Ident | K::Raw | K::Life | K::P(b'&' | b'*' | b'+'))) {
                at + 1
            } else {
                return None;
            };
        }
        // Even a primitive name can invoke a type macro. Require a gap before
        // the bang after an identifier, but not after a closed type group.
        let primitive = !view.touching(at - 1)
            && !view.colons(at - 3)
            && view.ident(at - 1).is_some_and(|name| {
                primitive_integer(name) || matches!(name, "bool" | "char" | "str" | "f32" | "f64")
            });
        if view.pair(at - 2, b'-', b'>')
            || !(primitive || matches!(view.kind(at - 1), Some(K::P(b'>' | b')' | b']'))))
        {
            return None;
        }
    }
    if !view.punct(at, b'!') || !view.punct(at + 1, b'{') {
        return None;
    }
    let close = view.closing(at + 1)?;
    if !matches!(view.str_at(close + 1), "{" | ";" | "where" | "using" | "requires" | "ensures")
        || !effect_list(view, at + 2, close)
    {
        return None;
    }
    let range = view.span(at, at);
    // Comments are absent from the token stream. Keep the new slash separate.
    let next = view.text.as_bytes().get(crate::index(range.end));
    let space_after = view.touching(at) || matches!(next, Some(b'/' | b'*'));
    let text = match (view.touching(at - 1), space_after) {
        (true, true) => " / ",
        (true, false) => " /",
        (false, true) => "/ ",
        (false, false) => "/",
    };
    let plan = Plan::Replace { range, text };
    Some((view.span(at, close), 2, plan))
}

fn attribute(
    view: &View<'_, '_>,
    fix_buf: &mut Vec<u8>,
    hash: usize,
) -> Result<Option<(Span, u32, Plan)>, LintError> using alloc: Alloc<'_> {
    let inner = view.punct(hash + 1, b'!');
    let open = hash + 1 + usize::from(inner);
    if !view.punct(open, b'[') || !view.is_ident(open + 1, "blaze") || !view.colons(open + 2) {
        return Ok(None);
    }
    let Some(close) = view.closing(open) else { return Ok(None) };
    let range = view.span(hash, close);
    let Some(delete) = full_attr_delete_span(view.text, range) else { return Ok(None) };
    let name = open + 4;
    if close == name + 1 && matches!(view.ident(name), Some("pure" | "noalloc" | "nopanic" | "nonblocking")) {
        return Ok(Some((range, 0, Plan::Replace { range: delete, text: "" })));
    }
    if !view.is_ident(name, "expect") || !view.punct(name + 1, b'(') || view.closing(name + 1) != close.checked_sub(1) {
        return Ok(None);
    }
    let plan = if inner || !effect_list(view, name + 2, close - 1) {
        Plan::None
    } else if let Some((at, gap)) = effect_insertion(view, close + 1) {
        let effects = view.span(name + 2, close - 2).of(view.text);
        buffered_text(fix_buf, &[" / { ", effects, " }", gap])?
            .map_or(Plan::None, |text| Plan::MoveEffects { delete, at, text })
    } else {
        Plan::None
    };
    Ok(Some((range, 1, plan)))
}

fn effect_insertion(view: &View<'_, '_>, mut at: usize) -> Option<(u32, &'static str)> {
    while view.punct(at, b'#') && view.punct(at + 1, b'[') {
        // Two migrations must never insert competing rows at the same offset.
        if view.is_ident(at + 2, "blaze") && view.colons(at + 3) && view.is_ident(at + 5, "expect") {
            return None;
        }
        at = view.closing(at + 1)? + 1;
    }
    if view.is_ident(at, "pub") {
        at += 1;
        if view.punct(at, b'(') {
            at = view.closing(at)? + 1;
        }
    }
    while view.ident(at).is_some_and(is_fn_modifier) {
        at += 1;
    }
    if view.is_ident(at, "extern") {
        at += 1;
        at += usize::from(view.kind(at) == Some(K::Lit));
    }
    if !view.is_ident(at, "fn") {
        return None;
    }
    at = after_params(view, at)?;
    let end = item_terminator(view, at, true)?;
    let mut insert = end;
    // Keep scanning past the first clause. An existing row can follow a predicate.
    while at < end {
        if matches!(view.str_at(at), "/" | "!") && view.punct(at + 1, b'{') {
            return None;
        }
        if matches!(view.kind(at), Some(K::P(b'(' | b'[' | b'{'))) {
            at = view.closing(at)?;
        } else if insert == end && view.punct(at, b'<') {
            at = matching_angle_close(view, at)?;
        } else if insert == end && matches!(view.ident(at), Some("where" | "requires" | "ensures" | "using"))
            && !view.colons(at - 2) && !view.pair(at - 2, b'-', b'>')
        {
            insert = at;
        }
        at += 1;
    }
    let last = view.tok(insert - 1)?.end;
    let gap = if !view.punct(insert, b';') && view.touching(insert - 1) { " " } else { "" };
    Some((last, gap))
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, assert_fix, found};
    use crate::{Rule, Scope, TestBits};

    const RULE: Rule = Rule::LegacyEffectAttr;

    #[test]
    fn removes_default_effects_even_in_tests() {
        for src in [
            "#![blaze::pure]\nfn f() {}",
            "#[blaze::pure] fn f() {}",
            "#[blaze::noalloc] fn f() {}",
            "#[blaze::nopanic] fn f() {}",
            "#[blaze::nonblocking] fn f() {}",
        ] {
            assert!(found(RULE, src, FILE).is_empty());
            assert_eq!(found(RULE, src, Scope::file(TestBits::CFG, false, false).in_blaze_edition()).len(), 1);
            assert_fix(RULE, src, "fn f() {}");
        }
    }

    #[test]
    fn moves_expect_and_replaces_signature_bangs() {
        for (src, fixed) in [
            ("#[blaze::expect(io, alloc)] pub fn f() {}", "pub fn f() / { io, alloc } {}"),
            ("#[blaze::expect(io)] #[inline] fn read() {}", "#[inline] fn read() / { io } {}"),
            (
                "#[blaze::expect(io)] fn f(x: u32) requires(x > 0) {}",
                "fn f(x: u32) / { io } requires(x > 0) {}",
            ),
            ("#[blaze::expect(io)] fn f() -> u32 ensures(true) { 1 }", "fn f() -> u32 / { io } ensures(true) { 1 }"),
            ("#[blaze::expect(io)] fn f() using fs {}", "fn f() / { io } using fs {}"),
            ("#[blaze::expect(io)] fn f<T>() where T: Copy {}", "fn f<T>() / { io } where T: Copy {}"),
            (
                "#[blaze::expect(fs, net)] #[cfg(unix)] #[doc = \"reads\"] pub(crate) fn read() {}",
                "#[cfg(unix)] #[doc = \"reads\"] pub(crate) fn read() / { fs, net } {}",
            ),
            ("trait T { #[blaze::expect(io)] fn f(); }", "trait T { fn f() / { io }; }"),
            ("fn f() ! { io } {}", "fn f() / { io } {}"),
            ("fn f() !/*keep*/{ io } {}", "fn f() / /*keep*/{ io } {}"),
            ("fn f()!// keep\n{ io } {}", "fn f() / // keep\n{ io } {}"),
            ("fn f() -> u32 ! { io } {}", "fn f() -> u32 / { io } {}"),
            ("fn f() -> &str ! { state } {}", "fn f() -> &str / { state } {}"),
            ("fn f() -> () ! { io } {}", "fn f() -> () / { io } {}"),
            ("fn f() -> [T; 2] ! { io } {}", "fn f() -> [T; 2] / { io } {}"),
            ("fn f() -> Option<u32> ! { io } {}", "fn f() -> Option<u32> / { io } {}"),
            ("fn f() -> Option<u32>! { io } {}", "fn f() -> Option<u32> / { io } {}"),
            ("fn f()!{ io } {}", "fn f() / { io } {}"),
            (
                "fn f<'a>() -> &'a mut path::Ty<([u8; 2], T)>! { alloc } {}",
                "fn f<'a>() -> &'a mut path::Ty<([u8; 2], T)> / { alloc } {}",
            ),
            ("fn f(x: u32) -> u32 ! { io, alloc } { x }", "fn f(x: u32) -> u32 / { io, alloc } { x }"),
            ("trait T { fn f() ! { io }; }", "trait T { fn f() / { io }; }"),
            ("fn f<T>() ! { io } where T: Copy {}", "fn f<T>() / { io } where T: Copy {}"),
            ("fn f() ! { io } using fs {}", "fn f() / { io } using fs {}"),
            ("fn f(x: u32) ! { io } requires(x > 0) {}", "fn f(x: u32) / { io } requires(x > 0) {}"),
            ("fn f() ! { io } ensures(true) {}", "fn f() / { io } ensures(true) {}"),
        ] {
            assert!(found(RULE, src, FILE).is_empty());
            assert_fix(RULE, src, fixed);
            assert!(found(RULE, fixed, FILE.in_blaze_edition()).is_empty());
        }
    }

    #[test]
    fn unsupported_expectations_are_diagnostic_only() {
        for src in [
            "#[blaze::expect()] fn f() {}",
            "#[blaze::expect(IO)] fn f() {}",
            "#[blaze::expect(unknown)] fn f() {}",
            "#[blaze::expect(io alloc)] fn f() {}",
            "#[blaze::expect(io,,alloc)] fn f() {}",
            "#[blaze::expect(io, alloc(x))] fn f() {}",
            "#[blaze::expect(io + net)] fn f() {}",
            "#[blaze::expect(io)] #[inline] fn f() / { alloc } {}",
            "#[blaze::expect(io)] fn f<T>() where T: Copy / { alloc } {}",
            "#[blaze::expect(io)] fn f<T>() / { alloc } where T: Copy {}",
        ] {
            assert_fix(RULE, src, src);
        }
    }

    #[test]
    fn ignores_other_bangs_and_lint_expectations() {
        for src in [
            "fn f() -> ! { loop {} }",
            "fn f() { let x = !flag; vec! { 1 }; }",
            "fn f() -> ty! { T } {}",
            "fn f() -> ty! { io } {}",
            "fn f() -> Ty! { io } {}",
            "fn f() -> &T ! { io } {}",
            "fn f() -> impl A + B! { proc } {}",
            "fn f() -> u32!{io} {}",
            "fn g() -> u32! { io } {}",
            "fn f() -> path::u32! { io } {}",
            "fn f() -> path::ty ! { io } {}",
            "fn f() -> ty ! { T } {}",
            "fn f() -> ty ! { io + net } {}",
            "fn f() -> ty ! { unknown } {}",
            "fn f() -> ty ! { io net } {}",
            "fn f() -> ty ! { io } + Bound {}",
            "fn f() -> Wrapper<ty ! { io }> {}",
            "fn f() -> fn() -> ! { loop {} }",
            "quote! { #[blaze::pure] fn f() ! { io } {} }",
            "#[expect(blaze::glob_import, reason = \"test\")] fn f() {}",
            "#[expect(blaze::legacy_effect_attr, reason = \"migration\")] #[blaze::pure] fn f() {}",
            "#[expect(blaze::legacy_effect_attr, reason = \"migration\")] fn f() ! { io } {}",
        ] {
            assert!(found(RULE, src, FILE.in_blaze_edition()).is_empty(), "{src}");
        }
    }
}
