use blaze_own::{Alloc, cap::Vec};

use super::{Kind, Module, View};
use crate::engine::{Cand, K, Plan};
use crate::{Arg, LintError, Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::ReversedSyntaxSugar,
    template: Template::ReversedSyntaxSugar,
    name: "reversed-syntax-sugar",
    lint: "reversed_syntax_sugar",
    version: 12,
    exempt: TestBits::NONE,
    kinds: &[
        Kind {
            name: "inferred-variant",
            message: "the leading dot leaves the enum implicit. In Blaze 2026.11 write `Enum::Variant` to identify its owner.",
        },
        Kind {
            name: "elvis-operator",
            message: "the Elvis operator hides the fallback branch. In Blaze 2026.11 use an explicit `match` or `.unwrap_or_else(...)`.",
        },
        Kind {
            name: "format-prefix",
            message: "replace the format prefix with `bstd::fmt::format(template, args)` using alloc and handle the result, or write through `core::fmt::Write`.",
        },
    ],
};

/// Distinguish a comparison from the end of an explicit turbofish receiver.
fn closes_turbofish(view: &View<'_, '_>, mut at: usize) -> bool {
    let mut depth = 1usize;
    while at > 0 {
        at -= 1;
        if let Some(open) = view.opening(at) {
            at = open;
        } else if view.punct(at, b'<') {
            depth -= 1;
            if depth == 0 {
                return at >= 2 && view.colons(at - 2);
            }
        } else if view.punct(at, b'>') && !(at > 0 && view.pair(at - 1, b'-', b'>')) {
            depth += 1;
        } else if matches!(view.kind(at), Some(K::Hole | K::P(b';' | b'{' | b'(' | b'[' | b'.'))) {
            break;
        }
    }
    false
}

fn variant_position(view: &View<'_, '_>, i: usize) -> bool {
    let Some(prev) = i.checked_sub(1) else { return true };
    matches!(view.ident(prev), Some("return" | "break" | "yield" | "if" | "while" | "match" | "in"))
        || matches!(view.kind(prev), Some(K::P(
            b'=' | b'(' | b'[' | b'{' | b',' | b';' | b':' | b'&' | b'|' | b'!' |
            b'+' | b'-' | b'*' | b'/' | b'%' | b'^' | b'<'
        )))
        || (view.punct(prev, b'>') && !closes_turbofish(view, prev))
}

pub(super) fn check_at(
    view: &View<'_, '_>,
    cands: &mut Vec<Cand>,
    i: usize,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    if !view.scope.blaze_edition || !view.touching(i) {
        return Ok(());
    }
    let kind = if view.punct(i, b'.') && view.ident(i + 1)
        .is_some_and(|name| name.as_bytes().first().is_some_and(u8::is_ascii_uppercase))
        && variant_position(view, i)
    {
        0
    } else if view.pair(i, b'?', b':') && !view.colons(i + 1) {
        1
    } else if matches!(view.kind(i), Some(K::Other | K::Ident)) && view.str_at(i) == "f"
        && view.kind(i + 1) == Some(K::Lit)
        && view.str_at(i + 1).strip_prefix('"').is_some_and(|s| s.ends_with('"'))
    {
        // The lexer maps UnknownPrefix to Other. ZIR can supply an identifier.
        2
    } else {
        return Ok(());
    };
    if view.safety_allowed(i, RULE.rule) {
        return Ok(());
    }
    let range = view.span(i, i + 1);
    cands.try_push(Cand { template: RULE.template, range, arg: Some(Arg::Int(kind)), plan: Plan::None })?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, assert_fix, found};
    use crate::{Rule, Scope, TestBits};

    const R: Rule = Rule::ReversedSyntaxSugar;
    const BLAZE: Scope = FILE.in_blaze_edition();

    #[test]
    fn witnesses_in_both_production_and_tests() {
        let src = r#"fn f() { let x = .Some(a ?: b); return f"ok"; }"#;
        assert!(found(R, src, FILE).is_empty());
        for scope in [BLAZE, Scope::file(TestBits::ATTR, false, false).in_blaze_edition()] {
            assert_eq!(found(R, src, scope), [
                ("inferred-variant", ".Some"),
                ("elvis-operator", "?:"),
                ("format-prefix", r#"f"ok""#),
            ]);
        }
    }

    #[test]
    fn expression_boundaries() {
        for src in [
            ".A", "return .A", "break .A", "x == .A", "x => .A", "x |> .A", "f(.A)", "[.A]",
            "x > .A", "x >= .A", "x < .A", "x + .A", "x - .A", "x * .A", "x / .A", "x % .A",
            "x & .A", "x | .A", "x ^ .A", "!.A",
        ] {
            assert_eq!(found(R, src, BLAZE), [("inferred-variant", ".A")], "{src}");
        }
        for src in [
            "x |> f", "x.match { A::One => 1 }", "Enum::Variant", "x.unwrap_or_else(f)",
            "value?.Field", "T::<Vec<X>>.Field",
            "x.A; self.A; a().A; [x].A; { x }.A; 1.0; x.0; x..A; x..=A; T::<X>.A;",
            r#"f "text"; x ? : y; . A; "?: .A"; /* .A */"#,
            r#"#[meta(.A)] fn f() { quote! { .A ?: f"ok" } }"#,
            r#"#[expect(blaze::reversed_syntax_sugar, reason = "migration")] fn f() { .A ?: f"x" }"#,
        ] {
            assert!(found(R, src, BLAZE).is_empty(), "{src}");
        }
    }

    #[test]
    fn format_prefix_requires_explicit_arguments_and_error_handling() {
        let src = r#"fn f() { f"hello {name}" }"#;
        assert_fix(R, src, src);
        assert!(super::RULE.kinds.iter().any(|kind| {
            kind.name == "format-prefix"
                && kind.message.contains("bstd::fmt::format(")
                && kind.message.contains("core::fmt::Write")
        }));
    }
}
