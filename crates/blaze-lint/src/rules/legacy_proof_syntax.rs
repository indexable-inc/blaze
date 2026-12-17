//! Guide migration of legacy laws and specification functions without changing proof obligations.
use blaze_own::{Alloc, cap::Vec};

use super::{Kind, Module, View, decl_ident, modified_fn, parameter_list, scope_track};
use crate::engine::{Cand, K, Plan};
use crate::{Arg, LintError, Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::LegacyProofSyntax,
    template: Template::LegacyProofSyntax,
    name: "legacy-proof-syntax",
    lint: "legacy_proof_syntax",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[
        Kind {
            name: "legacy-law",
            message: "For a trait or quotient law, preserve the proposition in `proof fn name(...) ensures(proposition);`.",
        },
        Kind {
            name: "spec-fn",
            message: "Replace `spec fn` with a plain pure `fn` for runtime, CTFE and proof reuse or `ghost fn` for an erased verification-only helper.",
        },
    ],
};

pub(super) fn check_at(
    view: &View<'_, '_>,
    cands: &mut Vec<Cand>,
    i: usize,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    if !view.scope.blaze_edition || !matches!(view.ident(i), Some("law" | "spec")) {
        return Ok(());
    }
    let Some(tok) = view.tok(i) else { return Ok(()) };
    if tok.after_dot() || tok.after_colons() || view.safety_allowed(i, RULE.rule) {
        return Ok(());
    }
    let (range, kind) = if view.is_ident(i, "law") {
        if law_terminator(view, i).is_none() {
            return Ok(());
        }
        (view.span(i, i + 1), 0)
    } else {
        let Some(fn_at) = modified_fn(view, i) else { return Ok(()) };
        // Only the author knows whether this helper should be executable.
        (view.span(i, fn_at + 1), 1)
    };
    cands.try_push(Cand { template: RULE.template, range, arg: Some(Arg::Int(kind)), plan: Plan::None })?;
    Ok(())
}

/// Diagnostics and outer attributes must agree on the semicolon belonging to this law.
pub(super) fn law_terminator(view: &View<'_, '_>, i: usize) -> Option<usize> {
    decl_ident(view, i + 1)?;
    let (_, close) = parameter_list(view, i + 2)?;
    let colon = close + 1;
    if !view.punct(colon, b':') || view.colons(colon) {
        return None;
    }
    // Only a top-level semicolon ends the proposition. Skip array lengths,
    // calls and blocks in a single step using the lexer's delimiter pairs.
    let mut at = colon + 1;
    while at < view.len() {
        if view.punct(at, b';') {
            return (at > colon + 1).then_some(at);
        }
        // A pointer qualifier in the proposition does not start a new item.
        let const_item = view.is_ident(at, "const")
            && !view.punct(at - 1, b'*')
            && (view.is_ident(at + 1, "fn")
                || (decl_ident(view, at + 1).is_some() && view.punct(at + 2, b':') && !view.colons(at + 2)));
        // A `const static { ... }` expression has no declaration name or type.
        let static_item = view.is_ident(at, "static") && {
            let name = at + 1 + usize::from(view.is_ident(at + 1, "mut"));
            decl_ident(view, name).is_some() && view.punct(name + 1, b':') && !view.colons(name + 1)
        };
        if matches!(view.kind(at)?, K::Hole | K::P(b')' | b']' | b'}'))
            || matches!(view.ident(at), Some("trait" | "impl" | "mod" | "struct" | "enum" | "use"))
            || (view.is_ident(at, "fn") && !view.punct(at + 1, b'('))
            || (matches!(view.ident(at), Some("law" | "quotient" | "type")) && decl_ident(view, at + 1).is_some())
            || const_item
            || static_item
        {
            return None;
        }
        at = if matches!(view.kind(at), Some(K::P(b'(' | b'[' | b'{'))) {
            view.closing(at)? + 1
        } else if view.punct(at, b'<') && (at == colon + 1 || view.colons(at - 2)) {
            // A turbofish or leading qualified path can contain commas and
            // function pointer types. An infix comparison is not a group.
            scope_track::matching_angle_close(view, at)? + 1
        } else {
            at + 1
        };
    }
    None
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, assert_fix, found};
    use crate::Rule;

    const RULE: Rule = Rule::LegacyProofSyntax;

    #[test]
    fn witnesses_identify_the_item_and_its_migration() {
        let src = "trait T { law ok(): true; spec fn test(); }";
        assert_eq!(found(RULE, src, FILE.in_blaze_edition()), [
            ("legacy-law", "law ok"), ("spec-fn", "spec fn test"),
        ]);
        let [law, spec] = super::RULE.kinds else { panic!("expected both proof witnesses") };
        assert!(law.message.contains("proof fn name(...) ensures(proposition)"));
        assert!(spec.message.contains("pure `fn`") && spec.message.contains("ghost fn"));
    }

    #[test]
    fn complete_laws_are_guidance_only() {
        for src in [
            "trait Eq { law same(&self, x: &T): self.eq(x, x); }",
            "quotient Q { law ok<T>(x: T): { let a = [x; 2]; valid(a) }; }",
            "trait T { law α() // keep\n: /* β */ true /* γ */; }",
            "trait T { law ok(): size_of::<fn()>() > 0; }",
            "trait T { law pair(): check::<fn(A) -> B, fn()>() && x < y; }",
            "trait T { law callbacks(): callbacks |> |cb: fn(A) -> B| valid(cb); }",
            "trait T { law a(&mut self, x: Pair<A, B>,): !p!(x) || (x.0 != self.f()[0]); }",
            "trait T { law ready(x: Task): x.await; }",
        ] {
            assert!(found(RULE, src, FILE).is_empty());
            assert_fix(RULE, src, src);
        }
    }

    #[test]
    fn only_static_declarations_end_a_proposition() {
        let scope = FILE.in_blaze_edition();
        let src = "trait T { law ok(): const static { true }; }";
        assert_eq!(found(RULE, src, scope), [("legacy-law", "law ok")]);
        for src in [
            "trait T { law missing(): true static NEXT: bool = true; }",
            "trait T { law missing(): true static mut NEXT: bool = true; }",
        ] {
            assert!(found(RULE, src, scope).is_empty(), "{src}");
        }
    }

    #[test]
    fn pointer_qualifier_does_not_end_a_proposition() {
        let src = "trait T { law ptr(x: *const u8): forall |y: *const u8| x == y; }";
        assert_eq!(found(RULE, src, FILE.in_blaze_edition()), [("legacy-law", "law ptr")]);
        assert_fix(RULE, src, src);
    }

    #[test]
    fn long_generic_proof_declarations_are_recognized() {
        use core::fmt::Write;

        for (head, tail, kind) in [
            ("spec fn f", "() {}", "spec-fn"),
            ("law f", "(): true;", "legacy-law"),
        ] {
            let mut src = blaze_own::FixedString::<32768>::new();
            assert!(src.write_fmt(format_args!("{head}<")).is_ok());
            for i in 0..2049 {
                assert!(src.write_fmt(format_args!("T{i},")).is_ok());
            }
            assert!(src.write_fmt(format_args!(">{tail}")).is_ok());
            assert_eq!(found(RULE, src.as_str(), FILE.in_blaze_edition()), [(kind, head)]);
        }
    }

    #[test]
    fn spec_modifiers_require_an_execution_choice() {
        for src in [
            "spec fn f() {}",
            "pub spec fn f<T>(x: T) {}",
            "const spec fn f() {}",
            "spec const fn f() {}",
            "pub spec unsafe fn f() {}",
            r#"pub(crate) spec extern "C" fn f() {}"#,
            "spec async fn f() {}",
            "spec gen fn f() {}",
            "spec pure comptime const unsafe extern \"C\" fn f() {}",
            "trait T { spec fn f(); }",
            "impl T { spec/*keep*/fn f() {} }",
            "impl T { default spec fn f() {} }",
        ] {
            assert!(found(RULE, src, FILE).is_empty());
            assert_eq!(found(RULE, src, FILE.in_blaze_edition()).len(), 1, "{src}");
            assert_fix(RULE, src, src);
        }
    }

    #[test]
    fn ambiguous_propositions_are_diagnostic_only() {
        for src in [
            "trait T { law a(): true next!(); }",
            "trait T { law a(): true false; }",
            "trait T { law a(): check(true false); }",
            "trait T { law a(): x ==; }",
            "trait T { law a(): x, y; }",
            "trait T { law a(): x. ; }",
            "trait T { law a(): x == y z; }",
        ] {
            assert_eq!(found(RULE, src, FILE.in_blaze_edition()), [("legacy-law", "law a")]);
            assert_fix(RULE, src, src);
        }
    }

    #[test]
    fn malformed_parameters_are_diagnostic_only() {
        for src in [
            "trait T { law a(x:): true; }",
            "trait T { law a(: T): true; }",
            "trait T { law a(x:, y: T): true; }",
            "trait T { law a(x: T y: U): true; }",
            "trait T { law a(x: T:): true; }",
            "trait T { law a(x: &): true; }",
            "trait T { law a(x: T,,): true; }",
            "trait T { law a<T:>(x: T): true; }",
        ] {
            assert_eq!(found(RULE, src, FILE.in_blaze_edition()), [("legacy-law", "law a")]);
            assert_fix(RULE, src, src);
        }
    }

    #[test]
    fn proof_names_require_identifiers() {
        let scope = FILE.in_blaze_edition();
        for src in ["spec fn if() {}", "trait T { law if(): true; }", "law r#self(): true;"] {
            assert!(found(RULE, src, scope).is_empty(), "{src}");
        }
        assert_eq!(found(RULE, "spec fn r#type() {}", scope), [("spec-fn", "spec fn r#type")]);
        let src = "trait T { law r#type(): true; }";
        assert_eq!(found(RULE, src, scope), [("legacy-law", "law r#type")]);
        assert_fix(RULE, src, src);
    }

    #[test]
    fn requires_declarations_and_respects_suppression() {
        for src in [
            "fn law(x: u8) {} fn spec_fn() { let law = 1; law(x); law_foo(); }",
            "struct spec { spec: u8 } fn f(spec: spec) { let _ = spec.spec; }",
            "trait T { fn law(); fn spec(); }",
            "trait T { law broken(): ; law missing(): true }",
            "trait T { law broken(): (]); }",
            "trait T { law broken(x: [u8): true; }",
            "trait T { law broken(): { check([x); }; }",
            "trait T { law missing(): size_of::<fn()>() > 0 fn next(); }",
            "trait T { law missing(): true fn next(); }",
            "trait T { law missing(): true const fn next(); }",
            "trait T { law missing(): true const NEXT: bool = true; }",
            "trait T { law missing(): check::<fn(A) -> B(); }",
            "type Callback = spec fn(u8); spec const VALUE: usize = 1;",
            "spec extern 'C' fn invalid() {}",
            "spec r#unsafe fn invalid() {}",
            "ghost fn f() {} fn g() {}",
            "quote! { law identity(): true; spec fn f() {} }",
            "#[tokens(spec fn f() {})] fn g() {}",
            "/* law same(): true; */ // spec fn f() {}",
            r##"fn f() { let _ = "law same(): true;"; let _ = r#"spec fn f() {}"#; }"##,
            "#[allow(blaze::legacy_proof_syntax)] pub spec fn f() {}",
            "trait T { #[allow(blaze::legacy_proof_syntax)] law same(): true; }",
        ] {
            assert!(found(RULE, src, FILE.in_blaze_edition()).is_empty(), "{src}");
        }
    }
}
