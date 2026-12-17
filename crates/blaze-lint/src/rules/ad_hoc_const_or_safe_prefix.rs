use blaze_own::{Alloc, cap::Vec};

use super::{Kind, Module, View, decl_ident};
use crate::engine::{Cand, Plan};
use crate::{Arg, LintError, Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::AdHocConstOrSafePrefix,
    template: Template::AdHocConstOrSafePrefix,
    name: "ad-hoc-const-or-safe-prefix",
    lint: "ad_hoc_const_or_safe_prefix",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[
        Kind {
            name: "const-constructor",
            message: "Use one pure constructor for runtime and compile-time calls. Pure functions support CTFE and `?` works in const contexts.",
        },
        Kind {
            name: "safe-type",
            message: "Safety is the default. Choose a type name without the `Safe` prefix.",
        },
    ],
};

pub(crate) fn strip_safe_prefix(name: &str) -> Option<&str> {
    name.strip_prefix("Safe").filter(|rest| rest.as_bytes().first().is_some_and(u8::is_ascii_uppercase))
}

pub(super) fn check_at(
    view: &View<'_, '_>, cands: &mut Vec<Cand>, i: usize,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    if !view.scope.blaze_edition {
        return Ok(());
    }
    let kind = if view.is_ident(i, "fn") {
        if !matches!(decl_ident(view, i + 1), Some("const_parse" | "const_new")) {
            return Ok(());
        }
        0
    } else if matches!(view.ident(i), Some("struct" | "enum" | "type" | "trait" | "union"))
        && decl_ident(view, i + 1).and_then(strip_safe_prefix).is_some()
    {
        1
    } else {
        return Ok(());
    };
    if view.safety_allowed(i, RULE.rule) {
        return Ok(());
    }
    // A declaration-only rename can collide with an existing item or break callers.
    cands.try_push(Cand {
        template: RULE.template,
        range: view.span(i + 1, i + 1),
        arg: Some(Arg::Int(kind)),
        plan: Plan::None,
    })?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, found, message};
    use crate::{Findings, Rule, RuleSet, Scope, TestBits, Unit, lint};

    const R: Rule = Rule::AdHocConstOrSafePrefix;
    const BLAZE: Scope = FILE.in_blaze_edition();

    #[test]
    fn declarations_in_production_and_tests() {
        let src = "pub const fn const_new<T>(value: T) {}
            const fn const_parse() {}
            impl Parser { fn const_parse<T>() {} fn const_new() {} }
            struct SafeRelPath;
            enum SafeUrl<T> { Path(T) }
            type SafeEnvVar = String;
            trait SafeRead {}
            union SafeBits { bits: u64 }
            struct r#SafePath;";
        assert!(found(R, src, FILE).is_empty());
        for scope in [BLAZE, Scope::file(TestBits::ATTR, false, false).in_blaze_edition()] {
            assert_eq!(found(R, src, scope), [
                ("const-constructor", "const_new"),
                ("const-constructor", "const_parse"),
                ("const-constructor", "const_parse"),
                ("const-constructor", "const_new"),
                ("safe-type", "SafeRelPath"),
                ("safe-type", "SafeUrl"),
                ("safe-type", "SafeEnvVar"),
                ("safe-type", "SafeRead"),
                ("safe-type", "SafeBits"),
                ("safe-type", "r#SafePath"),
            ]);
        }
    }

    #[test]
    fn only_raw_identifiers_escape_declaration_names() {
        let src = "fn r#const_parse() {} struct r#SafeUrl; fn k#const_new() {} struct k#SafeBits;";
        assert_eq!(found(R, src, BLAZE), [
            ("const-constructor", "r#const_parse"),
            ("safe-type", "r#SafeUrl"),
        ]);
    }

    #[test]
    fn references_similar_names_quoted_tokens_and_suppressions() {
        for src in [
            "struct Safe; enum Safety {} type SafetyValve = u8; trait Safeguard {} struct Safe_Url; struct SafeÉ;",
            "fn const_parser() {} fn const_newer() {} const fn parse() {}",
            "fn f(x: SafeUrl) -> SafeUrl { const_parse(x); SafeUrl::const_new() }",
            "impl SafeRead for SafeUrl {} type Alias = SafeUrl; use p::SafeUrl;",
            "fn f() { let SafeUrl(x) = const_new(); let p = T::const_parse; SafeUrl(x); }",
            r##"/* struct SafeUrl; */ fn f() { "fn const_new()"; r#"type SafeUrl"#; } // fn const_parse()"##,
            "#[meta(struct SafeUrl)] fn f() { quote! { fn const_parse() {} } }",
            "#[allow(blaze::ad_hoc_const_or_safe_prefix)] pub const fn const_new() {}",
            "#[allow(blaze::ad_hoc_const_or_safe_prefix)] pub struct SafeUrl;",
        ] {
            assert!(found(R, src, BLAZE).is_empty(), "{src}");
        }
    }

    #[test]
    fn suggests_the_exact_name_without_renaming_only_the_declaration() {
        let alloc = blaze_own::testing::heap().alloc();
        let rules = RuleSet::only(&[R]);
        for (text, suggestion, guidance) in [
            ("fn const_parse() {}", "`parse`", "CTFE"),
            ("pub const fn const_new() {}", "`new`", "`?`"),
            ("struct SafeUrl;", "`Url`", "Safety"),
            ("struct SafeSafeUrl;", "`Url`", "Safety"),
            ("struct SafeSafetyValve;", "`SafetyValve`", "Safety"),
            ("type SafeEnvVar = String;", "`EnvVar`", "Safety"),
            ("struct SafePathé;", "`Pathé`", "Safety"),
            ("struct r#SafeRelPath;", "`RelPath`", "Safety"),
        ] {
            let mut out = Findings::new_in(alloc);
            let unit = Unit { text, holes: &[], scope: BLAZE };
            assert!(lint(&rules, &unit, alloc, &mut out).is_ok());
            let Some(finding) = out.list.first() else { panic!("missing finding for {text}") };
            assert!(out.fixes_of(finding).is_empty());
            let rendered = message(&rules, text, &out, finding);
            assert!(rendered.as_str().contains(finding.range.of(text)));
            assert!(rendered.as_str().contains(suggestion), "{text}");
            if text == "struct SafeSafeUrl;" {
                assert!(!rendered.as_str().contains("`SafeUrl`"));
            }
            assert!(rendered.as_str().contains(guidance), "{text}");
        }
    }
}
