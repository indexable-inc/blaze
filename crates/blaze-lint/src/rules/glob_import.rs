//! Follow use trees from their keyword so a star in an expression is never an import.
use blaze_own::{Alloc, cap::Vec};

use super::{Kind, Module, View};
use crate::engine::{Cand, K, Plan};
use crate::{Arg, LintError, Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::GlobImport,
    template: Template::GlobImport,
    name: "glob-import",
    lint: "glob_import",
    version: 12,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "glob-import",
        message: "A new export can silently change the names in scope. Replace the glob with explicit item imports. If the edition prelude makes the import redundant, remove it manually after checking for uses.",
    }],
};

pub(super) fn check_at(
    view: &View<'_, '_>, cands: &mut Vec<Cand>, i: usize,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    if !view.is_ident(i, "use") || !view.scope.blaze_edition || view.safety_allowed(i, RULE.rule) {
        return Ok(());
    }

    let mut start = i + 1;
    let mut at = start;
    let mut depth = 0usize;
    while let Some(tok) = view.tok(at) {
        if tok.in_attr() || view.is_ident(at, "use") {
            return Ok(());
        }
        if view.punct(at, b'{') {
            depth += 1;
            start = at + 1;
        } else if depth > 0 && view.punct(at, b'}') {
            depth -= 1;
        } else if depth > 0 && view.punct(at, b',') {
            start = at + 1;
        } else if view.punct(at, b'*') {
            if at != start && (at < 2 || !view.colons(at - 2)) {
                return Ok(());
            }
            // A bare star in a group inherits the prefix of the use tree.
            let first = if at == start { i + 1 } else { start };
            cands.try_push(Cand {
                template: RULE.template,
                range: view.span(first, at),
                arg: Some(Arg::Int(0)),
                plan: Plan::None,
            })?;
        } else if !matches!(tok.k, K::Ident | K::Raw | K::P(b':')) {
            return Ok(());
        }
        at += 1;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, assert_fix, found};
    use crate::{Rule, Scope, TestBits};

    #[test]
    fn paths_and_nested_globs_in_every_scope() {
        let rule = Rule::GlobImport;
        let src = "use foo::bar::*; pub use foo::*; use foo::{a, bar::*}; use ::foo::*; use super::*;";
        for scope in [FILE, Scope::file(TestBits::CFG, false, false)] {
            assert!(found(rule, src, scope).is_empty());
            assert_eq!(found(rule, src, scope.in_blaze_edition()), [
                ("glob-import", "foo::bar::*"),
                ("glob-import", "foo::*"),
                ("glob-import", "bar::*"),
                ("glob-import", "::foo::*"),
                ("glob-import", "super::*"),
            ]);
        }
        assert_eq!(found(rule, "use a::{b::{c, *}, d::*};", FILE.in_blaze_edition()).len(), 2);
    }

    #[test]
    fn every_glob_is_diagnostic_only_even_in_an_isolated_unit() {
        for src in [
            "#![no_std]\nuse bstd::prelude::*;\nfn f() {}",
            "use bstd::prelude::*;", "use std::prelude::*;", "use std::prelude::v1::*;",
            "use ::core::prelude::rust_2024::*;", "use blaze_std::prelude::*;",
            "/// Prelude exports\nuse bstd::prelude::*;\nfn f() {}",
            "use custom as bstd;\nuse bstd::prelude::*;",
            "#![cfg_attr(test, no_implicit_prelude)]\nuse std::prelude::*;",
            "use std::prelude::v1::*;\nfn f<T: ToOwned>() {}",
            "#![no_implicit_prelude]\nuse bstd::prelude::*;",
            "use std::prelude::*;\nmod std {}",
            "mod core;\nuse bstd::prelude::*;",
            "mod bstd {}\nuse bstd::prelude::*;",
            "mod blaze_std;\nuse std::prelude::*;",
            "use third_party::prelude::*;", "use crate::domain::prelude::*;", "use crate::prelude::*;",
            "use super::*;", "use foo::{a, bar::*};", "use std::{prelude::*, fmt};",
            "pub use bstd::prelude::*;", "#[cfg(test)] use std::prelude::v1::*;",
            "use foo::std::prelude::*;", "use std::domain::prelude::*;", "use std::prelude::custom::*;",
        ] {
            assert_fix(Rule::GlobImport, src, src);
        }
    }

    #[test]
    fn local_vec_matcher_quotes_globs() {
        let src = concat!("macro_rules", "! vec { ($($t:tt)*) => {}; } fn f() { vec! { use foo::*; } }");
        assert!(found(Rule::GlobImport, src, FILE.in_blaze_edition()).is_empty());
    }

    #[test]
    fn ignores_non_imports_and_expected_globs() {
        let src = r#"
            #[expect(blaze::glob_import, reason = "local fixture")]
            use super::*;
            use foo::{a, bar::b};
            // use comment::*;
            #[attr(use attr::*;)]
            fn f() { quote! { use foo::*; } let s = "use s::*;"; let n = a * b + *ptr; }
        "#;
        assert!(found(Rule::GlobImport, src, FILE.in_blaze_edition()).is_empty());
    }
}
