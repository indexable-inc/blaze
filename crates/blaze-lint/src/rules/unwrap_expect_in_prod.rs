//! Fallible extraction methods that panic on one variant.

use super::{Kind, Module, View};
use crate::{Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::UnwrapExpectInProd,
    template: Template::UnwrapExpectInProd,
    name: "unwrap-expect-in-prod",
    lint: "unwrap_expect_in_prod",
    version: 14,
    exempt: TestBits::NONE,
    kinds: &[Kind {
        name: "unwrap-expect-in-prod",
        message: "`unwrap`, `expect`, `unwrap_err` and `expect_err` can panic. `blaze-2026.11` and later deny these calls even in tests. Propagate with `?`, match both variants or assert the expected variant.",
    }],
};

pub(super) fn is_call(view: &View<'_, '_>, i: usize) -> bool {
    if !matches!(view.path_ident(i), Some("unwrap" | "expect" | "unwrap_err" | "expect_err")) {
        return false;
    }
    // A bare pipe target is itself a call. Elsewhere require parentheses,
    // so taking Result::unwrap as a function value stays quiet.
    let owner = i.checked_sub(2).filter(|&at| view.colons(at))
        .and_then(|at| super::discarded_error::associated_owner(view, at))
        .filter(|&(at, _)| matches!(view.path_ident(at), Some("Option" | "Result")));
    let piped = owner.map_or_else(|| view.after_pipe(i), |(_, start)| super::scope_track::piped_path(view, start));
    (piped && !view.colons(i + 1) && super::macro_input_end(view, i + 1).is_none())
        || (view.punct(i + 1, b'(') && (owner.is_some() || view.tok(i).is_some_and(|t| t.after_dot())))
}

#[cfg(test)]
mod tests {
    use crate::Rule;
    use crate::rules::tests::{FILE, found};

    #[test]
    fn extraction_in_pipe_chains_and_match_arms() {
        let rule = Rule::UnwrapExpectInProd;
        let scope = FILE.in_blaze_edition();
        let text = "pub comptime fn f() -> type {
            x.match { Ok(r) => r |> map(f) |> unwrap(), Err(e) => e |> expect_err(msg) }
        } fn g() { r |> Option::unwrap; Result::unwrap_err(s); }";
        assert_eq!(found(rule, text, scope).len(), 4);
        assert_eq!(found(rule, "fn g() { r |> unwrap != 0; r |> unwrap!(); }", scope),
            [(rule.name(), "unwrap")]);
        let generic = "fn g() { r |> core::result::Result::<Vec<u8>, E>::unwrap; Option::<T>::expect(o, msg); }";
        assert_eq!(found(rule, generic, scope), [(rule.name(), "unwrap"), (rule.name(), "expect")]);
        let qualified = "fn g() { <Option<T>>::unwrap(o); <core::result::Result<Vec<T>, E>>::expect_err(r, msg);
            r |> <Result<T, E>>::unwrap_err; }";
        assert_eq!(found(rule, qualified, scope).len(), 3);
        let values = "fn g() { let f = <Option<T>>::unwrap; <Other<Result<T, E>>>::unwrap(o); }";
        assert!(found(rule, values, scope).is_empty());
        assert_eq!(found(rule, "fn g() { r |> ::core::result::Result::unwrap; }", scope),
            [(rule.name(), "unwrap")]);
        assert!(found(rule, text, FILE).is_empty());
        let safe = "fn f() { r.match { Ok(x) => x, Err(e) => report(e) };
            xs |> get(i) |> unwrap_or(0); let f = Result::unwrap; helper::expect(x); x |> unwrap::safe(); }";
        assert!(found(rule, safe, scope).is_empty());
    }

    #[test]
    fn denied_everywhere_in_blaze_edition_including_tests() {
        use crate::tests::fixture_text;
        use crate::{Scope, TestBits};

        let rule = Rule::UnwrapExpectInProd;
        assert_eq!(rule.exempt(), TestBits::NONE);
        let blaze_file = FILE.in_blaze_edition();
        let blaze_cfg_test = Scope::file(TestBits::CFG, false, false).in_blaze_edition();
        let rust_cfg_test = Scope::file(TestBits::CFG, false, false);
        let body = "fn t(i: usize) { let _ = u32::try_from(i).unwrap(); let _ = res.expect(\"ok\"); }";

        assert_eq!(found(rule, body, blaze_cfg_test), [(rule.name(), "unwrap"), (rule.name(), "expect")]);
        assert!(found(rule, body, rust_cfg_test).is_empty());
        for attr in ["#[test]", "#[blaze::test]", "#[cfg(test)]"] {
            let text = fixture_text(format_args!("{attr} {body}"));
            assert_eq!(found(rule, &text, blaze_file), [(rule.name(), "unwrap"), (rule.name(), "expect")], "{attr}");
            assert!(found(rule, &text, FILE).is_empty(), "{attr}");
        }
        let module = "#[cfg(test)] mod tests { #[test] fn t(i: usize) { let _ = u32::try_from(i).unwrap(); } }";
        assert_eq!(found(rule, module, blaze_file), [(rule.name(), "unwrap")]);
        assert!(found(rule, module, FILE).is_empty());
    }
}
