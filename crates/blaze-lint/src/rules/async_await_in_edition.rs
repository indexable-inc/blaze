use blaze_own::{Alloc, cap::Vec};

use super::{Kind, Module, View};
use crate::engine::{Cand, K, Plan};
use crate::{Arg, LintError, Rule, Template, TestBits};

pub(crate) const RULE: Module = Module {
    rule: Rule::AsyncAwaitInEdition,
    template: Template::AsyncAwaitInEdition,
    name: "async-await-in-edition",
    lint: "async_await_in_edition",
    version: 1,
    exempt: TestBits::NONE,
    kinds: &[
        Kind {
            name: "async-fn",
            message: "declare suspension with `/ {suspend}` on a plain `fn` and use `.do` at suspension points.",
        },
        Kind {
            name: "async-block",
            message: "use a `machine` for resumable work or `Cx::scope` for scoped tasks. Use `wait_any` to wait for the first completion.",
        },
        Kind {
            name: "async-closure",
            message: "move the captures into a `machine` or spawn a task in `Cx::scope`. Declare `/ {suspend}` where the task suspends.",
        },
        Kind {
            name: "postfix-await",
            message: "use a request operand for `.do` and declare `/ {suspend}` on the enclosing function. Use `machine` for resumable work, `Cx::scope` for scoped tasks and `wait_any` for competing requests.",
        },
    ],
};

pub(super) fn check_at(
    view: &View<'_, '_>,
    cands: &mut Vec<Cand>,
    i: usize,
) -> Result<(), LintError> using alloc: Alloc<'_> {
    if !view.scope.blaze_edition {
        return Ok(());
    }
    let Some(tok) = view.tok(i) else { return Ok(()) };
    let (kind, range) = if view.is_ident(i, "await") {
        // In `x.0. 1. await` each field absorbs a dot. Trace the fields to
        // the explicit dot before the first index, keeping indices out of the span.
        let (receiver, start) = if tok.after_dot() && i >= 2 {
            (i - 2, i - 1)
        } else {
            let mut cursor = i;
            loop {
                if cursor < 3 {
                    return Ok(());
                }
                cursor -= 1;
                let Some(field) = view.tok(cursor) else { return Ok(()) };
                if field.k != K::Float || !view.str_at(cursor).ends_with('.') {
                    return Ok(());
                }
                if field.after_dot() {
                    break (cursor - 2, i);
                }
            }
        };
        if !matches!(view.kind(receiver), Some(K::Ident | K::Raw | K::Int | K::Float | K::Lit
            | K::P(b')' | b']' | b'}' | b'?' | b'>')))
        {
            return Ok(());
        }
        (3, view.span(start, i))
    } else if view.is_ident(i, "async") && !tok.after_dot() && !tok.after_colons() {
        // Removing async changes captures and return types. Only offer guidance.
        let body = super::after_capture_modifiers(view, i);
        if view.punct(body, b'{') {
            (1, view.span(i, body))
        } else if view.punct(body, b'|')
            && !view.pair(body, b'|', b'>')
            && !view.pair(body, b'|', b'=')
        {
            // The opening pipe identifies the header even when the parameter
            // list exceeds the bounded scan used to locate closure bodies.
            (2, view.span(i, body))
        } else {
            let Some(at) = super::modified_fn(view, i) else { return Ok(()) };
            (0, view.span(i, at))
        }
    } else {
        return Ok(());
    };
    if !view.safety_allowed(i, RULE.rule) {
        // Syntax alone cannot prove a request operand or the enclosing effect.
        cands.try_push(Cand { template: RULE.template, range, arg: Some(Arg::Int(kind)), plan: Plan::None })?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::rules::tests::{FILE, assert_fix, found};
    use crate::{Rule, Scope, TestBits};

    const R: Rule = Rule::AsyncAwaitInEdition;
    const BLAZE: Scope = FILE.in_blaze_edition();

    #[test]
    fn signatures_blocks_and_closures() {
        let src = r#"pub async fn f() { async { x.await }; async move { y.await }; }
            pub(crate) async unsafe fn g() { call(async move |a| a, async |b| b, async || c); }
            async extern "C" fn h() {}
            async unsafe extern "C" fn k() {}"#;
        assert!(found(R, src, FILE).is_empty());
        for scope in [BLAZE, Scope::file(TestBits::ATTR, false, false).in_blaze_edition()] {
            assert_eq!(found(R, src, scope), [
                ("async-fn", "async fn"),
                ("async-block", "async {"),
                ("postfix-await", ".await"),
                ("async-block", "async move {"),
                ("postfix-await", ".await"),
                ("async-fn", "async unsafe fn"),
                ("async-closure", "async move |"),
                ("async-closure", "async |"),
                ("async-closure", "async |"),
                ("async-fn", r#"async extern "C" fn"#),
                ("async-fn", r#"async unsafe extern "C" fn"#),
            ]);
        }
    }

    #[test]
    fn awaits_need_operand_and_effect_proof_before_editing() {
        for src in [
            "async fn f() { async move { tâche()?. /* α */ await.await }; async |x| x.await }",
            "fn f() { future.await }",
            "fn f() / {suspend} { future.await }",
        ] {
            assert_fix(R, src, src);
        }
        for term in ["request", "/ {suspend}", ".do", "machine", "Cx::scope", "wait_any"] {
            assert!(super::RULE.kinds.iter().any(|kind| kind.name == "postfix-await" && kind.message.contains(term)));
        }
    }

    #[test]
    fn async_modifiers_require_a_named_function() {
        let src = r#"async gen fn a() {} async spec fn b() {} async const fn c<T>() {}
            pub(crate) async unsafe fn d() {} async unsafe extern "C" fn e() {}"#;
        assert_eq!(found(R, src, BLAZE), [
            ("async-fn", "async gen fn"),
            ("async-fn", "async spec fn"),
            ("async-fn", "async const fn"),
            ("async-fn", "async unsafe fn"),
            ("async-fn", r#"async unsafe extern "C" fn"#),
        ]);
        for src in ["async move gen {}", "async unsafe fn()", "async const VALUE: u8 = 1;", "async foo fn f() {}"] {
            assert!(found(R, src, BLAZE).is_empty(), "{src}");
        }
    }

    #[test]
    fn async_generator_blocks_and_closures() {
        let src = "fn f() { async gen {}; async gen move {}; async gen || {}; async gen move || {}; }";
        assert_eq!(found(R, src, BLAZE), [
            ("async-block", "async gen {"),
            ("async-block", "async gen move {"),
            ("async-closure", "async gen |"),
            ("async-closure", "async gen move |"),
        ]);
        assert_fix(R, src, src);
    }

    #[test]
    fn async_closure_with_over_4096_parameter_tokens() {
        use core::fmt::Write;

        let mut src = blaze_own::FixedString::<32768>::new();
        assert!(src.write_str("fn f() { let c = async move |").is_ok());
        for i in 0..2049 {
            assert!(src.write_fmt(format_args!("p{i},")).is_ok());
        }
        assert!(src.write_str("| p0; }").is_ok());
        assert_eq!(found(R, src.as_str(), BLAZE), [("async-closure", "async move |")]);
    }

    #[test]
    fn async_closure_excludes_pipe_operators() {
        for src in ["async |> f", "async |= x"] {
            assert!(found(R, src, BLAZE).is_empty(), "{src}");
        }
    }

    #[test]
    fn async_fn_with_over_4096_generic_tokens() {
        use core::fmt::Write;

        let mut src = blaze_own::FixedString::<32768>::new();
        assert!(src.write_str("async fn f<").is_ok());
        for i in 0..2049 {
            assert!(src.write_fmt(format_args!("T{i},")).is_ok());
        }
        assert!(src.write_str(">() {}").is_ok());
        assert_eq!(found(R, src.as_str(), BLAZE), [("async-fn", "async fn")]);
    }

    #[test]
    fn async_names_distinguish_keywords_from_raw_identifiers() {
        for src in [
            "async fn fn() {}", "async fn _() {}", "async fn gen() {}",
            "async fn abstract() {}", "async fn self() {}", "async fn k#match() {}",
            "async fn r#crate() {}", "async fn r#self() {}", "async fn r#Self() {}",
            "async fn r#super() {}", "async fn r#_() {}",
        ] {
            assert!(found(R, src, BLAZE).is_empty(), "{src}");
        }
        for src in [
            "async fn r#match() {}", "async fn union() {}", "async fn tâche() {}",
            "async fn f<const quotient: usize>() {}",
        ] {
            assert_eq!(found(R, src, BLAZE), [("async-fn", "async fn")], "{src}");
        }
    }

    #[test]
    fn tuple_field_await_distinguishes_split_dots_from_floats() {
        let src = "fn f() { x.0. await; x.0./*comment*/await; x.0. 1. await; x.0.await; x.0.1.await; }";
        assert_eq!(found(R, src, BLAZE), [
            ("postfix-await", "await"),
            ("postfix-await", "await"),
            ("postfix-await", "await"),
            ("postfix-await", ".await"),
            ("postfix-await", ".await"),
        ]);
        assert_fix(R, src, src);
        for src in ["let x = 0.0;", "1.0 await", "0. await", "x.0.1 await", "x..0. await", "x.0. r#await"] {
            assert!(found(R, src, BLAZE).is_empty(), "{src}");
        }
    }

    #[test]
    fn negation_after_keywords_keeps_await_visible() {
        for src in [
            "fn f() { let _ = &mut !(future.await); }",
            "fn f() { return !(future.await); }",
            "fn f() { if !(future.await) {} }",
        ] {
            assert_eq!(found(R, src, BLAZE), [("postfix-await", ".await")], "{src}");
        }
        assert!(found(R, "fn f() { r#mut!(future.await); }", BLAZE).is_empty());
    }

    #[test]
    fn identifiers_quotes_and_local_suppression() {
        for src in [
            "fn async_fn_name() { async_foo(); x.awaited; x.await_something; x.r#await; r#async {} }",
            "fn f() { let c = '.'; /* async fn g() {} */ x..await; // x.await\n }",
            r##"fn f() { "async { x.await }"; r#"async move |x| x.await"#; }"##,
            "#[async(foo.await)] fn f() { quote! { async fn g() { x.await } } }",
            "#[allow(blaze::async_await_in_edition)] async fn f() { async move { x.await } }",
        ] {
            assert!(found(R, src, BLAZE).is_empty(), "{src}");
        }
    }
}
