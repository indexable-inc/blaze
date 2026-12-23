//! Parser tests for compute & numeric syntax extensions (`#![blaze::compute]`,
//! `#![blaze::numeric]`, and `Extensions::BLAZE_2027`):
//! - pure parallel comprehensions (`for [i: M, j: N] { ... }`)
//! - algebraic reductions (`sum[k: K](...)`, `max[j: N](...)`, `min[...]`, `prod[...]`)
//! - multi-index tensor accesses (`a[i, k]`, `q[h, i, d]`)
//! - lexical numeric contracts (`with numeric(acc = f32, reassociate, fast_exp = ulp(2)) { ... }`)
//! - strict opt-in gating (`Extensions::NONE` preserves plain Rust verbatim)

use super::has_run;
use crate::{Edition, Extensions, LexedStr, StrStep, Tokens, TopEntryPoint};

fn parse_with_extensions(text: &str, extensions: Extensions) -> (Vec<String>, Vec<String>) {
    let edition = Edition::CURRENT;
    let lexed = LexedStr::new(edition, text);
    let input = lexed.to_input(edition);
    let tokens = Tokens::from(&input).with_extensions(extensions);
    let output = TopEntryPoint::SourceFile.parse(tokens);

    let mut tree = Vec::new();
    let mut errors = Vec::new();
    let mut len = 0usize;
    lexed.intersperse_trivia(&output, &mut |step| match step {
        StrStep::Token { kind, text } => {
            len += text.len();
            tree.push(format!("{kind:?} {text:?}"));
        }
        StrStep::Enter { kind } => {
            tree.push(format!("{kind:?}"));
        }
        StrStep::Exit => {}
        StrStep::Error { msg, pos } => {
            errors.push(format!("error {pos}: {msg}"));
        }
    });
    assert_eq!(len, text.len(), "didn't parse all text: {text}");
    for (token, msg) in lexed.errors() {
        let pos = lexed.text_start(token);
        errors.push(format!("lex error {pos}: {msg}"));
    }
    (tree, errors)
}

fn clean_with(text: &str, extensions: Extensions) -> Vec<String> {
    let (tree, errors) = parse_with_extensions(text, extensions);
    assert!(errors.is_empty(), "{text} under {extensions:?}: {errors:#?}\n{tree:#?}");
    tree
}

#[test]
fn parallel_comprehension_and_reduction_under_compute() {
    let matmul = "\
fn matmul<const M: usize, const N: usize, const K: usize>(
    a: &Tensor<f32, M, K>,
    b: &Tensor<f32, K, N>,
) -> Tensor<f32, M, N> {
    for [i: M, j: N] {
        sum[k: K](a[i, k] * b[k, j])
    }
}
";
    for ext in [Extensions::COMPUTE, Extensions::BLAZE_2027] {
        let tree = clean_with(matmul, ext);
        assert!(
            has_run(&tree, &["FOR_EXPR", "FOR_KW \"for\"", "WHITESPACE \" \"", "L_BRACK \"[\""]),
            "{ext:?}: {tree:#?}"
        );
        assert_eq!(tree.iter().filter(|it| *it == "FOR_EXPR").count(), 1, "{tree:#?}");
        assert_eq!(tree.iter().filter(|it| *it == "CALL_EXPR").count(), 1, "{tree:#?}");
        assert_eq!(tree.iter().filter(|it| *it == "ARG_LIST").count(), 1, "{tree:#?}");
        // One `INDEX_EXPR` for `sum[k: K]`, plus `a[i, k]` and `b[k, j]`.
        assert_eq!(tree.iter().filter(|it| *it == "INDEX_EXPR").count(), 3, "{tree:#?}");
    }

    for extra in [
        "fn f() { let _ = for [i: N] { a[i] + b[i] }; }",
        "fn f() { let _ = for [i: M, j: N,] { sum[k: K,](a[i, k] * b[k, j]) }; }",
        "fn f() { let _ = max[j: N](scores[j]); let _ = min[i: M, j: N](x[i, j]); let _ = prod[k: 0..K](v[k]); }",
        "fn f() { 'outer: for [i: M] { a[i] } }",
        "fn f() { let _ = sum[k: K](a[i, k] * b[k, j]) * scale; }",
    ] {
        clean_with(extra, Extensions::COMPUTE);
        clean_with(extra, Extensions::BLAZE_2027);
    }
}

#[test]
fn with_numeric_contract_under_numeric() {
    let contract = "\
fn dot(x: f32, y: f32) -> f32 {
    with numeric(acc = f32, reassociate, fast_exp = ulp(2)) {
        x + y
    }
}
";
    for ext in [Extensions::NUMERIC, Extensions::BLAZE_2027] {
        let tree = clean_with(contract, ext);
        assert_eq!(tree.iter().filter(|it| *it == "WITH_EXPR").count(), 1, "{ext:?}: {tree:#?}");
        assert_eq!(
            tree.iter().filter(|it| *it == "WITH_BINDING").count(),
            3,
            "{ext:?}: {tree:#?}"
        );
        assert!(
            has_run(
                &tree,
                &["WITH_EXPR", "WITH_KW \"with\"", "WHITESPACE \" \"", "NAME", "IDENT \"numeric\""]
            ),
            "{ext:?}: {tree:#?}"
        );
    }

    for extra in [
        "fn f() { with numeric(contract_fma, deterministic) { work(); } next(); }",
        "fn f() { with numeric() { 1.0 } }",
        "fn f() { with numeric(acc = f64, reassociate,) { 1.0 } }",
        "fn f() { let x = with numeric(acc = f32, reassociate) { a + b }; }",
        "fn f() { with(acc = f32, reassociate, fast_exp = ulp(2)) { work(); } }",
    ] {
        clean_with(extra, Extensions::NUMERIC);
        clean_with(extra, Extensions::BLAZE_2027);
    }
}

#[test]
fn flash_attention_under_blaze_2027() {
    let flash_attention = "\
#[blaze::schedule(tile(i = 64, j = 64), fuse(scores, weights))]
fn flash_attention<const H: usize, const N: usize, const D: usize>(
    q: &Tensor<f16, H, N, D>,
    k: &Tensor<f16, H, N, D>,
    v: &Tensor<f16, H, N, D>,
    scale: f32,
) -> Tensor<f16, H, N, D> {
    with numeric(acc = f32, reassociate, fast_exp = ulp(2)) {
        for [h: H, i: N] {
            let scores = for [j: N] {
                sum[d: D](q[h, i, d] * k[h, j, d]) * scale
            };
            let m = max[j: N](scores[j]);
            let weights = for [j: N] {
                (scores[j] - m).exp()
            };
            let denom = sum[j: N](weights[j]);
            for [d: D] {
                sum[j: N](weights[j] * v[h, j, d]) / denom
            }
        }
    }
}
";
    for ext in [Extensions::BLAZE_2027, Extensions::COMPUTE.with(Extensions::NUMERIC)] {
        let tree = clean_with(flash_attention, ext);
        assert_eq!(tree.iter().filter(|it| *it == "WITH_EXPR").count(), 1, "{tree:#?}");
        assert_eq!(tree.iter().filter(|it| *it == "WITH_BINDING").count(), 3, "{tree:#?}");
        assert_eq!(tree.iter().filter(|it| *it == "FOR_EXPR").count(), 4, "{tree:#?}");
        // `ulp(2)` + 4 reductions (`sum[d: D]`, `max[j: N]`, `sum[j: N]`, `sum[j: N]`)
        assert_eq!(tree.iter().filter(|it| *it == "CALL_EXPR").count(), 5, "{tree:#?}");
    }
}

#[test]
fn plain_rust_unchanged_and_extensions_strictly_gated() {
    // Plain Rust constructs parse identically with 0 errors under both `NONE` and `BLAZE_2027`.
    for plain in [
        "fn f() { for [a, b] in pairs {} }",
        "fn f() { for [Foo::A, b] in pairs {} }",
        "fn f() { let x = arr[k]; let y = sum[i]; let z = arr[Foo::IDX]; }",
        "fn f() { with_fn(); with(1); }",
    ] {
        let none_tree = clean_with(plain, Extensions::NONE);
        let blaze_tree = clean_with(plain, Extensions::BLAZE_2027);
        assert_eq!(none_tree, blaze_tree, "plain Rust tree changed for: {plain}");
    }

    // Compute and numeric syntax MUST be rejected when their extensions are OFF (`Extensions::NONE`).
    for gated in [
        "fn f() { for [i: N] { a[i] } }",
        "fn f() { for [i: M, j: N] { sum[k: K](a[i, k] * b[k, j]) } }",
        "fn f() { let _ = sum[k: K](x[k]); }",
        "fn f() { let _ = a[i, k]; }",
        "fn f() { with numeric(acc = f32, reassociate, fast_exp = ulp(2)) { x + y } }",
    ] {
        let (_, errors) = parse_with_extensions(gated, Extensions::NONE);
        assert!(!errors.is_empty(), "expected syntax error under Extensions::NONE for: {gated}");
    }

    // Cross-gating: `COMPUTE` alone rejects `with numeric`, and `NUMERIC` alone rejects `for [i: N]` / `sum[k: K]`.
    let (_, numeric_err_under_compute) = parse_with_extensions(
        "fn f() { with numeric(acc = f32, reassociate) { x } }",
        Extensions::COMPUTE,
    );
    assert!(
        !numeric_err_under_compute.is_empty(),
        "with numeric(...) must be gated on Extensions::NUMERIC"
    );

    let (_, compute_err_under_numeric) =
        parse_with_extensions("fn f() { for [i: N] { sum[k: K](a[i, k]) } }", Extensions::NUMERIC);
    assert!(
        !compute_err_under_numeric.is_empty(),
        "for [i: N] / sum[k: K] must be gated on Extensions::COMPUTE"
    );
}

#[test]
fn autodiff_and_stencil_comprehensions_under_compute() {
    let autodiff_and_stencil = "\
fn ocean_step<const W: usize, const H: usize>(
    h: &Tensor<f32, H, W>,
    p: Params,
    t: f32,
) -> Tensor<f32, H, W> {
    let dp = grad[p](storm_ocean(p, t));
    let dxy = grad[x, y](loss(x, y));
    let dtyped = grad[p: Params](storm_ocean(p, t));
    let pull = vjp[x](loss);
    let pull2 = vjp[x, y](loss);
    let push = jvp[x](f(x));
    let push2 = jvp[x, y](f(x, y));
    let smoothed = stencil [x: 64, z: 128] {
        (h[x - 1, z] + h[x + 1, z] + h[x, z - 1] + h[x, z + 1]) * 0.25
    };
    stencil [x: W, z: H] {
        smoothed[x, z] + dp[x, z]
    }
}
";
    for ext in [Extensions::COMPUTE, Extensions::BLAZE_2027] {
        let tree = clean_with(autodiff_and_stencil, ext);
        assert_eq!(tree.iter().filter(|it| *it == "FOR_EXPR").count(), 2, "{ext:?}: {tree:#?}");
        assert!(
            has_run(
                &tree,
                &[
                    "FOR_EXPR",
                    "INDEX_EXPR",
                    "PATH_EXPR",
                    "PATH",
                    "PATH_SEGMENT",
                    "NAME_REF",
                    "IDENT \"stencil\""
                ]
            ),
            "{ext:?}: {tree:#?}"
        );
        assert!(
            has_run(&tree, &["IDENT \"grad\"", "L_BRACK \"[\""]),
            "{ext:?}: {tree:#?}"
        );
        assert!(
            has_run(&tree, &["IDENT \"vjp\"", "L_BRACK \"[\""]),
            "{ext:?}: {tree:#?}"
        );
        assert!(
            has_run(&tree, &["IDENT \"jvp\"", "L_BRACK \"[\""]),
            "{ext:?}: {tree:#?}"
        );
    }

    // Additional forms: statement-position stencil without semicolon, trailing commas, nested
    // autodiff, and field-indexed multi-index reads inside stencil bodies.
    for extra in [
        "fn f() { stencil [x: 64, z: 128] { h[x, z] } next(); }",
        "fn f() { let _ = stencil [x: 64, z: 128,] { state.h[x - 1, z] + state.h[x + 1, z] }; }",
        "fn f() { let _ = grad[x](grad[y](f(x, y))); }",
        "fn f() { let _ = vjp[x](loss)(cotangent); let _ = jvp[x](f(x), tangent); }",
        "fn f() { let _ = grad[x, y,](storm_ocean(x, y)); }",
    ] {
        clean_with(extra, Extensions::COMPUTE);
        clean_with(extra, Extensions::BLAZE_2027);
    }

    // Strict gating: multi-var autodiff, typed autodiff binders, and stencil comprehensions
    // MUST be rejected when `Extensions::COMPUTE` is OFF (`Extensions::NONE` or `NUMERIC` only).
    for gated in [
        "fn f() { let _ = grad[x, y](storm_ocean(x, y)); }",
        "fn f() { let _ = grad[p: Params](storm_ocean(p, t)); }",
        "fn f() { let _ = vjp[x, y](loss); }",
        "fn f() { let _ = vjp[x: Tensor](loss); }",
        "fn f() { let _ = jvp[x, y](f(x, y)); }",
        "fn f() { let _ = jvp[x: Tensor](f(x)); }",
        "fn f() { let _ = stencil [x: 64, z: 128] { h[x, z] }; }",
        "fn f() { stencil [x: W, z: H] { h[x - 1, z] + h[x + 1, z] } }",
    ] {
        let (_, none_errs) = parse_with_extensions(gated, Extensions::NONE);
        assert!(!none_errs.is_empty(), "expected syntax error under Extensions::NONE for: {gated}");
        let (_, numeric_errs) = parse_with_extensions(gated, Extensions::NUMERIC);
        assert!(
            !numeric_errs.is_empty(),
            "expected syntax error under Extensions::NUMERIC for: {gated}"
        );
    }

    // Plain Rust single-index call expressions (`arr[i](arg)`) remain byte-for-byte identical
    // under both `Extensions::NONE` and `Extensions::BLAZE_2027` (Rule 4: superset-of-rust).
    for plain in [
        "fn f() { let _ = grad[p](storm_ocean(p, t)); }",
        "fn f() { let _ = vjp[x](loss); }",
        "fn f() { let _ = jvp[x](f(x)); }",
    ] {
        let none_tree = clean_with(plain, Extensions::NONE);
        let blaze_tree = clean_with(plain, Extensions::BLAZE_2027);
        assert_eq!(none_tree, blaze_tree, "plain Rust tree changed for: {plain}");
    }
}

#[test]
fn with_assignment_calls_require_a_following_block_to_be_bindings() {
    for ext in [Extensions::NONE, Extensions::BLAZE_2027] {
        let tree = clean_with(
            "fn f() { with(x = 1); with(a = with(b = 1)); with(c = with(d = 1)) { work(); } }",
            ext,
        );
        assert_eq!(tree.iter().filter(|it| *it == "CALL_EXPR").count(), 5, "{tree:?}");
        assert_eq!(tree.iter().filter(|it| *it == "WITH_EXPR").count(), 1, "{tree:?}");
    }
}
