use blaze_own::Alloc;

use crate::{
    AlgebraPlant, ConstExpr, ConstGraph, CostModel, DERIV_RULES, ExprGraph, ExprId, Interval,
    NewtonOpts, Op, PatNode, Poly, PolyPlant, Rat, RewriteMode, RewriteRule,
    STANDARD_REWRITE_RULES, SimplifyOpts, Solution, SymScope, active_vars, diff,
    diff::diff_with_plant, emit_rust_fn, emit_rust_multi_fn, eval_dual, eval_interval, eval_newton,
    export_lean_theorems, expr_cost, expr_cost_with, expr_to_poly, format_expr, grad, grad_reverse,
    grad_reverse_with_plant, hessian, hvp, jacobian, jvp, newton_step, poly_to_expr,
    poly::PolyError, prune_branches, simplify, simplify_poly_expr, simplify_with, simplify_with_rules, solve_for,
    solve_linear_system, standard_rewrite_rules, taylor,
};

fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

#[track_caller]
fn test_value<T, E: core::fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(cause) => panic!("unexpected algebra error: {cause:?}"),
    }
}

fn oracle_value<T, E: core::fmt::Debug>(operation: &str, result: Result<T, E>) -> Result<T, blaze_sim::Broke> {
    result.map_err(|cause| {
        let message = blaze_own::text::format(heap(), format_args!("{operation} failed with {cause:?}"));
        blaze_sim::Broke::oracle(message.as_str())
    })
}

fn close(a: f64, b: f64, tol: f64) -> bool {
    if !a.is_finite() || !b.is_finite() {
        return a == b;
    }
    let scale = 1.0_f64.max(blaze_math::abs(a)).max(blaze_math::abs(b));
    blaze_math::abs(a - b) <= tol * scale
}

#[test]
fn rational_order_compares_values_without_cross_product_overflow() {
    let half = test_value(Rat::new(1, 2));
    let third = test_value(Rat::new(1, 3));
    assert!(third < half);
    assert!(test_value(half.checked_neg()) < test_value(third.checked_neg()));
    assert!(Rat::NEG_ONE < Rat::ZERO);
    assert!(Rat::ZERO < third);
    let smaller = test_value(Rat::new(i128::MAX - 2, i128::MAX - 1));
    let larger = test_value(Rat::new(i128::MAX - 1, i128::MAX));
    assert!(smaller < larger);
    assert_eq!(larger.cmp(&larger), core::cmp::Ordering::Equal);
}

#[test]
fn rational_lifting_preserves_zero_sign_and_monic_cancels_before_division() {
    assert_eq!(Rat::from_f64_exact(-0.0), None);
    assert_eq!(Rat::from_f64_exact(0.0), Some(Rat::ZERO));
    for (num, den) in [(2_000_003, 2), (-514_229, 832_040), (1, 1_000_000)] {
        let r = test_value(Rat::new(num, den));
        assert_eq!(Rat::from_f64_exact(r.to_f64()), Some(r));
    }
    assert_eq!(Rat::from_f64_exact(1.0 / 1_000_001.0), None);
    let tiny = test_value(Rat::new(-1, i128::MIN));
    assert_eq!(Rat::ONE.checked_div(tiny), Err(PolyError::Overflow));
    let p = Poly::constant_in(tiny, heap());
    assert_eq!(test_value(p.monic()).as_const(), Some(Rat::ONE));
}

#[test]
fn formatted_power_keeps_negative_and_nested_bases_grouped() {
    let mut g = ExprGraph::new_in(heap());
    let (_, x) = g.var("x");
    let neg = g.lit(-2.0);
    let inner = g.pow(neg, x);
    let outer = g.pow(inner, x);
    assert_eq!(test_value(format_expr(&g, outer)).as_str(), "((-2)^x)^x");
}

#[test]
fn computed_nan_roots_match_folded_bits_and_preserve_signed_zero() {
    let mut g = ExprGraph::new_in(heap());
    let (vx, x) = g.var("x");
    let neg = g.neg(x);
    let mut cg = ConstGraph::<8>::new();
    let cx = cg.var(0);
    let cneg = cg.neg(cx);
    for bits in [0x7ff0_0000_0000_0001, 0xfff8_0000_0000_1234, 0, (-0.0_f64).to_bits()] {
        let v = f64::from_bits(bits);
        let folded = g.lit(-v);
        let expected = if v.is_nan() { 0x7ff8_0000_0000_0000 } else { (-v).to_bits() };
        assert_eq!(test_value(g.eval(folded, &[])).to_bits(), expected);
        assert_eq!(test_value(g.eval(neg, &[v])).to_bits(), expected);
        assert_eq!(test_value(eval_dual(&g, neg, &[v], vx)).val.to_bits(), expected);
        assert_eq!(cg.eval_const(cneg, &[v]).to_bits(), expected);
        assert_eq!(cg.eval(cneg, &[v]).to_bits(), expected);
    }
    let code = test_value(emit_rust_multi_fn(&g, "pair", &[x, neg]));
    assert_eq!(code.as_str().matches(".is_nan()").count(), 2);
}

#[test]
fn power_and_reciprocal_pruning_preserve_both_zero_signs() {
    let mut g = ExprGraph::new_in(heap());
    let (_, x) = g.var("x");
    let one = g.lit(1.0);
    let bounds = [test_value(Interval::new(-2.0, 1.0))];
    for exponent in [3.0, 4.0] {
        let k = g.lit(exponent);
        let power = g.pow(x, k);
        let reciprocal = g.div(one, power);
        let branch = g.select(reciprocal, x, one);
        let pruned = test_value(prune_branches(&mut g, branch, &bounds));
        let iv = test_value(eval_interval(&g, power, &bounds));
        with alloc = heap() {
            let all = test_value(crate::eval_intervals(&g, power, &bounds));
            assert_eq!(all.get(crate::u32_to_usize(power.0)), Some(&Some(iv)));
        }
        assert_eq!(test_value(eval_interval(&g, reciprocal, &bounds)), Interval::ENTIRE);
        for v in [-2.0, -0.0, 0.0, 1.0] {
            let expected = if exponent == 3.0 { v * v * v } else { v * v * v * v };
            assert!(iv.contains(expected));
            let result = if 1.0 / expected > 0.0 { v } else { 1.0 };
            assert_eq!(test_value(g.eval(pruned, &[v])).to_bits(), result.to_bits());
        }
    }
}

#[test]
fn zero_numerators_preserve_ieee_division() {
    let mut g = ExprGraph::new_in(heap());
    let (_, x) = g.var("x");
    let z = g.lit(0.0);
    let indeterminate = g.div(z, z);
    assert!(test_value(g.eval(indeterminate, &[])).is_nan());
    assert_eq!(indeterminate, g.lit(f64::from_bits(0xfff8_0000_0000_1234)));
    let quotient = g.div(z, x);
    let opts = SimplifyOpts { mode: RewriteMode::IeeeExact, ..SimplifyOpts::default() };
    let (out, _) = test_value(simplify_with(&mut g, quotient, opts));
    assert!(test_value(g.eval(out, &[0.0])).is_nan());
    assert_eq!(test_value(g.eval(out, &[-1.0])).to_bits(), (-0.0_f64).to_bits());

    let nz = g.lit(-0.0);
    let one = g.lit(1.0);
    let minus_one = g.lit(-1.0);
    let reciprocal = g.div(one, nz);
    assert_eq!(test_value(g.eval(reciprocal, &[])), f64::NEG_INFINITY);
    assert_eq!(g.div(z, minus_one), nz);
    let difference = g.sub(x, nz);
    assert_eq!(test_value(g.eval(difference, &[-0.0])).to_bits(), 0);
    let signed = g.select(x, nz, z);
    let (out, _) = test_value(simplify_with(&mut g, signed, opts));
    assert_eq!(test_value(g.eval(out, &[1.0])).to_bits(), (-0.0_f64).to_bits());
    assert_eq!(test_value(g.eval(out, &[-1.0])).to_bits(), 0);

    let mut cg = ConstGraph::<16>::new();
    let z = cg.lit(0.0);
    let nz = cg.lit(-0.0);
    let one = cg.lit(1.0);
    let minus_one = cg.lit(-1.0);
    let reciprocal = cg.div(one, nz);
    assert_eq!(cg.eval_const(reciprocal, &[]), f64::NEG_INFINITY);
    assert_eq!(cg.div(z, minus_one), nz);
}

#[test]
fn rational_reduction_precedes_sign_conversion() {
    assert_eq!(Rat::from_f64_exact(-9_223_372_036_854_775_808.0), Some(Rat::from_i64(i64::MIN)));
    assert_eq!(Rat::from_f64_exact(9_223_372_036_854_775_808.0), None);
    assert_eq!(test_value(Rat::new(i128::MIN, 1)).num(), i128::MIN);
    assert_eq!(test_value(Rat::new(i128::MIN, -2)).num(), 1_i128 << 126);
    assert!(Rat::new(i128::MIN, -1).is_err());
    let min = test_value(Rat::new(i128::MIN, 1));
    assert_eq!(min.checked_sub(min), Ok(Rat::ZERO));
    assert_eq!(test_value(Rat::NEG_ONE.checked_sub(min)).num(), i128::MAX);
    assert!(Rat::ZERO.checked_sub(min).is_err());
    let p = Poly::constant_in(min, heap());
    assert!(test_value(p.sub(&p)).is_zero());
}

#[test]
fn rational_unsigned_cancellation_at_signed_limit() {
    let min = test_value(Rat::new(i128::MIN, 1));
    let inverse = test_value(Rat::new(1, i128::MIN));
    assert_eq!(min.checked_div(min), Ok(Rat::ONE));
    assert_eq!(min.checked_mul(inverse), Ok(Rat::ONE));
    assert_eq!(Rat::ZERO.checked_div(inverse), Ok(Rat::ZERO));
    assert_eq!(Rat::ONE.checked_div(inverse), Ok(min));
    assert_eq!(inverse.checked_sub(inverse), Ok(Rat::ZERO));
    assert_eq!(inverse.checked_add(inverse), Rat::new(2, i128::MIN));
    let almost_one = test_value(Rat::new(-i128::MAX, i128::MIN));
    assert_eq!(Rat::ONE.checked_add(inverse), Ok(almost_one));
    assert_eq!(almost_one.checked_sub(Rat::ONE), Ok(inverse));
    let half_max = test_value(Rat::new(i128::MAX, 2));
    assert_eq!(half_max.checked_add(half_max), Rat::new(i128::MAX, 1));
    assert_eq!(min.checked_div(Rat::NEG_ONE), Err(PolyError::Overflow));
    assert_eq!(min.checked_mul(Rat::from_i64(2)), Err(PolyError::Overflow));
    assert_eq!(inverse.checked_div(Rat::ZERO), Err(PolyError::DivisionByZero));
}

/// True compile-time symbolic differentiation + compile-time evaluation in `const`!
const COMPTIME_DERIV: (ConstGraph<64>, ConstExpr) = {
    let mut g = ConstGraph::new();
    let x = g.var(0);
    // f(x) = x^3 + 2*x - 5  =>  f'(x) = 3*x^2 + 2
    let x3 = g.pow_int(x, 3);
    let c2 = g.lit(2.0);
    let two_x = g.mul(c2, x);
    let sum = g.add(x3, two_x);
    let c5 = g.lit(5.0);
    let f = g.sub(sum, c5);
    let df = g.diff(f, 0);
    (g, df)
};
const COMPTIME_VAL_AT_3: f64 = COMPTIME_DERIV.0.eval_const(COMPTIME_DERIV.1, &[3.0]);

#[test]
fn comptime_const_symbolic_diff_evaluates_at_compile_time() {
    // f'(3) = 3 * 9 + 2 = 29.0 — computed by rustc/blaze at compile time!
    assert_eq!(COMPTIME_VAL_AT_3, 29.0);
    // Also verify transcendental comptime differentiation (d/dx sin(x^2) = 2x cos(x^2)):
    const SIN_DERIV: (ConstGraph<64>, ConstExpr) = {
        let mut g = ConstGraph::new();
        let x = g.var(0);
        let x2 = g.mul(x, x);
        let f = g.sin(x2);
        let df = g.diff(f, 0);
        (g, df)
    };
    let x = 1.3;
    let expected = 2.0 * x * blaze_math::cos(x * x);
    let actual = SIN_DERIV.0.eval(SIN_DERIV.1, &[x]);
    assert!(close(actual, expected, 1e-12), "actual={actual}, expected={expected}");
}

#[test]
fn inactive_derivatives_skip_undefined_factors() {
    const DERIV: f64 = {
        let mut g = ConstGraph::<16>::new();
        let x = g.var(0);
        let y = g.var(1);
        let sine = g.sin(y);
        let sum = g.add(x, sine);
        let dx = g.diff(sum, 0);
        g.eval_const(dx, &[1.0, 0.0])
    };
    assert_eq!(DERIV, 1.0);

    let s = SymScope::new_in(heap());
    let (vx, x) = s.var("x");
    let (vy, y) = s.var("y");
    let f = x.pow(y.sin() + s.lit(2.0)).id();
    let dir = [s.lit(1.0).id(), s.lit(0.0).id()];
    let mut g = s.into_graph();
    let dx = test_value(diff(&mut g, f, vx));
    let tangent = test_value(jvp(&mut g, f, &[vx, vy], &dir));
    for derivative in [dx, tangent] {
        assert_eq!(test_value(g.eval(derivative, &[-2.0, 0.0])), -4.0);
    }
}

#[test]
fn symbolic_diff_matches_dual_oracle_and_catches_planted_bugs() {
    let s = SymScope::new_in(heap());
    let (vx, x) = s.var("x");
    let (vy, y) = s.var("y");
    // f(x, y) = sin(x * y) / (1 + x^2) + exp(x - y) + ln(x + 2) + sqrt(y + 3) + tanh(x)
    let f = (x * y).sin() / (s.lit(1.0) + x * x)
        + (x - y).exp()
        + (x + s.lit(2.0)).ln()
        + (y + s.lit(3.0)).sqrt()
        + x.tanh();
    let f_id = f.id();
    let mut g = s.into_graph();

    let df_dx = test_value(diff(&mut g, f_id, vx));
    let df_dx_simp = test_value(simplify(&mut g, df_dx));
    let df_dy = test_value(diff(&mut g, f_id, vy));
    let df_dy_simp = test_value(simplify(&mut g, df_dy));

    for &(xv, yv) in &[(0.5, 1.2), (1.7, -0.4), (-0.8, 2.1), (2.3, 0.9)] {
        let env = [xv, yv];
        let oracle_x = test_value(eval_dual(&g, f_id, &env, vx));
        let sym_x = test_value(g.eval(df_dx, &env));
        let simp_x = test_value(g.eval(df_dx_simp, &env));
        assert!(close(sym_x, oracle_x.deriv, 1e-11), "sym_x={sym_x} vs dual={}", oracle_x.deriv);
        assert!(close(simp_x, oracle_x.deriv, 1e-11), "simp_x={simp_x} vs dual={}", oracle_x.deriv);

        let oracle_y = test_value(eval_dual(&g, f_id, &env, vy));
        let sym_y = test_value(g.eval(df_dy, &env));
        let simp_y = test_value(g.eval(df_dy_simp, &env));
        assert!(close(sym_y, oracle_y.deriv, 1e-11), "sym_y={sym_y} vs dual={}", oracle_y.deriv);
        assert!(close(simp_y, oracle_y.deriv, 1e-11), "simp_y={simp_y} vs dual={}", oracle_y.deriv);
    }

    // Planted-bug oracle controls (rule 43 `dst-not-review`): both planted bugs MUST be caught!
    for plant in [AlgebraPlant::WrongSinDeriv, AlgebraPlant::WrongQuotientSign] {
        let buggy = test_value(diff_with_plant(&mut g, f_id, vx, plant));
        let env = [0.7, 1.1];
        let oracle = test_value(eval_dual(&g, f_id, &env, vx));
        let got = test_value(g.eval(buggy, &env));
        assert!(
            !close(got, oracle.deriv, 1e-6),
            "oracle failed to catch planted bug {plant:?}: got={got}, oracle={}",
            oracle.deriv
        );
    }
}

#[test]
fn blaze_sim_property_random_exprs_match_dual_oracle_and_egraph_preserves_value() {
    let config = blaze_sim::Config { first: 2026_1122, ..blaze_sim::Config::cases(64) };
    blaze_sim::check(config, |t| {
        let mut g = ExprGraph::new_in(heap());
        let (vx, ex) = g.var("x");
        let (vy, ey) = g.var("y");
        let mut pool: [ExprId; 12] = [ex; 12];
        pool[0] = ex;
        pool[1] = ey;
        pool[2] = g.lit(2.0);
        pool[3] = g.lit(3.0);
        let mut count = 4usize;

        let depth = t.range(2..7, "steps");
        for _ in 0..depth {
            let kind = t.range(0..11, "op");
            let ia = t.index(count, "a");
            let ib = t.index(count, "b");
            let a = pool[ia];
            let b = pool[ib];
            let next = match kind {
                0 => g.add(a, b),
                1 => g.sub(a, b),
                2 => g.mul(a, b),
                3 => {
                    // Safe positive denominator: 1 + b^2
                    let one = g.lit(1.0);
                    let b2 = g.mul(b, b);
                    let den = g.add(one, b2);
                    g.div(a, den)
                }
                4 => g.sin(a),
                5 => g.cos(a),
                6 => g.tanh(a),
                7 => {
                    // Safe positive argument for ln/sqrt: 1 + a^2
                    let one = g.lit(1.0);
                    let a2 = g.mul(a, a);
                    let pos = g.add(one, a2);
                    g.ln(pos)
                }
                8 => {
                    let one = g.lit(1.0);
                    let a2 = g.mul(a, a);
                    let pos = g.add(one, a2);
                    g.sqrt(pos)
                }
                9 => {
                    let c = g.lit(0.5);
                    let ta = g.tanh(a);
                    let scaled = g.mul(c, ta);
                    g.exp(scaled)
                }
                _ => g.neg(a),
            };
            if count < pool.len() {
                pool[count] = next;
                count += 1;
            } else {
                pool[count - 1] = next;
            }
        }
        let root = pool[count - 1];
        let env = [0.63, -0.41];

        let df = oracle_value("diff", diff(&mut g, root, vx))?;
        let simp = oracle_value("simplify", simplify(&mut g, df))?;
        with alloc = heap() {
            let rev = oracle_value("grad_reverse", grad_reverse(&mut g, root, &[vx, vy]))?;

            let dual_x = oracle_value("dual x", eval_dual(&g, root, &env, vx))?;
            let dual_y = oracle_value("dual y", eval_dual(&g, root, &env, vy))?;
            let sym_v = oracle_value("eval df", g.eval(df, &env))?;
            let simp_v = oracle_value("eval simp", g.eval(simp, &env))?;
            let rev_x = oracle_value("eval rev_x", g.eval(rev[0], &env))?;
            let rev_y = oracle_value("eval rev_y", g.eval(rev[1], &env))?;

            if dual_x.deriv.is_finite() {
                if !close(sym_v, dual_x.deriv, 1e-8) {
                    return Err(blaze_sim::Broke::Oracle("symbolic diff != dual tangent".into()));
                }
                if !close(simp_v, dual_x.deriv, 1e-8) {
                    return Err(blaze_sim::Broke::Oracle("e-graph simplified diff != dual tangent".into()));
                }
                if !close(rev_x, dual_x.deriv, 1e-8) {
                    return Err(blaze_sim::Broke::Oracle("reverse-mode symbolic dx != dual tangent".into()));
                }
                let c_before = expr_cost(&g, df).unwrap_or(u32::MAX);
                let c_after = expr_cost(&g, simp).unwrap_or(u32::MAX);
                if c_after > c_before {
                    return Err(blaze_sim::Broke::Oracle("e-graph increased cost".into()));
                }
            }
            if dual_y.deriv.is_finite() && !close(rev_y, dual_y.deriv, 1e-8) {
                return Err(blaze_sim::Broke::Oracle("reverse-mode symbolic dy != dual tangent".into()));
            }
            Ok(())
        }
    });
}

#[test]
fn egraph_simplifies_trig_log_and_factoring_identities() {
    let s = SymScope::new_in(heap());
    let (_, x) = s.var("x");
    let (_, a) = s.var("a");
    let (_, b) = s.var("b");
    let (_, c) = s.var("c");

    // 1. sin(x)^2 + cos(x)^2 -> 1
    let trig = x.sin().powf(2.0) + x.cos().powf(2.0);
    // 2. ln(exp(x)) -> x
    let logexp = x.exp().ln();
    // 3. a * b + a * c -> a * (b + c)
    let factored = a * b + a * c;
    let (trig_id, logexp_id, fac_id, x_id) = (trig.id(), logexp.id(), factored.id(), x.id());
    let mut g = s.into_graph();

    let trig_s = test_value(simplify(&mut g, trig_id));
    assert_eq!(test_value(g.node(trig_s)).as_const(), Some(1.0));

    let logexp_s = test_value(simplify(&mut g, logexp_id));
    assert_eq!(logexp_s, x_id);

    let fac_before = test_value(expr_cost(&g, fac_id));
    let fac_s = test_value(simplify(&mut g, fac_id));
    let fac_after = test_value(expr_cost(&g, fac_s));
    assert!(fac_after < fac_before, "expected factoring to lower cost: {fac_before} -> {fac_after}");
    let env = [0.0, 2.5, 3.0, 4.0];
    assert!(close(test_value(g.eval(fac_id, &env)), test_value(g.eval(fac_s, &env)), 1e-12));
}

#[test]
fn solver_accepts_small_coefficients_and_rejects_lost_roots() {
    let mut g = ExprGraph::new_in(heap());
    let (vx, x) = g.var("x");
    let square = g.mul(x, x);
    let lhs = g.add(square, x);
    let rhs = g.lit(1e-8);
    let Solution::Two(a, b) = test_value(solve_for(&mut g, lhs, rhs, vx)) else {
        panic!("expected two roots for x² + x = 1e-8");
    };
    assert_ne!(a, b);
    for root in [a, b] {
        let value = test_value(g.eval(root, &[]));
        assert!(close(test_value(g.eval(lhs, &[value])), 1e-8, 1e-15));
    }

    let half = g.lit(0.5);
    let power = g.pow(x, half);
    let tiny = g.lit(1e-200);
    assert_eq!(test_value(solve_for(&mut g, power, tiny, vx)), Solution::Unsupported);
    let large = g.lit(1e20);
    let sum = g.add(x, large);
    let one = g.lit(1.0);
    assert_eq!(test_value(solve_for(&mut g, sum, one, vx)), Solution::Unsupported);
}

#[test]
fn symbolic_solver_solves_linear_quadratic_and_transcendental_equations() {
    let s = SymScope::new_in(heap());
    let (vx, x) = s.var("x");
    let (_, a) = s.var("a");
    let (_, b) = s.var("b");
    let (_, y) = s.var("y");

    // 1. Linear: a * x + b = y  =>  x = (y - b) / a
    let lin_lhs = a * x + b;
    // 2. Quadratic: x^2 - 5x + 6 = 0  =>  x = 3, x = 2
    let quad_lhs = x.powf(2.0) - s.lit(5.0) * x + s.lit(6.0);
    let zero = s.lit(0.0);
    // 3. Transcendental: exp(2*x + 1) = y  =>  x = (ln(y) - 1) / 2
    let exp_lhs = (s.lit(2.0) * x + s.lit(1.0)).exp();

    let (lin_l, quad_l, z_id, exp_l, y_id) = (lin_lhs.id(), quad_lhs.id(), zero.id(), exp_lhs.id(), y.id());
    let mut g = s.into_graph();

    let Solution::Exact(lin_sol) = test_value(solve_for(&mut g, lin_l, y_id, vx)) else {
        panic!("expected exact linear solution");
    };
    let env = [0.0, 4.0, 3.0, 19.0]; // a=4, b=3, y=19 -> x=4
    assert!(close(test_value(g.eval(lin_sol, &env)), 4.0, 1e-12));

    let Solution::Two(r1, r2) = test_value(solve_for(&mut g, quad_l, z_id, vx)) else {
        panic!("expected two quadratic roots");
    };
    let v1 = test_value(g.eval(r1, &env));
    let v2 = test_value(g.eval(r2, &env));
    let (lo, hi) = if v1 < v2 { (v1, v2) } else { (v2, v1) };
    assert!(close(lo, 2.0, 1e-12) && close(hi, 3.0, 1e-12), "roots=({v1}, {v2})");

    let Solution::Exact(exp_sol) = test_value(solve_for(&mut g, exp_l, y_id, vx)) else {
        panic!("expected exact transcendental solution");
    };
    let x_sol = test_value(g.eval(exp_sol, &[0.0, 0.0, 0.0, 20.0]));
    let check_lhs = test_value(g.eval(exp_l, &[x_sol, 0.0, 0.0, 20.0]));
    assert!(close(check_lhs, 20.0, 1e-11), "exp(2*x+1)={check_lhs} != 20.0");
}

#[test]
fn grad_hessian_taylor_and_rust_ssa_emitter() {
    let s = SymScope::new_in(heap());
    let (vx, x) = s.var("x");
    let (vy, y) = s.var("y");
    let f = x * x * y + y.sin();
    let f_id = f.id();
    let sin_x = x.sin().id();
    let mut g = s.into_graph();

    with alloc = heap() {
        let gr = test_value(grad(&mut g, f_id, &[vx, vy]));
        let h = test_value(hessian(&mut g, f_id, &[vx, vy]));
        assert_eq!(gr.len(), 2);
        assert_eq!(h.len(), 4);
        // H_00 = d²f/dx² = 2y; H_01 = H_10 = 2x
        let env = [3.0, 5.0];
        assert!(close(test_value(g.eval(h[0], &env)), 10.0, 1e-12));
        assert!(close(test_value(g.eval(h[1], &env)), 6.0, 1e-12));
        assert!(close(test_value(g.eval(h[2], &env)), 6.0, 1e-12));

        // Taylor of sin(x) around 0 up to degree 5: x - x^3/6 + x^5/120
        let zero = g.lit(0.0);
        let t5 = test_value(taylor(&mut g, sin_x, vx, zero, 5));
        let x_small = 0.25;
        assert!(close(test_value(g.eval(t5, &[x_small, 0.0])), blaze_math::sin(x_small), 1e-7));

        let pretty = test_value(format_expr(&g, gr[0]));
        assert!(!pretty.as_str().is_empty());
        let rust_code = test_value(emit_rust_fn(&g, "d_f_dx", gr[0]));
        assert!(rust_code.as_str().contains("pub fn d_f_dx(x: f64, y: f64) -> f64"));
        assert!(rust_code.as_str().contains("let t"));
    }
}

#[test]
fn reverse_mode_symbolic_grad_jacobian_and_multi_output_ssa_with_planted_bug_control() {
    let s = SymScope::new_in(heap());
    let (vx, x) = s.var("x");
    let (vy, y) = s.var("y");
    // Diamond DAG: shared subexpression `u = sin(x * y)` feeds multiple downstream paths.
    let u = (x * y).sin();
    let f = u * u + u.exp() + x / (s.lit(1.0) + y * y);
    let g_fn = x * y + y.cos();
    let (f_id, g_id) = (f.id(), g_fn.id());
    let mut graph = s.into_graph();

    with alloc = heap() {
        let rev = test_value(grad_reverse(&mut graph, f_id, &[vx, vy]));
        let jac = test_value(jacobian(&mut graph, &[f_id, g_id], &[vx, vy]));
        assert_eq!(jac.len(), 4);

        let env = [0.8, 1.3];
        let dual_fx = test_value(eval_dual(&graph, f_id, &env, vx));
        let dual_fy = test_value(eval_dual(&graph, f_id, &env, vy));
        let dual_gx = test_value(eval_dual(&graph, g_id, &env, vx));
        let dual_gy = test_value(eval_dual(&graph, g_id, &env, vy));

        assert!(close(test_value(graph.eval(rev[0], &env)), dual_fx.deriv, 1e-11));
        assert!(close(test_value(graph.eval(rev[1], &env)), dual_fy.deriv, 1e-11));
        assert!(close(test_value(graph.eval(jac[0], &env)), dual_fx.deriv, 1e-11));
        assert!(close(test_value(graph.eval(jac[1], &env)), dual_fy.deriv, 1e-11));
        assert!(close(test_value(graph.eval(jac[2], &env)), dual_gx.deriv, 1e-11));
        assert!(close(test_value(graph.eval(jac[3], &env)), dual_gy.deriv, 1e-11));

        // Planted-bug control: overwriting instead of accumulating fan-out adjoints MUST fail the oracle!
        let buggy = test_value(grad_reverse_with_plant(
            &mut graph,
            f_id,
            &[vx, vy],
            AlgebraPlant::WrongReverseAdjointAccum,
        ));
        let buggy_dx = test_value(graph.eval(buggy[0], &env));
        assert!(
            !close(buggy_dx, dual_fx.deriv, 1e-6),
            "oracle failed to catch WrongReverseAdjointAccum: got={buggy_dx}, oracle={}",
            dual_fx.deriv
        );

        // Multi-output CSE SSA emission shares forward + reverse subexpressions in one function!
        let multi = test_value(emit_rust_multi_fn(&graph, "f_and_grad", &[f_id, rev[0], rev[1]]));
        assert!(multi.as_str().contains("pub fn f_and_grad(x: f64, y: f64) -> [f64; 3]"));
        assert!(multi.as_str().contains("[t"));
    }
}

#[test]
fn exact_poly_cancellation_gcd_rational_reduction_and_solver() {
    // 1. Exact rational arithmetic (1/3 + 1/6 == 1/2 with zero float drift).
    let one_third = test_value(Rat::new(1, 3));
    let one_sixth = test_value(Rat::new(1, 6));
    assert_eq!(test_value(one_third.checked_add(one_sixth)), test_value(Rat::new(1, 2)));

    // 2. Multivariate binomial identity: (x + y)^3 - (x^3 + 3*x^2*y + 3*x*y^2 + y^3) == 0 exactly!
    let s = SymScope::new_in(heap());
    let (vx, x) = s.var("x");
    let (_, y) = s.var("y");
    let expanded = x.powf(3.0)
        + s.lit(3.0) * x.powf(2.0) * y
        + s.lit(3.0) * x * y.powf(2.0)
        + y.powf(3.0);
    let diff_id = ((x + y).powf(3.0) - expanded).id();

    // 3. Exact univariate rational-function GCD cancellation:
    //    (x^3 - 6x^2 + 11x - 6) / (x - 2) == x^2 - 4x + 3
    let num = (x - s.lit(1.0)) * (x - s.lit(2.0)) * (x - s.lit(3.0));
    let den = x - s.lit(2.0);
    let rat_fn_id = (num / den).id();

    // 4. Nested polynomial equation: (x - 2)*(x - 3) + (x + 1)^2 = x^2 + 2*x + 1  =>  roots {2, 3}!
    let eq_lhs = ((x - s.lit(2.0)) * (x - s.lit(3.0)) + (x + s.lit(1.0)).powf(2.0)).id();
    let eq_rhs = (x.powf(2.0) + s.lit(2.0) * x + s.lit(1.0)).id();

    let mut g = s.into_graph();

    let cancelled = test_value(simplify_poly_expr(&mut g, diff_id));
    assert_eq!(test_value(g.node(cancelled)).as_const(), Some(0.0));

    let reduced = test_value(simplify_poly_expr(&mut g, rat_fn_id));
    // Must no longer have a Div node at the root, and must agree with x^2 - 4x + 3 everywhere,
    // including at the removable singularity x = 2 (value = 4 - 8 + 3 = -1)!
    assert!(!matches!(test_value(g.node(reduced)), crate::Op::Div(_, _)));
    assert!(close(test_value(g.eval(reduced, &[2.0, 0.0])), -1.0, 1e-12));
    assert!(close(test_value(g.eval(reduced, &[5.0, 0.0])), 8.0, 1e-12));

    let Solution::Two(r1, r2) = test_value(solve_for(&mut g, eq_lhs, eq_rhs, vx)) else {
        panic!("expected two roots for nested polynomial");
    };
    let v1 = test_value(g.eval(r1, &[0.0, 0.0]));
    let v2 = test_value(g.eval(r2, &[0.0, 0.0]));
    let (lo, hi) = if v1 < v2 { (v1, v2) } else { (v2, v1) };
    assert!(close(lo, 2.0, 1e-12) && close(hi, 3.0, 1e-12), "roots=({v1}, {v2})");
}

#[test]
fn blaze_sim_property_exact_poly_div_gcd_diff_and_planted_bugs() {
    let config = blaze_sim::Config { first: 2026_1122, ..blaze_sim::Config::cases(48) };
    blaze_sim::check(config, |t| {
        let mut g = ExprGraph::new_in(heap());
        let (vx, _) = g.var("x");

        // Build random univariate polynomials `p`, `q`, `r` in Q[x] with small integer coefficients.
        let draw_poly = |degree: &'static str, label: &'static str| -> Result<Poly<_>, blaze_sim::Broke> {
            let deg = oracle_value(degree, u32::try_from(t.range(1..3, degree)))?;
            let mut acc = Poly::zero_in(heap());
            for d in 0..=deg {
                let c = oracle_value("i64::try_from", i64::try_from(t.range(0..7, label)))? - 3;
                let coeff = if d == deg && c == 0 { 1 } else { c };
                let x_pow = oracle_value("pow_u32", Poly::var_in(vx, heap()).pow_u32(d))?;
                let term = oracle_value("x_pow.scale", x_pow.scale(Rat::from_i64(coeff)))?;
                acc = oracle_value("acc.add", acc.add(&term))?;
            }
            Ok(acc)
        };

        let p = draw_poly("deg_p", "cp")?;
        let q = draw_poly("deg_q", "cq")?;
        let r = draw_poly("deg_r", "cr")?;

        // 1. Exact division round-trip: (p * r) / r == (p, 0).
        let pr = oracle_value("mul", p.mul(&r))?;
        let (quot, rem) = oracle_value("div_rem", pr.div_rem_univariate(&r, vx))?;
        if quot != p || !rem.is_zero() {
            return Err(blaze_sim::Broke::Oracle("(p * r) / r != (p, 0)".into()));
        }

        // 2. Euclidean GCD: gcd(p * r, q * r) must divide BOTH p*r and q*r and be divisible by r.
        let qr = oracle_value("mul qr", q.mul(&r))?;
        let common = oracle_value("gcd", pr.gcd_univariate(&qr, vx))?;
        let (_, r1) = oracle_value("pr % gcd", pr.div_rem_univariate(&common, vx))?;
        let (_, r2) = oracle_value("qr % gcd", qr.div_rem_univariate(&common, vx))?;
        let (_, r3) = oracle_value("gcd % r", common.div_rem_univariate(&r, vx))?;
        if !r1.is_zero() || !r2.is_zero() || !r3.is_zero() {
            return Err(blaze_sim::Broke::Oracle("gcd divisibility invariant broke".into()));
        }

        // 3. Exact poly_to_expr -> expr_to_poly round-trip + exact Poly::diff == eval_dual!
        let pr_expr = poly_to_expr(&mut g, &pr);
        let round = oracle_value("expr_to_poly", expr_to_poly(&g, pr_expr))?
            .ok_or_else(|| blaze_sim::Broke::Oracle("expr_to_poly returned None".into()))?;
        if round != pr {
            return Err(blaze_sim::Broke::Oracle("poly -> expr -> poly mismatch".into()));
        }
        let d_pr = oracle_value("poly diff", pr.diff(vx))?;
        let dual = oracle_value("eval_dual", eval_dual(&g, pr_expr, &[1.5], vx))?;
        let point = oracle_value("Rat::new", Rat::new(3, 2))?;
        let exact_d = oracle_value("eval_rat", d_pr.eval_rat(&[point]))?.to_f64();
        if !close(exact_d, dual.deriv, 1e-10) {
            return Err(blaze_sim::Broke::Oracle("Poly::diff != Dual tangent".into()));
        }
        Ok(())
    });

    // Planted-bug controls (rule 43 `dst-not-review`): both PolyPlant bugs MUST be caught!
    let mut g = ExprGraph::new_in(heap());
    let (vx, _) = g.var("x");
    let x = Poly::var_in(vx, heap());
    let p1 = test_value(test_value(x.mul(&x)).sub(&Poly::constant_in(Rat::ONE, heap()))); // x^2 - 1
    let p2 = test_value(x.sub(&Poly::constant_in(Rat::ONE, heap()))); // x - 1
    let buggy_gcd = test_value(p1.gcd_univariate_with_plant(&p2, vx, PolyPlant::WrongGcdRemainder));
    let (_, rem) = test_value(p2.div_rem_univariate(&buggy_gcd, vx));
    assert!(!rem.is_zero(), "oracle failed to catch WrongGcdRemainder");

    let x2_expr = poly_to_expr(&mut g, &p1);
    let buggy_diff = test_value(p1.diff_with_plant(vx, PolyPlant::WrongPolyDiffCoeff));
    let dual = test_value(eval_dual(&g, x2_expr, &[3.0], vx));
    let got = test_value(buggy_diff.eval_f64(&[3.0]));
    assert!(!close(got, dual.deriv, 1e-6), "oracle failed to catch WrongPolyDiffCoeff");
}

#[test]
fn select_relu_max_min_clamp_forward_reverse_and_comptime_match_dual_oracle() {
    // 1. Compile-time `ConstGraph::relu` + `max_expr` + compile-time symbolic diff!
    const COMPTIME_RELU_DIFF: (ConstGraph<64>, ConstExpr) = {
        let mut g = ConstGraph::new();
        let x = g.var(0);
        let c2 = g.lit(2.0);
        let two_x = g.mul(c2, x);
        let r = g.relu(two_x);
        let df = g.diff(r, 0);
        (g, df)
    };
    const RELU_DF_POS: f64 = COMPTIME_RELU_DIFF.0.eval_const(COMPTIME_RELU_DIFF.1, &[3.0]);
    const RELU_DF_NEG: f64 = COMPTIME_RELU_DIFF.0.eval_const(COMPTIME_RELU_DIFF.1, &[-3.0]);
    assert_eq!(RELU_DF_POS, 2.0);
    assert_eq!(RELU_DF_NEG, 0.0);

    // 2. Runtime `Sym` piecewise graph: f(x, y) = relu(x * y) + max(x, y) - min(x, 2*y) + clamp(x, -1, 1)
    let s = SymScope::new_in(heap());
    let (vx, x) = s.var("x");
    let (vy, y) = s.var("y");
    let f = (x * y).relu() + x.max(y) - x.min(s.lit(2.0) * y) + x.clamp(s.lit(-1.0), s.lit(1.0));
    let fid = f.id();
    // Degenerate select(cond, x, x) must fold to x immediately.
    let deg = x.select(y, y).id();
    let yid = y.id();
    let mut g = s.into_graph();
    assert_eq!(deg, yid);

    // Forward diff + reverse-mode grad + e-graph simplification must all agree with Dual oracle
    // on points across multiple branches!
    let df_dx = test_value(diff(&mut g, fid, vx));
    let df_dy = test_value(diff(&mut g, fid, vy));
    with alloc = heap() {
        let rev = test_value(grad_reverse(&mut g, fid, &[vx, vy]));
        let simp_f = test_value(simplify(&mut g, fid));
        let simp_dx = test_value(simplify(&mut g, df_dx));

        for env in [[0.4, 1.5], [-0.5, 1.2], [2.5, -0.7], [-2.0, -0.3]] {
            let dual_x = test_value(eval_dual(&g, fid, &env, vx));
            let dual_y = test_value(eval_dual(&g, fid, &env, vy));
            assert!(close(test_value(g.eval(simp_f, &env)), dual_x.val, 1e-12));
            assert!(close(test_value(g.eval(df_dx, &env)), dual_x.deriv, 1e-12));
            assert!(close(test_value(g.eval(df_dy, &env)), dual_y.deriv, 1e-12));
            assert!(close(test_value(g.eval(rev[0], &env)), dual_x.deriv, 1e-12));
            assert!(close(test_value(g.eval(rev[1], &env)), dual_y.deriv, 1e-12));
            assert!(close(test_value(g.eval(simp_dx, &env)), dual_x.deriv, 1e-12));
        }
    }

    // Rust SSA emitter produces real `if ... > 0.0_f64 { ... } else { ... }`.
    let code = test_value(emit_rust_fn(&g, "piecewise", fid));
    assert!(code.as_str().contains("> 0.0_f64"), "expected select branch in:\n{}", code.as_str());
}

#[test]
fn declarative_custom_rewrite_rules_simplify_domain_identities() {
    // Declarative `const` user rewrite rules (zero heap, postorder PatNode slices: root is last):
    //   1. exp(?0) * exp(?1)  =>  exp(?0 + ?1)
    //   2. ln(?0) + ln(?1)    =>  ln(?0 * ?1)
    const EXP_MUL_LHS: &[PatNode] = &[
        PatNode::Var(0),
        PatNode::Var(1),
        PatNode::Exp(0),
        PatNode::Exp(1),
        PatNode::Mul(2, 3),
    ];
    const EXP_MUL_RHS: &[PatNode] = &[
        PatNode::Var(0),
        PatNode::Var(1),
        PatNode::Add(0, 1),
        PatNode::Exp(2),
    ];
    const LN_ADD_LHS: &[PatNode] = &[
        PatNode::Var(0),
        PatNode::Var(1),
        PatNode::Ln(0),
        PatNode::Ln(1),
        PatNode::Add(2, 3),
    ];
    const LN_ADD_RHS: &[PatNode] = &[
        PatNode::Var(0),
        PatNode::Var(1),
        PatNode::Mul(0, 1),
        PatNode::Ln(2),
    ];
    const RULES: &[RewriteRule<'static>] = &[
        RewriteRule { name: "exp_mul", lhs: EXP_MUL_LHS, rhs: EXP_MUL_RHS },
        RewriteRule { name: "ln_add", lhs: LN_ADD_LHS, rhs: LN_ADD_RHS },
    ];

    let s = SymScope::new_in(heap());
    let (_, x) = s.var("x");
    let (_, y) = s.var("y");
    let e = (x.exp() * y.exp()) + (x.ln() + y.ln());
    let eid = e.id();
    let mut g = s.into_graph();

    let cost_before = test_value(expr_cost(&g, eid));
    let (simp, _stats) = test_value(simplify_with_rules(&mut g, eid, SimplifyOpts::default(), RULES));
    let cost_after = test_value(expr_cost(&g, simp));
    assert!(
        cost_after < cost_before,
        "expected custom rules to reduce cost ({cost_before} -> {cost_after}): {}",
        test_value(format_expr(&g, simp)).as_str()
    );
    // Semantic equality across sample points!
    for env in [[1.2, 2.3], [0.5, 4.1], [3.0, 0.7]] {
        assert!(close(test_value(g.eval(eid, &env)), test_value(g.eval(simp, &env)), 1e-12));
    }
}

#[test]
fn symbolic_linear_system_and_exact_newton_raphson_solver() {
    // 1. Symbolic 2x2 parametric linear system:
    //    a*x + b*y = u
    //    c*x + d*y = v
    //    Solution: x = (u*d - b*v) / (a*d - b*c), y = (a*v - u*c) / (a*d - b*c)
    let mut g = ExprGraph::new_in(heap());
    let (_, a) = g.var("a");
    let (_, b) = g.var("b");
    let (_, c) = g.var("c");
    let (_, d) = g.var("d");
    let (_, u) = g.var("u");
    let (_, v) = g.var("v");

    with alloc = heap() {
        let Some(sol) = test_value(solve_linear_system(&mut g, &[a, b, c, d], &[u, v], 2)) else {
            panic!("non-singular");
        };
        assert_eq!(sol.len(), 2);
        // Test with a=2, b=1, c=5, d=3 (det = 1), u=4, v=11 => x=1, y=2
        let env = [2.0, 1.0, 5.0, 3.0, 4.0, 11.0];
        let x_val = test_value(g.eval(sol[0], &env));
        let y_val = test_value(g.eval(sol[1], &env));
        assert!(close(x_val, 1.0, 1e-12), "x={x_val}");
        assert!(close(y_val, 2.0, 1e-12), "y={y_val}");

        // 2. Numeric 3x3 linear system:
        //    2x + y - z = 8
        //   -3x - y + 2z = -11
        //   -2x + y + 2z = -3
        //    Exact solution: x = 2, y = 3, z = -1
        let mat3 = [
            g.lit(2.0), g.lit(1.0), g.lit(-1.0),
            g.lit(-3.0), g.lit(-1.0), g.lit(2.0),
            g.lit(-2.0), g.lit(1.0), g.lit(2.0),
        ];
        let rhs3 = [g.lit(8.0), g.lit(-11.0), g.lit(-3.0)];
        let Some(sol3) = test_value(solve_linear_system(&mut g, &mat3, &rhs3, 3)) else {
            panic!("non-singular 3x3");
        };
        assert!(close(test_value(g.eval(sol3[0], &env)), 2.0, 1e-12));
        assert!(close(test_value(g.eval(sol3[1], &env)), 3.0, 1e-12));
        assert!(close(test_value(g.eval(sol3[2], &env)), -1.0, 1e-12));
    }

    // 3. Exact symbolic Newton-Raphson:
    //    (a) x^3 - 2 = 0  =>  2^(1/3)
    let mut g2 = ExprGraph::new_in(heap());
    let (vx, ex) = g2.var("x");
    let c3 = g2.lit(3.0);
    let c2 = g2.lit(2.0);
    let x3 = g2.pow(ex, c3);
    let f_cbrt = g2.sub(x3, c2);
    let step_expr = test_value(newton_step(&mut g2, f_cbrt, vx));
    // One Newton step from x0 = 1.0 for x^3 - 2 is 1 - (-1)/3 = 4/3.
    assert!(close(test_value(g2.eval(step_expr, &[1.0])), 4.0 / 3.0, 1e-12));

    let res = test_value(eval_newton(&mut g2, f_cbrt, vx, &[0.0], 1.5, NewtonOpts::default()));
    assert!(res.converged);
    assert!(close(res.root * res.root * res.root, 2.0, 1e-12), "root={}", res.root);

    //    (b) Transcendental Dottie number: cos(x) - x = 0  =>  0.7390851332151607...
    let cos_x = g2.cos(ex);
    let f_dottie = g2.sub(cos_x, ex);
    let dottie = test_value(eval_newton(&mut g2, f_dottie, vx, &[0.0], 0.5, NewtonOpts::default()));
    assert!(dottie.converged);
    assert!(close(blaze_math::cos(dottie.root), dottie.root, 1e-12), "dottie={}", dottie.root);
}

#[test]
fn interval_dead_branch_pruning_ieee_exact_mode_and_cpu_fma_fusion() {
    // 1. Sound interval enclosure + dead-branch elimination on `Op::Select` and `abs`:
    let s = SymScope::new_in(heap());
    let (_, x) = s.var("x");
    let (_, y) = s.var("y");
    let expr = (x.relu() + y.relu() + x.abs() + (x / x)).id();
    let mut g = s.into_graph();

    // x in [2, 5] (> 0), y in [-4, -1] (< 0):
    //   relu(x) -> x, relu(y) -> 0, abs(x) -> x, x / x -> 1  =>  2*x + 1
    let bounds = [test_value(Interval::new(2.0, 5.0)), test_value(Interval::new(-4.0, -1.0))];
    let iv = test_value(eval_interval(&g, expr, &bounds));
    for env in [[2.0, -4.0], [3.5, -2.5], [5.0, -1.0]] {
        let v = test_value(g.eval(expr, &env));
        assert!(iv.contains(v), "interval {iv:?} failed to enclose {v}");
    }
    let pruned = test_value(prune_branches(&mut g, expr, &bounds));
    let simp = test_value(simplify(&mut g, pruned));
    let txt = test_value(format_expr(&g, simp));
    assert!(!txt.as_str().contains("select"), "dead select remained: {}", txt.as_str());
    assert!(!txt.as_str().contains("abs"), "signed abs remained: {}", txt.as_str());
    for env in [[2.0, -4.0], [3.5, -2.5], [5.0, -1.0]] {
        assert!(close(test_value(g.eval(expr, &env)), test_value(g.eval(simp, &env)), 1e-12));
    }

    // 2. RewriteMode::IeeeExact must NOT apply `x / x -> 1`, while still simplifying `x * 1 -> x`:
    let mut g2 = ExprGraph::new_in(heap());
    let (_, ex) = g2.var("x");
    let x_div_x = g2.div(ex, ex);
    let ieee_opts = SimplifyOpts { mode: RewriteMode::IeeeExact, ..SimplifyOpts::default() };
    let (ieee_out, _) = test_value(simplify_with(&mut g2, x_div_x, ieee_opts));
    assert!(matches!(test_value(g2.node(ieee_out)), Op::Div(_, _)), "IeeeExact must preserve x / x");

    let (fast_out, _) = test_value(simplify_with(&mut g2, x_div_x, SimplifyOpts::default()));
    assert_eq!(test_value(g2.node(fast_out)).as_const(), Some(1.0));

    // 3. CostModel::CpuFma fuses `a * b + c` into `Op::Fma(a, b, c)`!
    let mut g3 = ExprGraph::new_in(heap());
    let (va, ea) = g3.var("a");
    let (_, eb) = g3.var("b");
    let (_, ec) = g3.var("c");
    let ab = g3.mul(ea, eb);
    let ab_c = g3.add(ab, ec);
    let fma_opts = SimplifyOpts { cost_model: CostModel::CpuFma, ..SimplifyOpts::default() };
    let (fused, _) = test_value(simplify_with(&mut g3, ab_c, fma_opts));
    assert!(matches!(test_value(g3.node(fused)), Op::Fma(_, _, _)), "expected Fma fusion");
    assert!(
        test_value(expr_cost_with(&g3, fused, CostModel::CpuFma))
            < test_value(expr_cost_with(&g3, ab_c, CostModel::CpuFma))
    );
    let code = test_value(emit_rust_fn(&g3, "fused_mac", fused));
    assert!(code.as_str().contains("blaze_math::mul_add"), "expected mul_add in:\n{}", code.as_str());
    // Differentiate Fma and check against Dual oracle:
    let df_da = test_value(diff(&mut g3, fused, va));
    let dual = test_value(eval_dual(&g3, fused, &[2.0, 3.5, -1.2], va));
    assert!(close(test_value(g3.eval(df_da, &[2.0, 3.5, -1.2])), dual.deriv, 1e-12));
}

#[test]
fn jvp_hvp_and_active_vars_sparsity_match_full_hessian_oracle() {
    // f(x, y, z) = sin(x * y) + exp(x) * y^2  (z is inactive!)
    let s = SymScope::new_in(heap());
    let (vx, x) = s.var("x");
    let (vy, y) = s.var("y");
    let (vz, _z) = s.var("z");
    let (_, dx) = s.var("vx");
    let (_, dy) = s.var("vy");
    let (_, dz) = s.var("vz");
    let f = ((x * y).sin() + x.exp() * y * y).id();
    let dir = [dx.id(), dy.id(), dz.id()];
    let mut g = s.into_graph();

    with alloc = heap() {
        let active = test_value(active_vars(&g, f, 3));
        assert_eq!(active.as_slice(), &[true, true, false]);

        let directional = test_value(jvp(&mut g, f, &[vx, vy, vz], &dir));
        let hv = test_value(hvp(&mut g, f, &[vx, vy, vz], &dir));
        let h = test_value(hessian(&mut g, f, &[vx, vy, vz]));
        let grad_f = test_value(grad_reverse(&mut g, f, &[vx, vy, vz]));

        let env = [0.7, -1.3, 42.0, 0.4, -0.9, 1.5];
        let v = [env[3], env[4], env[5]];

        // Verify jvp == grad(f) · v
        let mut expected_jvp = 0.0;
        for i in 0..3 {
            expected_jvp += test_value(g.eval(grad_f[i], &env)) * v[i];
        }
        assert!(close(test_value(g.eval(directional, &env)), expected_jvp, 1e-11));

        // Verify hvp[i] == sum_j H[i, j] * v[j]
        for i in 0..3 {
            let mut expected_hi = 0.0;
            for j in 0..3 {
                expected_hi += test_value(g.eval(h[i * 3 + j], &env)) * v[j];
            }
            let got_hi = test_value(g.eval(hv[i], &env));
            assert!(close(got_hi, expected_hi, 1e-11), "hvp[{i}]: {got_hi} vs {expected_hi}");
        }
        assert_eq!(test_value(g.eval(hv[2], &env)), 0.0);
    }
}

#[test]
fn format_expr_bounds_repeated_expansion_of_shared_sums() {
    let mut g = ExprGraph::new_in(heap());
    let (_, mut sum) = g.var("x");
    for _ in 0..21 {
        sum = g.add(sum, sum);
    }
    assert!(matches!(
        format_expr(&g, sum),
        Err(crate::AlgebraError::SaturationBoundHit { .. })
    ));
}

#[test]
fn lean_export_rejects_empty_and_cyclic_patterns() {
    let valid = &[PatNode::Var(0)][..];
    for (lhs, rhs) in [(&[][..], valid), (valid, &[][..]), (valid, &[PatNode::Add(0, 0)][..])] {
        let rule = crate::AlgebraicRule {
            name: "invalid",
            mode: RewriteMode::FastMath,
            requires: "",
            doc: "",
            lhs,
            rhs,
        };
        let lean = export_lean_theorems(&[rule], &[], heap());
        assert!(lean.as_str().contains("run_cmd Lean.throwError"));
        assert!(!lean.as_str().contains("structure AllSound"));
    }
}

#[test]
fn lean_export_binds_each_shared_sum_once_per_side() {
    let mut pat = [PatNode::Var(0); 17];
    for (i, node) in pat.iter_mut().enumerate().skip(1) {
        *node = PatNode::Add(i - 1, i - 1);
    }
    let rule = crate::AlgebraicRule {
        name: "shared_sum",
        mode: RewriteMode::FastMath,
        requires: "",
        doc: "Repeated doubling is reflexive.",
        lhs: &pat,
        rhs: &pat,
    };
    let lean = export_lean_theorems(&[rule], &[], heap());
    let src = lean.as_str();
    assert_eq!(src.matches("let p").count(), 2 * (pat.len() - 2));
    assert_eq!(src.matches(" + ").count(), 2 * (pat.len() - 1));
    assert_eq!(src.matches("(p15 + p15)").count(), 2);
}

#[test]
fn declarative_rules_table_drives_egraph_and_exports_lean4_obligations() {
    // 1. Same STANDARD_REWRITE_RULES drives Rust e-graph saturation:
    let s = SymScope::new_in(heap());
    let (_, x) = s.var("x");
    let (_, y) = s.var("y");
    let e = (x.exp() * y.exp() + x.ln() + y.ln()).id();
    let mut g = s.into_graph();
    with alloc = heap() {
        let rules = test_value(standard_rewrite_rules(RewriteMode::FastMath));
        let (simp, stats) = test_value(simplify_with_rules(&mut g, e, SimplifyOpts::default(), rules.as_slice()));
        assert!(stats.cost_after < stats.cost_before);
        assert!(close(test_value(g.eval(e, &[1.3, 2.7])), test_value(g.eval(simp, &[1.3, 2.7])), 1e-12));
    }

    // 2. And exports a complete Lean 4 proof-obligation module with AllSound witness fields:
    let lean = export_lean_theorems(STANDARD_REWRITE_RULES, DERIV_RULES, heap());
    let src = lean.as_str();
    assert!(src.contains("namespace BlazeAlgebra.Verified"));
    assert!(src.contains("structure AllSound : Prop where"));
    let mut pat = blaze_own::String::new_in(heap());
    for r in STANDARD_REWRITE_RULES {
        pat.clear();
        blaze_own::text::format_into(&mut pat, format_args!("def rule_{} : Prop :=", r.name));
        assert!(src.contains(pat.as_str()), "missing {pat} in Lean export");
        pat.clear();
        blaze_own::text::format_into(&mut pat, format_args!("rule_{0} : rule_{0}", r.name));
        assert!(src.contains(pat.as_str()), "missing {pat} in AllSound");
    }
    for d in DERIV_RULES {
        pat.clear();
        blaze_own::text::format_into(&mut pat, format_args!("def deriv_{} : Prop :=", d.op));
        assert!(src.contains(pat.as_str()), "missing {pat} in Lean export");
        pat.clear();
        blaze_own::text::format_into(&mut pat, format_args!("deriv_{0} : deriv_{0}", d.op));
        assert!(src.contains(pat.as_str()), "missing {pat} in AllSound");
    }

    // 3. Zero-drift gate: checked-in `packages/proofs/analysis/BlazeDiff/Generated.lean` must match byte-for-byte!
    let checked_in = include_str!("../../proofs/analysis/BlazeDiff/Generated.lean");
    assert_eq!(
        src, checked_in,
        "packages/proofs/analysis/BlazeDiff/Generated.lean drifted from blaze_algebra::rules::export_lean_theorems"
    );
}

#[test]
fn quotient_derivatives_avoid_squaring_extreme_divisors() {
    let mut g = ExprGraph::new_in(heap());
    let (vx, x) = g.var("x");
    let (vy, y) = g.var("y");
    let quotient = g.div(x, y);
    let dx = test_value(diff(&mut g, quotient, vx));
    let dy = test_value(diff(&mut g, quotient, vy));
    with alloc = heap() {
        let reverse = test_value(grad_reverse(&mut g, quotient, &[vx, vy]));
        let env = [f64::from_bits(1), 1e-310];
        let expected = -(env[0] / env[1]) / env[1];
        assert!(expected.is_finite());
        assert_eq!(test_value(g.eval(reverse[1], &env)), expected);
        for v in [1e-200, 1e200] {
            let env = [v, v];
            for (var, derivative, adjoint, sign) in [(vx, dx, reverse[0], 1.0), (vy, dy, reverse[1], -1.0)] {
                let expected = sign / v;
                assert_eq!(test_value(g.eval(derivative, &env)), expected);
                assert_eq!(test_value(g.eval(adjoint, &env)), expected);
                assert_eq!(test_value(eval_dual(&g, quotient, &env, var)).deriv, expected);
            }
        }
    }
}

#[test]
fn linear_solver_prefers_a_known_well_scaled_pivot() {
    let mut g = ExprGraph::new_in(heap());
    let (_, parameter) = g.var("p");
    let tiny = g.lit(1e-310);
    let one = g.lit(1.0);
    let zero = g.lit(0.0);
    for first in [tiny, parameter] {
        with alloc = heap() {
            let Some(result) = test_value(solve_linear_system(&mut g, &[first, one, one, zero], &[one, one], 2)) else {
                panic!("invertible even when the first entry is zero");
            };
            assert_eq!(test_value(g.eval(result[0], &[0.0])), 1.0);
            assert_eq!(test_value(g.eval(result[1], &[0.0])), 1.0);
        }
    }
}

#[test]
fn newton_accepts_scaled_slopes_and_rejects_unrepresentable_steps() {
    let mut g = ExprGraph::new_in(heap());
    let (vx, x) = g.var("x");
    let one = g.lit(1.0);
    let tiny = g.lit(1e-20);
    let offset = g.sub(x, one);
    let f = g.mul(offset, tiny);
    let opts = NewtonOpts { max_iters: 1, tol: 0.0 };
    let result = test_value(eval_newton(&mut g, f, vx, &[0.0], 0.0, opts));
    assert!(result.converged);
    assert_eq!(result.root, 1.0);

    let huge = g.lit(f64::MAX);
    let scaled = g.mul(x, tiny);
    let unreachable = g.sub(scaled, huge);
    let result = test_value(eval_newton(&mut g, unreachable, vx, &[0.0], 0.0, opts));
    assert!(!result.converged);
    assert_eq!(result.root, 0.0);
    assert_eq!(result.residual, -f64::MAX);
}

#[test]
fn quadratic_preserves_the_small_root_and_brackets_cancellation() {
    let mut g = ExprGraph::new_in(heap());
    let (vx, x) = g.var("x");
    let square = g.mul(x, x);
    let lhs = g.add(square, x);
    let rhs = g.lit(1e-12);
    let Solution::Two(first, second) = test_value(solve_for(&mut g, lhs, rhs, vx)) else {
        panic!("expected both roots of x² + x = 1e-12");
    };
    let a = test_value(g.eval(first, &[]));
    let b = test_value(g.eval(second, &[]));
    assert!(close(a * b / -1e-12, 1.0, 1e-14));
    assert!(close(a + b, -1.0, 1e-14));
}
