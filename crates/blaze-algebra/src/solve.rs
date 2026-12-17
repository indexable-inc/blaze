//! Symbolic algebraic equation solver (`solve_for`).
//!
//! Solves `lhs = rhs` symbolically for a target variable `x` via two complementary engines:
//! 1. **Structural isolation**: unwraps invertible operations (`+`, `-`, `*`, `/`, `-u`, `exp`,
//!    `ln`, `sqrt`, `pow`) whenever `x` appears on only one side of an operation.
//! 2. **Derivative-extracted polynomial solver**: computes `f(x) = lhs - rhs`, then extracts
//!    exact symbolic Taylor coefficients at `x = 0` (`c = f(0)`, `b = f'(0)`, `a = f''(0) / 2`)
//!    and checks `f'''(x) == 0` via e-graph simplification to yield closed-form linear (`-c / b`)
//!    or quadratic (`(-b ± sqrt(b² - 4ac)) / (2a)`) symbolic roots!

use core::alloc::Allocator;

use blaze_own::{Alloc, Erased, cap};

use crate::{
    AlgebraError, ExprGraph, ExprId, Op, VarId, diff, filled_table, simplify, simplify_poly_expr,
    u32_to_usize,
};

/// Symbolic solution of `lhs = rhs` with respect to a target variable `x`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Solution {
    /// One unique symbolic closed-form root `x = expr`.
    Exact(ExprId),
    /// Two symbolic closed-form roots (e.g. quadratic `(-b ± sqrt(b² - 4ac)) / 2a`).
    Two(ExprId, ExprId),
    /// Holds for every value of `x` (`0 = 0`).
    Identity,
    /// Contradictory equation (`c = 0` with `c != 0`).
    NoSolution,
    /// Nonlinear equation outside structural-isolation and degree-≤2 polynomial forms.
    Unsupported,
}

fn validate_const_root<A: Allocator + Copy>(
    g: &mut ExprGraph<A>,
    lhs: ExprId,
    rhs: ExprId,
    target: VarId,
    root: ExprId,
) -> Result<bool, AlgebraError> using alloc: Alloc<'_> {
    let Some(value) = g.node(root)?.as_const() else { return Ok(true) };
    if !value.is_finite() {
        return Ok(false);
    }
    // Check the original sides before any cancellation or inversion.
    // Other symbolic parameters may still prevent a numeric comparison.
    let left = g.substitute(lhs, target, root)?;
    let right = g.substitute(rhs, target, root)?;
    let l = g.node(left)?.as_const();
    let r = g.node(right)?.as_const();
    if l.is_some_and(|v| !v.is_finite()) || r.is_some_and(|v| !v.is_finite()) {
        return Ok(false);
    }
    if let (Some(a), Some(b)) = (l, r) {
        // Allow rounding in transcendental inverses, with no absolute
        // tolerance that could mistake a tiny nonzero RHS for zero.
        let scale = blaze_math::abs(a).max(blaze_math::abs(b));
        if blaze_math::abs(a - b) > 1e-12 * scale {
            // Cancellation can put adjacent representable roots on opposite
            // sides of a polynomial equation. Require a finite bracket, and
            // never excuse a nonzero side rounded away by substitution.
            if value == 0.0 || (a == 0.0 && g.const_of(lhs) != Some(0.0))
                || (b == 0.0 && g.const_of(rhs) != Some(0.0))
                || !polynomial_in(g, lhs, target)? || !polynomial_in(g, rhs, target)?
            {
                return Ok(false);
            }
            for neighbor in [blaze_math::next_down(value), blaze_math::next_up(value)] {
                if neighbor.is_finite() {
                    let x = g.lit(neighbor);
                    let left = g.substitute(lhs, target, x)?;
                    let right = g.substitute(rhs, target, x)?;
                    if let (Some(l), Some(r)) = (g.const_of(left), g.const_of(right)) {
                        if l.is_finite() && r.is_finite() && (l == r || (l < r) != (a < b)) {
                            return Ok(true);
                        }
                    }
                }
            }
            return Ok(false);
        }
    }
    Ok(true)
}

/// Solve `lhs = rhs` symbolically for `target` inside `g`.
pub fn solve_for<A: Allocator + Copy>(
    g: &mut ExprGraph<A>,
    lhs: ExprId,
    rhs: ExprId,
    target: VarId,
) -> Result<Solution, AlgebraError> {
    let storage = Erased::new(g.alloc());
    with alloc = storage.handle() {
        let solution = solve_candidate(g, lhs, rhs, target)?;
        match solution {
            Solution::Exact(root) => {
                if validate_const_root(g, lhs, rhs, target, root)? {
                    Ok(solution)
                } else {
                    Ok(Solution::Unsupported)
                }
            }
            Solution::Two(first, second) => {
                if validate_const_root(g, lhs, rhs, target, first)?
                    && validate_const_root(g, lhs, rhs, target, second)?
                {
                    Ok(solution)
                } else {
                    Ok(Solution::Unsupported)
                }
            }
            Solution::Identity | Solution::NoSolution | Solution::Unsupported => Ok(solution),
        }
    }
}

// Children precede their parents in the interned DAG. Classify once per
// node, treating arbitrary target-independent subexpressions as coefficients.
fn polynomial_in<A: Allocator + Copy>(
    g: &ExprGraph<A>,
    root: ExprId,
    target: VarId,
) -> Result<bool, AlgebraError> using alloc: Alloc<'_> {
    #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
    enum Form {
        Coefficient,
        Polynomial,
        Invalid,
    }
    use Form::{Coefficient, Invalid, Polynomial};

    let mut forms = filled_table(g.root_len(root)?, Invalid)?;
    for index in 0..=root.0 {
        let form = |id: ExprId| forms.get(u32_to_usize(id.0)).copied().unwrap_or(Invalid);
        let current = match g.node(ExprId(index))? {
            Op::Const(bits) if !f64::from_bits(bits).is_finite() => Invalid,
            Op::Var(v) if v == target => Polynomial,
            Op::Const(_) | Op::Var(_) => Coefficient,
            Op::Neg(a) => form(a),
            Op::Add(a, b) | Op::Sub(a, b) | Op::Mul(a, b) => form(a).max(form(b)),
            Op::Fma(a, b, c) => form(a).max(form(b)).max(form(c)),
            Op::Div(a, b) if form(b) == Coefficient && g.const_of(b) != Some(0.0) => form(a),
            Op::Pow(a, b) if form(a) == Coefficient && form(b) == Coefficient => Coefficient,
            Op::Pow(a, b) if g.const_of(b).is_some_and(|p| {
                p.is_finite() && p >= 0.0 && blaze_math::trunc(p) == p
            }) => form(a),
            Op::Select(c, t, e) if form(c) == Coefficient => form(t).max(form(e)),
            Op::Div(..) | Op::Pow(..) | Op::Select(..) => Invalid,
            Op::Sin(a) | Op::Cos(a) | Op::Tan(a) | Op::Exp(a) | Op::Ln(a)
            | Op::Sqrt(a) | Op::Tanh(a) | Op::Abs(a) => {
                if form(a) == Coefficient { Coefficient } else { Invalid }
            }
        };
        if let Some(slot) = forms.get_mut(u32_to_usize(index)) {
            *slot = current;
        }
    }
    Ok(forms.as_slice().last().is_some_and(|&form| form != Invalid))
}

fn solve_candidate<A: Allocator + Copy>(
    g: &mut ExprGraph<A>,
    lhs: ExprId,
    rhs: ExprId,
    target: VarId,
) -> Result<Solution, AlgebraError> using alloc: Alloc<'_> {
    for side in [lhs, rhs] {
        if g.node(side)?.as_const().is_some_and(|v| !v.is_finite()) {
            return Ok(Solution::Unsupported);
        }
    }
    // 1. Try direct structural isolation when `target` appears on only one side.
    // Every peel follows an original operand. Compute target dependence once
    // for the validated prefix, independent of nodes added while isolating.
    let last = lhs.0.max(rhs.0);
    let node_count = g.root_len(ExprId(last))?;
    let mut depends = filled_table(node_count, false)?;
    let lookup = |table: &[bool], expr: ExprId| {
        table.get(u32_to_usize(expr.0)).copied().ok_or(AlgebraError::InvalidExpr { expr, node_count })
    };
    for index in 0..=last {
        let has = |id| lookup(depends.as_slice(), id);
        let current = match g.node(ExprId(index))? {
            Op::Const(_) => false,
            Op::Var(v) => v == target,
            Op::Neg(a) | Op::Sin(a) | Op::Cos(a) | Op::Tan(a) | Op::Exp(a)
            | Op::Ln(a) | Op::Sqrt(a) | Op::Tanh(a) | Op::Abs(a) => has(a)?,
            Op::Add(a, b) | Op::Sub(a, b) | Op::Mul(a, b) | Op::Div(a, b)
            | Op::Pow(a, b) => has(a)? || has(b)?,
            Op::Select(a, b, c) | Op::Fma(a, b, c) => has(a)? || has(b)? || has(c)?,
        };
        if let Some(slot) = depends.get_mut(u32_to_usize(index)) {
            *slot = current;
        }
    }
    let has = |id| lookup(depends.as_slice(), id);
    let in_l = has(lhs)?;
    let in_r = has(rhs)?;
    if !in_l && !in_r {
        let diff_lr = g.sub(lhs, rhs);
        let diff_lr = simplify(g, diff_lr)?;
        return Ok(match g.node(diff_lr)?.as_const() {
            Some(c) if c == 0.0 => Solution::Identity,
            Some(_) => Solution::NoSolution,
            None => Solution::Unsupported,
        });
    }
    match (in_l, in_r) {
        (true, false) => {
            if let Some(solution) = try_isolate(g, lhs, rhs, target, has)? {
                return Ok(solution);
            }
        }
        (false, true) => {
            if let Some(solution) = try_isolate(g, rhs, lhs, target, has)? {
                return Ok(solution);
            }
        }
        (true, true) | (false, false) => {}
    }

    // 2. Exact polynomial normalization + derivative-extracted linear / quadratic solver on
    // `f(x) = lhs - rhs = 0`.
    let f = g.sub(lhs, rhs);
    // A zero third derivative cannot prove polynomiality for piecewise
    // expressions, or exclude poles removed by rational cancellation.
    if !polynomial_in(g, f, target)? {
        return Ok(Solution::Unsupported);
    }
    let f = simplify_poly_expr(g, f)?;
    let f = simplify(g, f)?;
    let df1 = diff(g, f, target)?;
    let df1 = simplify(g, df1)?;
    let df2 = diff(g, df1, target)?;
    let df2 = simplify(g, df2)?;
    let df3 = diff(g, df2, target)?;
    let df3 = simplify(g, df3)?;

    // If `f'''(x) != 0` identically, `f` is not a polynomial of degree <= 2 in `target`.
    if g.node(df3)?.as_const() != Some(0.0) {
        return Ok(Solution::Unsupported);
    }

    let zero = g.lit(0.0);
    let c = g.substitute(f, target, zero)?;
    let c = simplify(g, c)?;
    let b = g.substitute(df1, target, zero)?;
    let b = simplify(g, b)?;
    let two = g.lit(2.0);
    let raw_a = g.substitute(df2, target, zero)?;
    let a = g.div(raw_a, two);
    let a = simplify(g, a)?;

    // Degree 0 / 1 / 2 cases:
    if g.node(a)?.as_const() == Some(0.0) {
        if g.node(b)?.as_const() == Some(0.0) {
            return Ok(match g.node(c)?.as_const() {
                Some(v) if v == 0.0 => Solution::Identity,
                Some(_) => Solution::NoSolution,
                None => Solution::Unsupported,
            });
        }
        // Linear: b * x + c = 0  =>  x = -c / b
        let nc = g.neg(c);
        let root = g.div(nc, b);
        let root = simplify(g, root)?;
        return Ok(Solution::Exact(root));
    }

    // Quadratic: a * x² + b * x + c = 0  =>  (-b ± sqrt(b² - 4ac)) / (2a)
    let b2 = g.pow(b, two);
    let four = g.lit(4.0);
    let ac = g.mul(a, c);
    let four_ac = g.mul(four, ac);
    let disc = g.sub(b2, four_ac);
    let disc = simplify(g, disc)?;
    if let Some(d) = g.node(disc)?.as_const() {
        if !d.is_finite() {
            return Ok(Solution::Unsupported);
        }
        if d < 0.0 {
            return Ok(Solution::NoSolution);
        }
    }
    // For numeric quadratics compute the larger-magnitude root without
    // subtraction, then use the product of the roots for the smaller one.
    if let (Some(av), Some(bv), Some(cv), Some(d)) =
        (g.const_of(a), g.const_of(b), g.const_of(c), g.const_of(disc))
    {
        if d == 0.0 {
            return Ok(Solution::Exact(g.lit((-0.5 * bv) / av)));
        }
        let half_root = 0.5 * blaze_math::sqrt(d);
        let q = if bv.is_sign_negative() { -0.5 * bv + half_root } else { -0.5 * bv - half_root };
        let large = g.lit(q / av);
        let small = g.lit(cv / q);
        return Ok(if bv.is_sign_negative() {
            Solution::Two(large, small)
        } else {
            Solution::Two(small, large)
        });
    }
    let sqrt_disc = g.sqrt(disc);
    let nb = g.neg(b);
    let two_a = g.mul(two, a);

    let num_plus = g.add(nb, sqrt_disc);
    let r1 = g.div(num_plus, two_a);
    let r1 = simplify(g, r1)?;

    let num_minus = g.sub(nb, sqrt_disc);
    let r2 = g.div(num_minus, two_a);
    let r2 = simplify(g, r2)?;

    for root in [r1, r2] {
        if g.node(root)?.as_const().is_some_and(|v| !v.is_finite()) {
            return Ok(Solution::Unsupported);
        }
    }
    if r1 == r2 || (g.const_of(r1) == Some(0.0) && g.const_of(r2) == Some(0.0)) {
        Ok(Solution::Exact(r1))
    } else {
        Ok(Solution::Two(r1, r2))
    }
}

/// Structurally isolate `target` from `expr = rhs` when `target` appears in only one branch
/// of each invertible operation (iterative, bounded to 64 peels).
fn try_isolate<A: Allocator + Copy>(
    g: &mut ExprGraph<A>,
    mut expr: ExprId,
    mut rhs: ExprId,
    target: VarId,
    has: impl Fn(ExprId) -> Result<bool, AlgebraError>,
) -> Result<Option<Solution>, AlgebraError> {
    for _ in 0..=64 {
        let value = g.node(rhs)?.as_const();
        if value.is_some_and(|v| !v.is_finite()) {
            return Ok(Some(Solution::Unsupported));
        }
        match g.node(expr)? {
            Op::Var(v) if v == target => {
                let root = simplify(g, rhs)?;
                return Ok(Some(Solution::Exact(root)));
            }
            Op::Neg(u) => {
                rhs = g.neg(rhs);
                expr = u;
            }
            Op::Add(a, b) => match (has(a)?, has(b)?) {
                (true, false) => {
                    rhs = g.sub(rhs, b);
                    expr = a;
                }
                (false, true) => {
                    rhs = g.sub(rhs, a);
                    expr = b;
                }
                (true, true) | (false, false) => return Ok(None),
            },
            Op::Sub(a, b) => match (has(a)?, has(b)?) {
                (true, false) => {
                    rhs = g.add(rhs, b);
                    expr = a;
                }
                (false, true) => {
                    rhs = g.sub(a, rhs);
                    expr = b;
                }
                (true, true) | (false, false) => return Ok(None),
            },
            Op::Mul(a, b) => match (has(a)?, has(b)?) {
                (true, false) => {
                    if g.node(b)?.as_const() == Some(0.0) {
                        return Ok(None);
                    }
                    rhs = g.div(rhs, b);
                    expr = a;
                }
                (false, true) => {
                    if g.node(a)?.as_const() == Some(0.0) {
                        return Ok(None);
                    }
                    rhs = g.div(rhs, a);
                    expr = b;
                }
                (true, true) | (false, false) => return Ok(None),
            },
            Op::Div(a, b) => match (has(a)?, has(b)?) {
                (true, false) => {
                    if g.node(b)?.as_const() == Some(0.0) {
                        return Ok(Some(Solution::NoSolution));
                    }
                    rhs = g.mul(rhs, b);
                    expr = a;
                }
                (false, true) => {
                    if g.node(a)?.as_const() == Some(0.0) {
                        return Ok(Some(Solution::Unsupported));
                    }
                    if value == Some(0.0) {
                        return Ok(Some(if g.node(a)?.as_const().is_some() {
                            Solution::NoSolution
                        } else {
                            Solution::Unsupported
                        }));
                    }
                    rhs = g.div(a, rhs);
                    expr = b;
                }
                (true, true) | (false, false) => return Ok(None),
            },
            Op::Exp(u) => {
                if value.is_some_and(|v| v <= 0.0) {
                    return Ok(Some(Solution::NoSolution));
                }
                rhs = g.ln(rhs);
                expr = u;
            }
            Op::Ln(u) => {
                rhs = g.exp(rhs);
                expr = u;
            }
            Op::Sqrt(u) => {
                if value.is_some_and(|v| v < 0.0) {
                    return Ok(Some(Solution::NoSolution));
                }
                let two = g.lit(2.0);
                rhs = g.pow(rhs, two);
                expr = u;
            }
            Op::Pow(u, e) => match (has(u)?, has(e)?) {
                (true, false) => {
                    let Some(power) = g.node(e)?.as_const() else {
                        return Ok(None);
                    };
                    if !power.is_finite() || power == 0.0 {
                        return Ok(Some(Solution::Unsupported));
                    }
                    if power < 0.0 && value == Some(0.0) {
                        return Ok(Some(Solution::NoSolution));
                    }
                    let integer = blaze_math::trunc(power) == power;
                    let even = integer && power % 2.0 == 0.0;
                    if (even || !integer) && value.is_some_and(|v| v < 0.0) {
                        return Ok(Some(Solution::NoSolution));
                    }
                    if even && g.node(u)? != Op::Var(target) {
                        // Both signs are possible. Let the polynomial solver
                        // handle composite quadratic expressions.
                        return Ok(None);
                    }
                    let inv_e = g.lit(1.0 / power);
                    if integer && !even {
                        // The real odd root is signed even for a negative RHS.
                        let magnitude = g.abs(rhs);
                        let root = g.pow(magnitude, inv_e);
                        let neg_rhs = g.neg(rhs);
                        let neg_root = g.neg(root);
                        rhs = g.select(neg_rhs, neg_root, root);
                    } else {
                        rhs = g.pow(rhs, inv_e);
                    }
                    if g.const_of(rhs).is_some_and(|v| {
                        !v.is_finite() || (v == 0.0 && value.is_some_and(|r| r != 0.0))
                    }) {
                        return Ok(Some(Solution::Unsupported));
                    }
                    if even && value != Some(0.0) {
                        let negative = g.neg(rhs);
                        return Ok(Some(Solution::Two(rhs, negative)));
                    }
                    expr = u;
                }
                (false, true) => {
                    if let Some(base) = g.node(u)?.as_const() {
                        if base <= 0.0 || base == 1.0 || !base.is_finite() {
                            return Ok(Some(Solution::Unsupported));
                        }
                        if value.is_some_and(|v| v <= 0.0) {
                            return Ok(Some(Solution::NoSolution));
                        }
                    }
                    let ln_r = g.ln(rhs);
                    let ln_u = g.ln(u);
                    rhs = g.div(ln_r, ln_u);
                    expr = e;
                }
                (true, true) | (false, false) => return Ok(None),
            },
            Op::Const(_) | Op::Var(_) | Op::Sin(_) | Op::Cos(_) | Op::Tan(_)
            | Op::Tanh(_) | Op::Abs(_) | Op::Select(_, _, _) | Op::Fma(_, _, _) => return Ok(None),
        }
    }
    Ok(None)
}

/// Maximum dimension accepted by [`solve_linear_system`] (`bounded-progress`, rule 18).
pub const MAX_LINEAR_DIM: usize = 8;

/// Solve a symbolic `n × n` linear system `A * x = b` (`n <= 8`) via exact symbolic Gaussian
/// elimination + back-substitution, simplifying every solution entry via `Poly` + e-graph.
///
/// Returns `Ok(None)` if `n == 0`, `n > MAX_LINEAR_DIM`, slice lengths mismatch, or a pivot is
/// identically zero (singular system), or a known input, pivot or result is nonfinite.
pub fn solve_linear_system<A: Allocator + Copy>(
    g: &mut ExprGraph<A>,
    a_row_major: &[ExprId],
    b: &[ExprId],
    n: usize,
) -> Result<Option<cap::Vec<ExprId>>, AlgebraError> using alloc: Alloc<'_> {
    if n == 0 || n > MAX_LINEAR_DIM || a_row_major.len() != n * n || b.len() != n {
        return Ok(None);
    }
    let mut mat = cap::Vec::new();
    let bound = AlgebraError::SaturationBoundHit { limit: MAX_LINEAR_DIM };
    let mut rhs = cap::Vec::try_with_capacity(n).map_err(|_| bound)?;
    mat.try_reserve_exact(n * n).map_err(|_| bound)?;
    for &e in a_row_major {
        if g.node(e)?.as_const().is_some_and(|v| !v.is_finite()) {
            return Ok(None);
        }
        mat.push(e);
    }
    for &e in b {
        if g.node(e)?.as_const().is_some_and(|v| !v.is_finite()) {
            return Ok(None);
        }
        rhs.push(e);
    }

    // Prefer a known nonzero pivot over a symbolic one that might vanish.
    // Partial pivoting keeps numeric elimination factors at most one in magnitude.
    for col in 0..n {
        let mut pivot_row = None;
        let mut largest = 0.0;
        for row in col..n {
            let Some(&cur) = mat.get(row * n + col) else {
                return Ok(None);
            };
            let entry = simplify_poly_expr(g, cur)?;
            if let Some(slot) = mat.get_mut(row * n + col) {
                *slot = entry;
            }
            let value = g.node(entry)?.as_const();
            if value.is_some_and(|v| !v.is_finite()) {
                return Ok(None);
            }
            if let Some(v) = value {
                let magnitude = blaze_math::abs(v);
                if magnitude > largest {
                    largest = magnitude;
                    pivot_row = Some(row);
                }
            } else if pivot_row.is_none() {
                pivot_row = Some(row);
            }
        }
        let Some(prow) = pivot_row else {
            return Ok(None);
        };
        if prow != col {
            for k in col..n {
                mat.swap(col * n + k, prow * n + k);
            }
            rhs.swap(col, prow);
        }
        let Some(&pivot) = mat.get(col * n + col) else {
            return Ok(None);
        };
        for row in (col + 1)..n {
            let Some(&entry) = mat.get(row * n + col) else {
                return Ok(None);
            };
            if g.node(entry)?.as_const() == Some(0.0) {
                continue;
            }
            let factor = g.div(entry, pivot);
            if let Some(slot) = mat.get_mut(row * n + col) {
                *slot = g.lit(0.0);
            }
            for k in (col + 1)..n {
                let (Some(&m_ck), Some(&m_rk)) = (mat.get(col * n + k), mat.get(row * n + k)) else {
                    return Ok(None);
                };
                let prod = g.mul(factor, m_ck);
                let diff_e = g.sub(m_rk, prod);
                let simp = simplify_poly_expr(g, diff_e)?;
                if let Some(slot) = mat.get_mut(row * n + k) {
                    *slot = simp;
                }
            }
            let (Some(&r_col), Some(&r_row)) = (rhs.get(col), rhs.get(row)) else {
                return Ok(None);
            };
            let prod_b = g.mul(factor, r_col);
            let diff_b = g.sub(r_row, prod_b);
            let simp_b = simplify_poly_expr(g, diff_b)?;
            if let Some(slot) = rhs.get_mut(row) {
                *slot = simp_b;
            }
        }
    }

    // Back-substitute in place. Rows after i already hold their solutions.
    for i in (0..n).rev() {
        let Some(&mut_acc) = rhs.get(i) else {
            return Ok(None);
        };
        let mut acc = mut_acc;
        for j in (i + 1)..n {
            let (Some(&m_ij), Some(&x_j)) = (mat.get(i * n + j), rhs.get(j)) else {
                return Ok(None);
            };
            let prod = g.mul(m_ij, x_j);
            acc = g.sub(acc, prod);
        }
        let Some(&diag) = mat.get(i * n + i) else {
            return Ok(None);
        };
        let raw = g.div(acc, diag);
        let poly_s = simplify_poly_expr(g, raw)?;
        let simp = simplify(g, poly_s)?;
        if g.node(simp)?.as_const().is_some_and(|v| !v.is_finite()) {
            return Ok(None);
        }
        if let Some(slot) = rhs.get_mut(i) {
            *slot = simp;
        }
    }
    Ok(Some(rhs))
}

/// Construct the simplified symbolic Newton-Raphson update expression `x - f(x) / f'(x)`.
pub fn newton_step<A: Allocator + Copy>(
    g: &mut ExprGraph<A>,
    f: ExprId,
    var: VarId,
) -> Result<ExprId, AlgebraError> {
    let df = diff(g, f, var)?;
    let df = simplify_poly_expr(g, df)?;
    let x = g.intern(Op::Var(var));
    let ratio = g.div(f, df);
    let step = g.sub(x, ratio);
    simplify(g, step)
}

/// Options bounding deterministic Newton-Raphson root finding (`options-struct`, rule 83).
#[derive(Clone, Copy, Debug)]
pub struct NewtonOpts {
    pub max_iters: u32,
    pub tol: f64,
}

impl Default for NewtonOpts {
    fn default() -> Self {
        Self { max_iters: 32, tol: 1e-12 }
    }
}

/// Named result of [`eval_newton`] (`newtypes-and-named-returns`, rule 85).
#[derive(Clone, Copy, Debug)]
pub struct NewtonResult {
    pub root: f64,
    pub residual: f64,
    pub iterations: u32,
    pub converged: bool,
}

/// Solve `f(var) = 0` deterministically via exact-derivative Newton-Raphson (`diff(f, var)`),
/// keeping all other variables in `env` fixed.
pub fn eval_newton<A: Allocator + Copy>(
    g: &mut ExprGraph<A>,
    f: ExprId,
    var: VarId,
    env: &[f64],
    initial_guess: f64,
    opts: NewtonOpts,
) -> Result<NewtonResult, AlgebraError> {
    let v_idx = u32_to_usize(var.0);
    if v_idx >= env.len() {
        return Err(AlgebraError::UnknownVar { var, env_len: env.len() });
    }
    let df = diff(g, f, var)?;
    let df = simplify_poly_expr(g, df)?;
    let storage = Erased::new(g.alloc());
    with alloc = storage.handle() {
        let mut cur_env = cap::Vec::new();
        cur_env.reserve_exact(env.len().min(crate::INITIAL_CAPACITY));
        for &v in env {
            cur_env.push(v);
        }
        let mut x = initial_guess;
        for iter in 0..opts.max_iters {
            if let Some(slot) = cur_env.get_mut(v_idx) {
                *slot = x;
            }
            let fx = g.eval(f, cur_env.as_slice())?;
            if !x.is_finite() || !fx.is_finite() || !opts.tol.is_finite() || opts.tol < 0.0 {
                return Ok(NewtonResult { root: x, residual: fx, iterations: iter, converged: false });
            }
            if blaze_math::abs(fx) <= opts.tol {
                return Ok(NewtonResult { root: x, residual: fx, iterations: iter, converged: true });
            }
            let dfx = g.eval(df, cur_env.as_slice())?;
            if !dfx.is_finite() || dfx == 0.0 {
                return Ok(NewtonResult { root: x, residual: fx, iterations: iter, converged: false });
            }
            // Multiplying f by a small constant leaves the Newton step unchanged.
            // Reject a nonrepresentable update or a fixed point outside tolerance.
            let next = x - fx / dfx;
            if !next.is_finite() || next == x {
                return Ok(NewtonResult { root: x, residual: fx, iterations: iter, converged: false });
            }
            x = next;
        }
        if let Some(slot) = cur_env.get_mut(v_idx) {
            *slot = x;
        }
        let fx = g.eval(f, cur_env.as_slice())?;
        let converged = x.is_finite() && fx.is_finite() && opts.tol.is_finite() && blaze_math::abs(fx) <= opts.tol;
        Ok(NewtonResult { root: x, residual: fx, iterations: opts.max_iters, converged })
    }
}
