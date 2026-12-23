---
status: plan
summary: "Differentiate checked functions before CPU and GPU lowering."
date: 2026-11-02
phase: partial
built: [packages/algebra/src/lib.rs, packages/gpu-emit/src/diff.rs]
---
# Differentiate a function

## Today

Connect `packages/algebra/src/lib.rs` and `packages/gpu-emit/src/diff.rs` to the native
compiler so ordinary functions and [kernels](gpu/plan.md) can request derivatives.

## Automatic derivatives

Transform the checked, monomorphized body before target lowering. Keep types and
source locations for both the forward product with a direction and the reverse
product with an output gradient.

Reverse mode records values needed on the way back through loops and branches.
Use frame storage on CPU. On GPU bound the tape in thread or workgroup memory
at compile time. Name the loop if its bound cannot be proved. Show where the
compiler chose to recompute values instead.

Allow a custom derivative for a call and an explicit stop to gradient propagation.
An unknown call or raw pointer access needs an error at the use. Never infer a
constant derivative from a missing rule.

## Symbolic derivatives

Lift pure functions on scalars, fixed arrays and vectors when loop counts are
constant and both arms of each branch can safely run. If a requested symbolic
derivative cannot be formed, report the first obstruction at its source.
At a point without a derivative require an explicit subgradient or report the
operation and point.

Expose the simplified derivative, Hessian or Jacobian together with the rewrite
conditions, target costs and any exhausted fuel. Preserve IEEE rounding unless
the caller permits algebraic rewrites. Test each rule over its stated domain.
