---
status: plan
phase: unwired
built: [packages/lir/src/pgo.rs]
summary: Use observed hot calls to choose native specializations and background compilation.
date: 2026-11-22
---
# Profile-guided specialization

## Today

See `packages/lir/src/pgo.rs`.

The [profile tables](../../../packages/lir/src/pgo.rs) can rank hot bodies.
The native compiler still needs to connect those choices to code generation.

## Which code to compile

Start with static estimates for loops and cold paths. Merge samples across runs with
exponential decay so old workloads lose influence. Use the same profile for ahead-of-time
builds and for ranking loops to recompile in the background. Include the chosen tier
and profile inputs in the code key.

When one constant argument dominates a hot call, clone the callee for that value.
Keep the generic call for all other values. Compare code size and instructions
against ordinary inlining before keeping a specialization.
