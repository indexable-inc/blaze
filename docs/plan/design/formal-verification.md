---
status: plan
summary: "Connect Lean models to checked native bodies and validate each lowering."
date: 2026-11-10
phase: partial
built: [tools/lean/Blaze/Mir]
---
# From checked code to a proof

## Today

See `tools/lean/Blaze/Mir`.

The [Lean model](../../../tools/lean/Blaze/Mir) states properties of
its own definitions. Applying a theorem to a program requires a checked
connection to that program. A proof about a frozen model alone cannot
establish that the implementation still matches it.

Use simulation broadly and proofs for small, stable cores. Lean's kernel
can check proof terms independently of the search that found them.
The longer-term targets include separation logic, weak memory and crash
recovery, which need more than first-order arithmetic.

## Connect each instance

1. Translate borrow-checked control flow before optimization. Start with
   safe sequential code. Preserve panic, overflow mode, pointer width,
   divergence and the distinction between undefined behavior and a panic.
   Refuse operations outside the model.
2. Lower typed contracts once. Emit the model, statement and named proof
   reference together. Ask authors for a proof term beside the source.
   A restatement could drift from the contract.
3. Require kernel acceptance and audit every axiom. Report dependencies
   on library models and imported assumptions. Decide whether to allow
   native evaluation per theorem, since it adds the compiler to the
   trusted base.
4. Key translation on behavior, target layout, overflow and panic settings,
   translator and library model versions and callee contracts. Key proofs
   on the generated module, imports, proof, Lean and library pins,
   resource limits and allowed axioms. Refuse conflicting verdicts.

Validate each optimization against its input and output. A theorem about
a reference pass also requires checking that the actual output equals
the reference result. For lowering, relate structured values to bytes by
layout and pointers to addresses with allocation provenance. Machine
code generation and linking remain trusted until separately checked.

## Extend the model

- Add heap permissions, bytes and [separation logic](https://github.com/leanprover-community/iris-lean)
  for safe wrappers around unsafe code. First prove that live arena
  allocations are aligned, disjoint and in bounds through growth and reset.
- Model sequentially consistent atomics first. Refuse mixed orderings
  until a weak memory model covers them. Check that a concurrent move
  can never reduce a published flush position.
- Model durable writes with [crash framing](https://github.com/mit-pdos/perennial).
  Include rename before data reaches disk, partial flush failures and
  dirty mapped pages. Replay simulated traces against a real kernel to
  catch mistakes shared by proof and simulator.
- For derivatives, generate executable and [Lean rules](../../../tools/lean/analysis)
  together and compare against dual-number evaluation. Test minimum
  signed exponents where subtracting one can wrap. A theorem over the
  reals leaves floating-point rounding, graph rewrites and lowering open.
