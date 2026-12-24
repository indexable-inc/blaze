# From checked code to a proof

## Today

The [Lean model](Blaze/Mir) states properties of
its own definitions. Applying a theorem to a program requires a checked
connection to that program. A proof about a frozen model alone cannot
establish that the implementation still matches it.

Use simulation broadly and proofs for small, stable cores. Lean's kernel
can check proof terms independently of the search that found them.
The longer-term targets include separation logic, weak memory and crash
recovery, which need more than first-order arithmetic.

## The optimizer's rewrites

[`words.rules`](/compiler/src/learned/words.rules) and, for the lanes of vectors,
[`vectors.rules`](/compiler/src/learned/vectors.rules) are the only places where a rewrite is written. The compiler
makes its matcher of their lines while it is compiled. Lean reads the same lines and proves each one for all values at
8, 16, 32 and 64 bits. The compiler applies those of words at 64.

```sh
(cd packages/proofs && lake build BlazeIr)
(cd compiler && zig run samples.zig) | (cd packages/proofs && lake env lean --run BlazeIr/Compare.lean)
```

From the root of the repository. The first takes 15 s and names a line that is wrong, with values that refute it,
or that it cannot prove. Most new lines need nothing else. For the others add a fact to
[Lemmas.lean](BlazeIr/Lemmas.lean).

A rewrite is a refinement: where the left side is allowed and gives a value, the right side is allowed and gives
the same. `udiv`, `sdiv` and `urem` are partial (a zero divisor, and the least number by -1), and so is a number
in a field of half a word, or a shift of vectors by a number that is 0 or the width. All else is total, and there
the refinement is equality.

- **Proved**: every line under its guard, the guard as the compiler tests it. The operations whose operands the
  matcher swaps are commutative, and those whose results count as 0 or 1 give nothing else. What `mask` in
  `vector_rules.zig` takes for a mask is one. The lines that are marked `wrong` are refuted.
- **Tested**: that [Meaning.lean](BlazeIr/Meaning.lean) means what `meaning.zig` and the two tables compute. Both run on
  some 8 million values: every pair of bytes for each operation, and chosen words at the other widths. The run also
  compares the rules as each side read them, and has to find every planted mistake.
- **Trusted**: Lean's kernel with `propext`, `Classical.choice` and `Quot.sound`. The matchers and the
  builders beside the tables, with the facts about constants and flags that the pass gives them. That Zig's `mask`
  is written as the proof says, that a pass uses a rule of words only on words, and that the generated machine code
  does what the operations mean.

A rule that is not in a table yet can be asked about in a file, one on each line, in the notation of
[`tried.zig`](/compiler/src/ir/opt/tried.zig). The answer is `proved` for all words of 64 bits, `refuted` with values,
or `open` with what is left to prove. 50 rules take 5 s.

```sh
(cd packages/proofs && lake build BlazeIr.Commands && lake env lean --run BlazeIr/Trials.lean FILE)
```

That Lean reads this notation as `tried.zig` does is known by reading both, not by a comparison.

`bv_decide` proved 93 of the first 101 lines for words at 64 bits without help. We do not use it: it adds an axiom
that trusts compiled code, and its proofs hold at one width.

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
- For derivatives, generate executable and [Lean rules](analysis)
  together and compare against dual-number evaluation. Test minimum
  signed exponents where subtracting one can wrap. A theorem over the
  reals leaves floating-point rounding, graph rewrites and lowering open.
