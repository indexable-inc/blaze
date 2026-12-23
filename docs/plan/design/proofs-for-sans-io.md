---
status: plan
summary: "Connect Lean proofs to current state machines and check that real drivers stay within their models."
date: 2026-11-13
phase: partial
built: [packages/core/lean, tools/lean/Blaze/Threads.lean, packages/core/src/world]
---
# Proofs beside simulation tests

## Today

The [lock and wait proofs](../../../packages/core/lean) use frozen definitions.
Their agreement with current Rust remains open. Keep deterministic simulation
tests even after proving the models. A driver or the compiler can break an
assumption that holds inside the proof.

## What to prove

For every input, a theorem function must return true with some finite fuel.
A panic or divergence fails the obligation. Prove the initial state well formed,
show that each allowed answer preserves it, then derive the desired property
by induction. Quantify over all allowed answers, including completion order,
failures and crash effects. A generator alone can silently omit a case.

For every allowed disk cut, recovery must preserve both the invariant and all
durable promises. Cover full disks, short reads, modes, links, locks and rename
during sync. For a barrier across files, keeping any later change requires
keeping everything the barrier covered.

For code that reaches an atomic, wait or wake, generate continuations after each
shared operation. Carry the choice of memory model through calls and closures.
Refuse mixed models. For a weak-memory proof over several cells, prove that
message ids are unique and below the next id and that each cell's newest
message can still accept a read-modify-write.

## How to detect a bad model

- Give every real driver a conformance test that checks the observed answers against
  the world's allowed responses. Include network and process effects.
- Compare the full results of generated Lean and compiled functions on identical
  inputs until translation and lowering are validated.
- Keep a planted fault and a witness that violates each invariant. A statement
  that survives its fault may be vacuous.

## Checking changes

Generate models from production theorem roots. Resolve concrete calls as in code
generation. Report unsupported constructs, broken translations, open goals and
accepted proofs separately. An accepted proof must use no placeholders and only
the allowed Lean axioms. Cancellation leaves the check incomplete.

Run tactics confined with the pinned toolchain read-only, no network and a writable
output directory. Supply exactly the keyed texts. Cache accepted runs by Lean release,
module text and import keys. Recheck dependent proofs when a model changes.
