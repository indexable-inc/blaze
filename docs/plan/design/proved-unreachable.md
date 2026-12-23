---
status: plan
summary: "Require a proof for an unreachable site and use it to exclude dead panic paths."
date: 2026-11-12
phase: unstarted
---
# Proved unreachable

Accept an explicit unreachable assertion only if the compiler proves no path
reaches it. Give one error per unproved site with the missing condition and the
last branch that admits the path. No lint level can waive the obligation.
Keep a panic as the runtime meaning so a missed check cannot introduce undefined
behaviour. Leave Rust's ordinary `unreachable!()` alone.

Share the proof with panic checking and optimization. Analyze the flow graph
before optimization so acceptance stays the same in every profile. Discharge
a panic only if its block is unreachable or its safety condition holds on every
incoming path. For example, a test of one index cannot justify another index.

## Facts that survive

Track values, lengths, variants and comparisons on each edge. Intersect facts at
joins and widen changing bounds at loop heads. Forget unknowns when their defining
instruction runs again. Forget facts about mutable storage after an aliasing write,
drop or unknown call. Keep metadata carried by a reference itself.

Use exact linear forms for sums, differences and constant multiples only where the
result fits or a checked operation has passed its overflow check. Otherwise keep
the wrapped expression distinct. For a nonnegative dividend and positive constant
divisor, bound the quotient by the remainder rule. This should prove the midpoint
of a binary search stays below the upper bound whenever the interval is nonempty.

Use contracts for calls. Prove preconditions at the caller and admit postconditions
only with evidence. Bound block visits and arithmetic search separately. Exhaustion
leaves the site unproved. Record the origin of each fact and each inference so Lean
can replay a discharge.

## Controls

Compare successful proofs with execution under both overflow policies, including
zero and the largest integer. Change the guarded slice, clear it before use, start
the search one past the end or supply a false postcondition. Each must expose the
lost guarantee.

## Typed holes

A `todo!()` remains unfinished even on a dead path. Show the required type and
in-scope bindings that fit. Warn locally and reject non-test holes at the merge
gate. A reached hole should fail its job with the function and source location.
