---
status: plan
summary: "Key optimized code on the precise callee facts that justify each rewrite."
date: 2026-11-10
phase: unstarted
---
# Facts an optimization relies on

A proof that holds for one root's closed set of callers may fail when
another caller supplies a different trait object. A reusable summary
must leave open, indirect and unchecked calls unknown.

Give each item one record of inferred, declared and trusted facts. Keep
diagnostic witnesses separate. A pass asks which facts justify a rewrite
and gets their identities or a refusal. Start with inferred facts on
direct Rust calls. A declaration that a lint can silence gives no license
to optimize. Count trusted claims separately.

- Remove a cleanup edge only when the call cannot unwind. Keep unwind
  tables for backtraces even then.
- Reuse a pure call's result for an immediate repeat with the same
  scalar arguments. The first call returned. To discard the first call
  or hoist it above a guard also prove it returns and cannot panic.
- Use a proved contract to remove a redundant range check. A written
  assertion alone cannot justify its own removal.

Key the caller on the item and stable tag of each fact it used. Carry
those dependencies through inlining. A leaf that starts to panic should
invalidate exactly the callers whose proofs or emitted code depended
on its old behavior. Stronger facts alone need no recompilation.

Store summaries beside bodies so each owner computes them once. Decide
whether to record a generic body's outstanding bounds so each instance
can combine records without walking the call graph again.

For program-lifetime storage, derive eligibility from field shape and
absence of destructors. Build an arena for those values on
[branded offsets](../../../packages/own/src/arena_ptr.rs). Offer a
`could_be_ref32` fix only for a private field whose initializers all
obtain the reference from such an offset.
