---
status: plan
summary: "Check that promises in doc comments have evidence and agree with compiler facts."
date: 2026-11-13
phase: unstarted
---
# Claims

Prefer a checked attribute or contract whenever the compiler can decide a
promise. Keep caller obligations in `# Safety`. For each remaining promise in
`# Guarantees` or `# Invariants`, require one of these endings.

- `Evidence:` with a link to a test, simulation or oracle, or a named theorem.
- `Unverified:` with the reason.

Resolve private tests in their module, including test configurations. Check
that a linked test reaches the function or constructs the type within two
calls in the crate. Derive the evidence level from its target.

Reject a contradiction only when the compiler establishes the opposite.
An unknown foreign call leaves the promise open. Warn when a checked
attribute can replace a sentence. Limit prose detection to unconditional
claims about the whole item. “Never allocates after startup” makes a
different promise from “never allocates.”
