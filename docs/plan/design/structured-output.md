---
status: plan
summary: "Let a reader expand a failure to see all blocked work and the rule that stopped it."
date: 2026-11-04
phase: partial
built: [packages/report]
---
# Explaining a failure

## Today

See `packages/report`.

Connect [reports](../../../packages/report/src/lib.rs) to the session.
Keep each failure as a queryable value with its facts, proposed fixes and
causes. Let a caller ask for a rule's explanation or a package's last
failure without rerunning the build.

## Build scripts

Attribute a report to the script that emitted it. Take the list of blocked
packages from the dependency graph. A script cannot know all its consumers.

Show up to three names in a terminal summary and let the reader expand
the full list. Keep all names in the underlying result so tools never
have to recover them from terminal text.
