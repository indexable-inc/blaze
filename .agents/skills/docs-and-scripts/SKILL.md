---
name: docs-and-scripts
description: Load when editing repository docs, writing Rust scripts or exposing a tool to agents.
---

# Maintain docs

Use the [checker header](../../../scripts/src/bin/docs.rs) for the exact front matter.
Give each authored document under `docs/` a one-line `summary` and a `status`.

- `current` describes working code. Update links, anchors, paths and settings with the code.
- `plan` needs a date and phase. List missing paths under `unbuilt`.
  For `partial` or `unwired`, list existing paths under `built` and put
  `## Today` or `## Where it stands` among the first two second-level headings.
  Promote a finished plan to `current` or remove it.
- `record` preserves the dated account. Repair broken file links without rewriting events.
- `superseded` needs a date and a relative `superseded_by` link.

Run `blaze run -q -p scripts --bin docs -- check` from the repository root.
If the index is stale, run `blaze run -q -p scripts --bin docs -- write`.
Review both [the index](../../../docs/README.md) and
[the plan exceptions](../../../tools/ratchets/plan-frontmatter.txt), then check again.

## Write a repository tool

Add Rust binaries in `scripts/src/bin/`. The docs check rejects Python files
and any attempt to restore the old allowlist.
For structured arguments, follow [the script input example](../../../crates/blaze-script/src/input.rs).
Accept one object inline, by file path or from standard input with `-`.
Reject unknown, missing or mistyped fields by name.
Return a typed result from the shared operation. Render it separately for terminals
so programmatic callers never have to parse formatted text.
