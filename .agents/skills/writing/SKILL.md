---
name: writing
description: Load when editing docs, scripts, agent instructions, diagnostics, progress displays or standalone reports.
---

# Docs and scripts

Use the [checker header](../../../scripts/src/bin/docs.rs) for front matter.
A partial or unwired plan needs existing `built` paths and `## Today` or
`## Where it stands` among its first two second-level headings.
Preserve dated events when repairing links in records.

```sh
blaze run -q -p scripts --bin docs -- check
blaze run -q -p scripts --bin docs -- write
```

Use `write` for a stale index. Review [the index](../../../docs/README.md) and
[plan exceptions](../../../tools/ratchets/plan-frontmatter.txt), then check again.
`zig build check` rejects Python and shell files (`dev rules`). A new tool is a command in
`tools/dev/`, in Zig. The older ones in `scripts/src/bin/` follow
[script input](../../../crates/blaze-script/src/input.rs) for one object inline,
by path or from stdin with `-`. Reject unknown, missing or mistyped fields by name.

## Agent instructions

Written for the model that maintains the repo, per [Audience](../../../AGENTS.md#audience):
terse, searchable, one home per fact.
Put a missing fact in the tool result where the agent needs it. For a task-specific
procedure, name the trigger in the skill description and check incoming anchors
when renaming headings. In worker briefs, agree on shared signatures and invariants,
identify each shared helper's home and the [switch](../../../tools/switches.txt) the change
opens or closes. Name the check and request changed paths, evidence and unresolved questions.

## Terminal output

- In [diagnostic frames](../../../crates/blaze-report/src/frame/), group downstream failures
  under the primary span and count skipped items. Parse the remedy in `frame::fix_box`
  with the real parser. Measure wrapping with `styled_rows` and cover narrow terminals
  alongside machine lines, which must stay unwrapped and free of terminal escapes.
- Decide `live` and `alt_screen` at the command boundary using [caps.rs](../../../crates/blaze-screen/src/caps.rs).
  Gate transient status on [RUN_QUIET_MS](../../../crates/blaze-screen/src/run_line.rs).
  Erase it before diagnostics or child handoff. Test pipes, cache hits and wide graphemes.

## Standalone reports

Link observations to code or traces. If two explanations survive, name the test
that distinguishes them. Use one scale with exact values and label estimates.
Embed data, styles and controls in one file. Keep the conclusion visible without
interaction and check offline, keyboard-only and narrow-screen use.
