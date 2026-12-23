---
name: writing
description: Docs, scripts, agent instructions, diagnostics, progress displays or standalone reports.
---

# Docs and scripts

- [Front matter](../../../scripts/src/bin/docs.rs). Partial or unwired plans need existing `built` paths and `## Today` or `## Where it stands` among the first two second-level headings. Preserve dated events in records when fixing links.
- Run `blaze run -q -p scripts --bin docs -- check`. Stale index → `blaze run -q -p scripts --bin docs -- write`. Review [index](../../../docs/README.md) and [exceptions](../../../tools/ratchets/plan-frontmatter.txt), then recheck.
- [New tool rules](../../../AGENTS.md#code) apply via `dev rules` in `zig build check`. Existing `scripts/src/bin/` use [script input](../../../crates/blaze-script/src/input.rs) for one object inline, by path or stdin (`-`). Reject unknown, missing and mistyped fields by name.

## Agent instructions

- Repeated long URLs → descriptive Markdown reference links with definitions in the same file. Keep one-off links inline.

- Follow [Audience](../../../AGENTS.md#audience). Put missing facts in tool results. Name skill triggers in descriptions. Check incoming anchors before renaming headings.
- Worker briefs specify shared signatures, invariants, helper homes, [switch](../../../tools/switches.txt) opened or closed and verification command. Request changed paths, evidence and unresolved questions.

## Terminal output

- [Diagnostic frames](../../../crates/blaze-report/src/frame/) group downstream failures under primary span and count skips. Parse `frame::fix_box` remedies with the real parser. Test `styled_rows` on narrow terminals. Machine lines stay unwrapped without escapes.
- Decide `live` and `alt_screen` at command boundary via [caps.rs](../../../crates/blaze-screen/src/caps.rs). Gate transient status on [RUN_QUIET_MS](../../../crates/blaze-screen/src/run_line.rs). Erase before diagnostics or child handoff. Test pipes, cache hits and wide graphemes.

## Standalone reports

Link observations to code or traces. Name a discriminating test for competing explanations. Use one scale, exact values and labeled estimates.
Embed data, styles and controls in one file. Keep conclusion visible without interaction. Check offline, keyboard-only and narrow screens.
