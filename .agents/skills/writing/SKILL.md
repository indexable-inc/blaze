---
name: writing
description: Docs, scripts, agent instructions, tool output, diagnostics, progress displays or standalone reports.
---

# Docs and scripts

- Give each doc [front matter](../../../scripts/src/bin/docs.rs). A partial or unwired plan needs existing `built` paths, and `## Today` or `## Where it stands` among its first two second-level headings. Keep dated events in records when you fix links.
- Run `blaze run -q -p scripts --bin docs -- check`. If the index is stale, run `blaze run -q -p scripts --bin docs -- write`, review the [index](../../../docs/README.md) and the [exceptions](../../../tools/ratchets/plan-frontmatter.txt), then check again.
- `zig build check` runs `dev rules`, which rejects a new Python or shell file ([what to write instead](../../../AGENTS.md#evolve)). The existing `scripts/src/bin/` take one object through [script input](../../../crates/blaze-script/src/input.rs): inline, by path or from stdin (`-`). Reject unknown, missing and mistyped fields by name.

## Agent instructions

- Write an instruction only if it changes what the reader does. Cut general knowledge and repetition. See [Audience](../../../AGENTS.md#audience).
- Put a fact that is needed at one moment into the result of the tool used at that moment. Put a claim that a machine can check into `.agents/know.md`, with its check.
- Name a skill's triggers in its description. Look for incoming anchors before you rename a heading.
- Turn a long URL that repeats into a Markdown reference link, defined in the same file. Keep a one-off link inline.
- For worker briefs see [coordinate workers](../landing/SKILL.md#coordinate-workers).

## Terminal output

- Keep tool output short, stable and complete. End it with the next command.
- Let [diagnostic frames](../../../crates/blaze-report/src/frame/) group downstream failures under the primary span and count what they skip. Parse `frame::fix_box` remedies with the real parser. Test `styled_rows` on narrow terminals. Never wrap machine lines or put escapes in them.
- Decide `live` and `alt_screen` at the command boundary with [caps.rs](../../../crates/blaze-screen/src/caps.rs). Show transient status only after [RUN_QUIET_MS](../../../crates/blaze-screen/src/run_line.rs). Erase it before a diagnostic or a child process. Test pipes, cache hits and wide graphemes.

## Standalone reports

Link each observation to code or a trace. Where explanations compete, name a test that tells them apart. Use one scale, exact values and labeled estimates.
Put data, styles and controls in one file. Show the conclusion without interaction. Check it offline, by keyboard only and on a narrow screen.
