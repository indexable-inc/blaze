---
name: writing
description: Docs, scripts, agent instructions, tool output, diagnostics, progress displays or standalone reports.
---

# Docs and scripts

- Give each doc [front matter](../../../compiler/tools/dev/doc_index.zig). A partial or unwired plan needs existing `built` paths (link to the file or a file inside the directory, or name the path in backticks), and `## Today` or `## Where it stands` among its first two second-level headings. Keep dated events in records when you fix links.
- Run `dev docs check`. If the list of [exceptions](../../../compiler/tools/dev/plan-frontmatter.txt) is stale, run `dev docs write`. There is no stored index: `dev docs WORD` finds a page.
- `zig build check` runs `dev rules`, which rejects a new Python or shell file ([what to write instead](../../../AGENTS.md#evolve)).

## Agent instructions

- Write an instruction only if it changes what the reader does. Cut general knowledge and repetition. See [Audience](../../../AGENTS.md#audience).
- Put a fact that is needed at one moment into the result of the tool used at that moment. Put a claim that a machine can check into `.agents/know.md`, with its check.
- Name a skill's triggers in its description. Look for incoming anchors before you rename a heading.
- Turn a long URL that repeats into a Markdown reference link, defined in the same file. Keep a one-off link inline.
- For worker briefs see [coordinate workers](../landing/SKILL.md#coordinate-workers).

## Terminal output

- Keep tool output short, stable and complete. End it with the next command.
- Let [diagnostic frames](../../../packages/report/src/frame/) group downstream failures under the primary span and count what they skip. Parse `frame::fix_box` remedies with the real parser. Test `styled_rows` on narrow terminals. Never wrap machine lines or put escapes in them.
- Decide `live` and `alt_screen` at the command boundary. Show transient status only when a run takes noticeably long. Erase it before a diagnostic or a child process. Test pipes, cache hits and wide graphemes.

## Standalone reports

Link each observation to code or a trace. Where explanations compete, name a test that tells them apart. Use one scale, exact values and labeled estimates.
Put data, styles and controls in one file. Show the conclusion without interaction. Check it offline, by keyboard only and on a narrow screen.
