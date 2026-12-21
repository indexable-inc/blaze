---
name: design-ux
description: Load when designing diagnostics, terminal progress or standalone web reports.
---

# Reports and progress

For harness windows use [flecs-ui](../flecs-ui/SKILL.md).
The terminal helpers below belong to the Rust crates under `crates/`.

## Diagnostics

Work in [blaze-report/src/frame/](../../../crates/blaze-report/src/frame/).

- Lead with the failing subject and primary span. Group downstream failures under
  their cause and give a count of skipped items.
- Render a copyable remedy with `frame::fix_box`. Test the proposed command or
  manifest edit against the actual parser.
- Use `Pen::code` for identifiers and `Pen::inline_rich` for mixed prose in `text.rs`.
  Keep line numbers and punctuation dim. Reserve strong color for severity and the fix.
- When changing `draw.rs` wrapping, measure styled rows with `styled_rows`.
  Extend the narrow-width and machine-line cases in `tests.rs`.
  Keep machine output free of decoration, wrapping and terminal escapes.

## Live output

Use [blaze-screen/src/](../../../crates/blaze-screen/src/) for terminal state.

- Decide whether to draw with `live` and `alt_screen` in `caps.rs` at the command boundary.
  Keep pipes quiet and preserve scrollback on exit.
- Gate temporary run status on `RUN_QUIET_MS` in `run_line.rs` (150 ms).
  Erase it before diagnostics or handing the terminal to a child.
- Cover cache hits, failures, pipes and wide graphemes alongside the remote tests in that file.

## Standalone web reports

Follow [the report guide](../explain/SKILL.md) for comparisons and offline checks.
Link references to stable item anchors. Put full signatures and secondary details
in expandable sections. Label outcomes in text so color is optional.
