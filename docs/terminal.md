---
status: plan
phase: unstarted
date: 2026-12-23
summary: "Show progress while a build runs and give the terminal back to the program before it starts."
---
# A terminal view for builds

Make progress a [view of session events](plan/design/session-layers.md).
The same build should give the same answers and use the same cache keys
regardless of terminal size or whether anyone watches.

## While a build runs

Show the longest running units first so rows keep their place. Give each
unit's stage, elapsed time and how many tasks wait on it. Show a function
name when only a few tasks remain or a function takes over two seconds.

Reserve a third of the terminal height, between four and twenty rows.
Count overflow in one row. Leave the last row and column alone to avoid
scrolling. The bottom line shows the phase, completed and total units,
running count and elapsed time. After ten seconds without a completion,
replace the bar with the wait and its cause.

Redraw on a change or once a second for timers. Erase each row separately.
Clearing to the end of the screen can copy the whole frame into tmux history.

## What stays

Keep warnings and diagnostics. A cached run should leave only the program's
output. For an edit, name what changed and what had to be rebuilt. Summarize
a large build by units built and reused. Show each test failure as it happens.
End with counts of selected, run, failed, ignored and cached tests so a run
that skipped work cannot look like a pass.

Clear progress before the program starts. Let it inherit the terminal
directly because a pipe can change its behavior. Restore terminal modes
before reporting a failure or signal and preserve the program's exit status.
Give a successful run a footer only after a second or on request. Start
the footer on its own line even if the program omitted a final newline.

## Rich text and the palette

Use a glyph and word for every distinction conveyed by color. Send no
terminal controls or footer to a pipe. Keep stdout for program output
or structured results. For a long build, write a progress line to stderr
every ten seconds and end with a summary that distinguishes incomplete
work from a rejected program.
