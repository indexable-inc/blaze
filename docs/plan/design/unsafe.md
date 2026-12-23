---
status: plan
summary: "Check undefined behavior in the native interpreter and instrument native code for sanitizer and fuzz runs."
date: 2026-10-29
phase: unstarted
---
# Detect undefined behavior

Run tests under an interpreter that checks Tree Borrows, alignment, initialization,
offsets, valid values, use after free and leaks. Use vector clocks to detect races
on each explored interleaving. Report the operation and the violated condition.
A passing run covers only the paths and schedules it explored.

Add address, thread and memory sanitizer instrumentation to native code generation.
Use coverage feedback with the address sanitizer to fuzz parsers of untrusted bytes,
including store records, object files and archives. Compare each unsafe fast path
with a safe implementation on the same inputs.
