---
status: plan
summary: "Fold equal native functions to a fixed point while preserving observable identities."
date: 2026-11-02
phase: unstarted
---
# Identical code folding

[Rust function pointers](https://doc.rust-lang.org/std/primitive.fn.html)
can compare equal for distinct functions. Foreign callers may rely on
distinct exported addresses. Keep exported functions, entry points,
replaceable live slots, instrumented functions and statics separate.
Sharing counters or an edit slot would couple independent functions.

Group equal code with equal relocation targets. Include unwind handlers,
line tables when present and any control-flow integrity type identifier.
Check equality after hashing. Keep the first copy in layout order and
redirect references in code, data and unwind records.

Two callers can become equal after their callees fold. Rehash changed
records until no group merges. Every successful round removes a record,
so more than the input count plus one rounds signals an error.
