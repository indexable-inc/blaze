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

`fold.zig` does this for whole programs, for both machines. It works the
other way around: functions with equal code start as one group, and a round
takes a group apart when its functions call functions of different groups.
Functions that call each other in a circle then fold as well. The result
holds only once a round changes nothing.
