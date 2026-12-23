---
status: record
summary: "Bugs and expected failures need two mechanisms, and only expected failures belong in a signature."
date: 2026-12-23
---
<!--
url: https://joeduffyblog.com/2016/02/07/the-error-model/
author: Joe Duffy
year: 2016
principles: [3, 6, 7]
stance: partly
-->
# The Error Model

A failed network call is expected, and the caller should handle it. A bad index is a bug, and
nothing in the program can recover from it. Midori ended the whole small process on a bug, running
no more of its code. Expected failures were typed exceptions, declared on the function and marked at
the call. Preconditions were part of the signature and always checked unless the compiler proved
them.

Blaze makes the same split. Expected failures are [exact error sets](../../../compiler/design/error-sets.md),
preconditions are [contracts](../../../compiler/design/contracts.md), and a panic [ends one
task](../../runtime/std.md#tasks-and-waiting), not the program.

Midori kept abandonment out of the signature. Blaze counts `panic` as an
[effect](../../../compiler/src/rust/mono/effects/reach.zig), because a reader who sees one function should learn that
too.
