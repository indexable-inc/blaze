---
status: record
summary: "Marking functions as async splits a language in two, and the split spreads to every caller."
date: 2026-12-23
---
<!--
url: https://journal.stuffwithstuff.com/2015/02/01/what-color-is-your-function/
author: Bob Nystrom
year: 2015
principles: [3, 4]
stance: partly
-->
# What Color is Your Function?

When some functions are asynchronous, they are called differently, only their own kind can call
them, and helpers that take a function must exist twice. `await` makes the calls nicer and leaves
the split. Languages where a whole call stack can be suspended, such as Go, do not have it.

The Blaze edition [drops `async` and `await`](../../../compiler/design/edition.md#what-the-edition-removes). A
wait in bstd is an ordinary call that [takes the task's
context](../../runtime/std.md#tasks-and-waiting), so there is one version of each function.

The article is glad when the difference disappears from view. Blaze keeps it as a fact: whether a
function can block is an [effect](../../../compiler/src/rust/mono/effects/reach.zig) that a tool can print and an
author can forbid. A colour that you can ask about, and that needs no second API, is worth having.
