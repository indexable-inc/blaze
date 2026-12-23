---
status: record
summary: "Capturing code instead of its value makes short queries, and makes some names ambiguous."
date: 2026-12-23
---
<!--
url: https://adv-r.hadley.nz/evaluation.html
author: Hadley Wickham
year: 2019
principles: [3, 4]
stance: partly
-->
# Advanced R: Evaluation

An R function can receive the code of its argument along with the place it was written, then
evaluate it with a table's columns in scope. That gives `filter(df, x > 2)` with no quoting. The
book is frank about the cost: `x` may be a column or a variable, and a reader cannot tell without
knowing the table. Two prefixes exist to say which one is meant.

Blaze has the same goal. `ls("src").where(.size > 10k)` passes a closure whose [code a library can
read](../../../compiler/src/rust/flow/quoted-code.md), so a planner can test names before it opens files.

The leading dot removes the doubt. `.size` is always the row and `size` is always a variable, so
nobody looks at the table to find out. The closure is also type-checked as usual, and it runs
unchanged if no library reads it.
