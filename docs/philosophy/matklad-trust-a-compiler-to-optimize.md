---
status: record
summary: "Optimizers are dependable inside one function on local values, and you must arrange the rest."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2023/04/09/can-you-trust-a-compiler-to-optimize-your-code.html
author: Alex Kladov (matklad)
year: 2023
principles: [3, 5]
stance: partly
-->
# Can You Trust a Compiler to Optimize Your Code?

A compiler sees one function at a time and reasons well about locals and poorly about memory.
Inlining and splitting structs into locals widen its view. It will not change your data layout.
Rewriting a loop to work on blocks with no early exit makes it use vector instructions, eight times
faster in the example.

Blaze agrees that layout is the author's job, and gives columns and [portable
vectors](../plan/design/simd.md) to write it with.

The author checks the result by reading assembly or timing it. That knowledge is lost when somebody
edits the loop. Blaze plans a [report](../plan/design/vecreport.md) that names the loops left scalar
and the checks that survived; the first prototype was removed and it is not built today.
