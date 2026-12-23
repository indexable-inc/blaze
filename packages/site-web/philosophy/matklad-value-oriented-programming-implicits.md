---
status: record
summary: "If references may not be stored, data uses indexes, and then traits need a context to work."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2023/05/02/implicits-for-mvs.html
author: Alex Kladov (matklad)
year: 2023
principles: [2, 3]
stance: agree
-->
# Value Oriented Programming Needs Implicits?

Limiting references to function arguments keeps most of what borrowing gives, with a much simpler
check. Programs then relate things by index, and an index alone cannot be compared or printed: you
also need the table it points into. The author suggests passing such operations as values that the
compiler fills in.

Blaze plans both halves. A signature could say how a function uses a value
([edition](../../../compiler/design/edition.md)), and `using` and `with` pass a context by type, while a named
impl can be [chosen by scope](../../../compiler/design/contextual-traits.md).

The author is brief about what can go wrong. A sorted set built with one order and searched with
another gives wrong answers, so Blaze makes the chosen impl part of the type.
