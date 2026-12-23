---
status: record
summary: "Small syntax choices that make code easy to search and easy to parse add up."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2025/08/09/zigs-lovely-syntax.html
author: Alex Kladov (matklad)
year: 2025
principles: [3]
stance: partly
-->
# Zig's Lovely Syntax

The author praises choices that serve a reader with a search tool: `.x =` finds every write of a
field, `fn name` finds a function, control flow is always a keyword, and names are never brought in
unseen. Fewer features need less syntax. An odd form is fine if it is good, because people get used
to it.

Blaze takes the leading dot: `.Foo` and `.{ a: 1 }` leave out a type [where it is already
known](../../../compiler/design/edition.md#omitted-types), and an unknown one is refused. The edition also
plans to make glob imports an
[error](../../../compiler/design/contextual-traits.md#what-an-edition-may-change).

Zig never infers generic arguments and has no traits, so nothing is found by search. Blaze keeps
both, and makes the compiler print what it chose. That costs a query where Zig needs only `rg`.
