---
status: record
summary: "Linear types give capabilities almost for free, but unsafe code still escapes them."
date: 2026-12-23
---
<!--
url: https://borretti.me/article/how-capabilities-work-austral/
author: Fernando Borretti
year: 2023
principles: [8]
stance: agree
-->
# How Capabilities Work in Austral

A dependency that pads strings should not be able to read your files. In Austral, access comes from
a value that only a stronger one can make, starting from a root given to the entry point. The author
is frank about the hole: a module marked unsafe can do anything, so capabilities reduce what you
must audit and do not remove it.

Blaze starts from the same root and [narrows it](../../runtime/std.md#capabilities). Its answer to
the hole is that a dependency gets [no `unsafe`](../../../compiler/src/project/trust.md) unless it is granted; only
part of that is built.

Austral's capabilities are linear, so handing one over means giving it up. Cloning one is allowed in
Blaze and carries the same authority, because many tasks need the same directory at once.
