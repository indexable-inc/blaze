---
status: record
summary: "\"Explicit\" mixes up five wishes: to be noisy, burdensome, manual, local, or simply knowable."
date: 2026-12-23
---
<!--
url: https://without.boats/blog/things-explicit-is-not/
author: withoutboats
year: 2017
principles: [3]
stance: agree
-->
# Not Explicit

Arguments for being explicit rarely say what they want. The source may allow an answer without
making it loud, tedious, hand-written or visible on the same line. Rust is explicit in one sense:
you can find out a lot from the source. Method calls are explicit but not local, and `?` is quiet
but local.

Blaze uses the same distinction. Its test for a mark is whether it [tells the reader
something](../../../compiler/design/edition.md#design-criteria) the checker could not say more cheaply.

Blaze sets the line further out. For the author, a fact should be recoverable from the source. For
Blaze it is enough that a command prints it, so an effect may be missing even from a public
signature. A reader who has only the text, as on a review page, loses something there.
