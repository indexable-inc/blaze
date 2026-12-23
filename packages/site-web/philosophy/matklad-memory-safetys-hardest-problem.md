---
status: record
summary: "A pointer into a tagged union outlives a change of variant, with no heap or destructor involved."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2026/07/20/memory-safety-hardest-problem.html
author: Alex Kladov (matklad)
year: 2026
principles: [2, 6]
stance: agree
-->
# Memory Safety's Hardest Problem

Take a pointer to the inside of one variant, store another variant in the same place, then read
through the pointer. The bytes now have the wrong type. Arenas, bounds checks and freeing rules do
not help. The author adds that bounds checks alone would have stopped most of the errors attackers
really use.

Any simpler replacement for lifetimes in the Blaze edition has to refuse this case, so it is a good
first test. The rule for [narrowed enums](../../../compiler/design/edition.md#selected-language-rules) covers
it: through a unique reference to one variant, the whole value may not be assigned.

The author doubts how much this case matters in practice. Blaze refuses it anyway, because safe code
that is nearly always safe still has to be read with suspicion.
