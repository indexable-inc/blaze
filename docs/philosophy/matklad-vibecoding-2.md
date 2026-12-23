---
status: record
summary: "A model fills in a skeleton well, but the person must choose the structure and drop bad features."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2026/01/20/vibecoding-2.html
author: Alex Kladov (matklad)
year: 2026
principles: [7, 9]
stance: partly
-->
# Vibecoding #2

One shot from a full specification gave code that might have worked but had no shape. It went well
once the author typed the types and main functions by hand and let the model fill the bodies.
Examples worked better than rules. The model tried to build a vague request in full, where the right
answer was to drop the feature.

Blaze relies on the same split: types and signatures first, so that a body can be written and judged
[alone](../philosophy.md#3-write-for-a-reader-who-can-see-only-this-function). A `fatal` function
the author supplied taught more than an instruction would have.

The author found the shape by working the code by hand. Blaze expects agents to do that too, and
this article is evidence that they do it badly without a strong frame.
