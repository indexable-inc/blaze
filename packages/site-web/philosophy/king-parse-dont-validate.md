---
status: record
summary: "A check should return a more precise type, so nobody has to repeat or remember it."
date: 2026-12-23
---
<!--
url: https://lexi-lambda.github.io/blog/2019/11/05/parse-don-t-validate/
author: Alexis King
year: 2019
principles: [3, 6]
stance: agree
-->
# Parse, don't validate

A function that checks its input and returns nothing throws away what it learned. Later code must
check again or hope. A function that returns a narrower type keeps the fact, and forgetting the
check no longer compiles. Do this at the edge of the program, before acting on any of the input.

Blaze aims to encode the proof in a value only the check can make. [Pattern
types](../../../compiler/design/refined-values.md) let the language do it for a range or a variant.

When a fact does not fit the types, the article suggests a private constructor. Blaze adds a step
there, a [contract](../../../compiler/design/contracts.md) between two values, such as an index and the length
it must stay below.
