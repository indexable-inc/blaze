---
status: record
summary: "Design for safety first, put a limit on everything, assert constantly, and carry no debt."
date: 2026-12-23
---
<!--
url: https://github.com/tigerbeetle/tigerbeetle/blob/main/docs/TIGER_STYLE.md
author: TigerBeetle
year: 2022
principles: [1, 5, 6]
stance: partly
-->
# TigerStyle

Think hard before writing, because the large wins in speed are decided when nothing can be measured
yet. Every loop and queue has a bound, recursion is forbidden, memory is taken once at startup, and
a function has at least two assertions on average. There are no dependencies and no debt left for
later.

Blaze gives [bounds an owner](/packages/mem/bounds-have-parents.md) and works out a floor
before measuring.

An assertion finds the bug at run time. Blaze ranks it below a type or a contract. Its own compiler
is written in Zig, where many of those are missing, so there [TigerStyle is the rule](/compiler/AGENTS.md#tigerstyle).
Two things differ: memory is bounded for each phase and not fixed at startup, since a compiler
cannot know its input, and 70 lines are a sign to look for a second idea, not a hard limit.
