---
status: record
summary: "A large change is quicker as several small independent ones, once you know where it ends."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2025/07/07/inverse-triangle-inequality.html
author: Alex Kladov (matklad)
year: 2025
principles: [1, 9]
stance: partly
-->
# Inverse Triangle Inequality

Going through a midpoint is usually faster than going straight there. Split commits, refactors and
releases, and keep wide mechanical edits apart from the small tricky one. The author balances this
by exploring the whole solution first, so that small steps do not lead to the wrong place.

[AGENTS.md](../../../AGENTS.md) asks for the same: when a change is hard, first change the code to make
it easy, in its own commit with the same behavior.

The author is content with a middle commit that does not build. Blaze wants an interface and all its
callers changed together ([principle
1](philosophy.md#1-choose-the-design-you-would-want-in-twenty-years)), because other agents may
start from any commit.
