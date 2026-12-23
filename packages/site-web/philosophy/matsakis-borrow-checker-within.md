---
status: record
summary: "Four changes would make Rust accept programs that already follow its own borrowing rule."
date: 2026-12-23
---
<!--
url: https://smallcultfollowing.com/babysteps/blog/2024/06/02/the-borrow-checker-within/
author: Niko Matsakis
year: 2024
principles: [2, 3]
stance: partly
-->
# The borrow checker within

The rule against mixing mutation and sharing is right, but the checker refuses code that obeys it.
The author's plan is better flow analysis, lifetimes named after variables, view types, and structs
that borrow from themselves. The gain is that an error can then suggest a small annotation that
explains itself.

Blaze plans the view types, and shares the aim that an error should carry [a fix a tool can
apply](philosophy.md#9-design-for-many-agents-at-once).

The two differ on what to do with lifetimes. The author gives them a readable name, and Blaze wants
most of them gone from source. Self-borrowing structs are not needed where data uses [typed
ids](/packages/runtime/std.md#what-rusts-std-got-wrong-and-what-the-runtime-does), at the cost of having to
pass the table along.
