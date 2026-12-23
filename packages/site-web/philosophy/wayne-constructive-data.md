---
status: record
summary: "Making bad states unrepresentable has a price, and some rules are better written as predicates."
date: 2026-12-23
---
<!--
url: https://www.hillelwayne.com/post/constructive/
author: Hillel Wayne
year: 2020
principles: [6]
stance: partly
-->
# Constructive vs Predicative Data

You can shape data so that bad values cannot be written, or accept all values and state a rule. The
first is safer when it fits. But it needs cleverness, it splits one type into many that every
general function must handle, and it copes badly with rules such as "never both of these". Programs
also need to hold data that is allowed but unwanted.

This is why the order in Blaze has [a contract right after a
type](philosophy.md#6-make-the-bug-impossible-then-prove-what-is-left). [Refined
values](../../../compiler/design/refined-values.md) state a rule once and have the compiler prove it at each
use.

The article notes that few languages check predicates for you, which is part of why shapes win.
Blaze intends to be one that does. Its first choice stays the type, since a reader sees it without
running a prover.
