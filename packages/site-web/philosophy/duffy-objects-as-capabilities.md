---
status: record
summary: "If authority is an object you must be handed, the type system enforces security."
date: 2026-12-23
---
<!--
url: https://joeduffyblog.com/2015/11/10/objects-as-secure-capabilities/
author: Joe Duffy
year: 2015
principles: [8]
stance: agree
-->
# Objects as Secure Capabilities

In Midori a program could open a file only through an object it had been given. No global function
read the clock, and mutable statics were banned because they are a way to share authority unseen.
Functions without such objects were deterministic and could be cached. The author admits that long
lists of capabilities grew, and that the model never met real attackers at scale.

The runtime follows it closely: [`main` receives everything](/packages/runtime/std.md#capabilities), a clock
is a value, and a static with interior mutability is an
[error](/compiler/design/edition.md#what-the-edition-removes).

Midori grouped capabilities into larger objects to shorten the lists. Blaze passes them by type with
`using`, which shortens calls but keeps [each one named](/compiler/design/edition.md#the-changes). An
object could also refuse later, as revocation; the runtime [puts that off](/packages/runtime/std.md#decided)
until needed.
