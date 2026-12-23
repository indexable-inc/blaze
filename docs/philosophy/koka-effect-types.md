---
status: record
summary: "Effects can be inferred, printed in the type, and combined without a new keyword for each."
date: 2026-12-23
---
<!--
url: https://koka-lang.github.io/koka/doc/book.html
author: Daan Leijen and the Koka contributors
year: 2026
principles: [3, 4]
stance: partly
-->
# The Koka Programming Language

Koka puts the effects of every function in its type: may raise, may not terminate, writes to the
console. They are inferred, so an author can leave them out and read them in the editor. A function
that takes a function has that function's effects too. Handlers then let a library define
exceptions, generators or async without help from the compiler.

Blaze's [effect check](../plan/design/effect-check.md) infers the same kind of summary, with a
witness for each word, and treats a closure argument in the same way. Resumable operations are
planned as [state machines](../plan/design/sans-io-machines.md).

A Koka handler may resume twice, and a call finds whichever handler is nearest above it. Blaze plans
to resume once at most, and [hands each power over as an
argument](../philosophy.md#8-give-code-no-power-it-was-not-handed). Blaze also counts a panic and a
blocking wait as effects, since systems code must rule them out.
