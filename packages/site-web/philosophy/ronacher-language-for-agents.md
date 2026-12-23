---
status: record
summary: "Agents need code that is easy to search, reads alone, and names its side effects."
date: 2026-12-23
---
<!--
url: https://lucumr.pocoo.org/2026/2/9/a-language-for-agents/
author: Armin Ronacher
year: 2026
principles: [3, 9]
stance: partly
-->
# A Language For Agents

Agents do best where a file explains itself: types are written, names carry their package, there are
no macros or re-exports, and one command says whether the code is right. Heavy inference hurts,
because the answer sits in a language server that agents often do not start. A new language can
still work, if the tools are good and it does not change everything at once.

Blaze shares most of the list: no user macros, results as values,
[effects](../../../compiler/design/effects.md) in signatures, and one [compiler that
answers](../../report/structured-output.md) with data.

Blaze disagrees about inference, and this is the best argument against it. An effect or type may be
left out of a public function if a command prints it. If agents do not run that command, the choice
is wrong. It should be measured on real tasks.
