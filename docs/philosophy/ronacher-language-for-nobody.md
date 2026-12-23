---
status: record
summary: "Languages and compilers built by agents for agents may end with no people behind them."
date: 2026-12-23
---
<!--
url: https://lucumr.pocoo.org/2026/12/13/a-language-for-nobody/
author: Armin Ronacher
year: 2026
principles: [1, 2, 9]
stance: disagree
-->
# A Language For Nobody

Agents now produce Rust compilers and whole languages by copying a reference until the tests agree.
The author names one called blaze among the copies. Languages used to last because people cared for
them. One made for a single company is cheap to start, but nobody else may ever be behind it, and
its code is not written for human readers.

The warning is fair, and it is aimed at what [principle
1](../philosophy.md#1-choose-the-design-you-would-want-in-twenty-years) asks for: owning the whole
stack.

Blaze's answer is that a reference is only the floor. rustc settles what frozen Rust means, while
the edition, the [proofs](../../packages/proofs/theorems.json) and the library have to be right on their own. That
does not answer the question about people. A project of one team has to earn that part separately.
