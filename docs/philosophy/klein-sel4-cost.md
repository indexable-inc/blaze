---
status: record
summary: "Proving 8,700 lines of C took about twenty person-years, and the bug fixes then stopped."
date: 2026-12-23
---
<!--
url: https://cacm.acm.org/research/sel4-formal-verification-of-an-operating-system-kernel/
author: Gerwin Klein and others
year: 2010
principles: [6, 7]
stance: partly
-->
# seL4: Formal Verification of an Operating-System Kernel

The team proved that a small kernel does exactly what its specification says. The proof is 200,000
lines, and seL4's own part took eleven person-years. Local changes were cheap to prove again. One
small change that broke central invariants took a year. The paper also lists what it assumes: the
compiler, the assembly, the hardware and the boot code.

Blaze wants [proofs beside the code](../plan/design/formal-verification.md) and a gate that names
every [theorem and what it rests on](../../packages/proofs/theorems.json).

The kernel was designed around the proof, and deep changes stayed costly. Blaze changes every day,
so it proves small state machines and leaves the rest to types, model checking and tests. It bets
that agents make proofs cheap to repair. The translator from its own programs to Lean is not built
yet.
