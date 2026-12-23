---
status: record
summary: "Run the whole cluster in one thread with injected failures, and every bug can be replayed."
date: 2026-12-23
---
<!--
url: https://apple.github.io/foundationdb/testing.html
author: Apple and the FoundationDB authors
year: 2026
principles: [6, 7]
stance: agree
-->
# Simulation and Testing

FoundationDB runs a complete cluster inside one deterministic, single-threaded process. Disks,
machines and networks are simulated and made to fail far more often than real ones. Because a run
repeats exactly, a rare failure becomes an ordinary one to debug. The authors doubt that they could
have built the database without it.

Blaze's tests work this way. [One tape of choices](/packages/sim/sim.md) decides every delivery,
fault and power cut, and a failing tape is shortened and replayed.

FoundationDB built its own asynchronous runtime for C++ to make this possible. In Blaze it follows
from [passing in every power](/packages/runtime/std.md#capabilities): code that cannot reach a real
clock runs the same in a simulation. Testing still comes last in the order, after types, contracts
and models.
