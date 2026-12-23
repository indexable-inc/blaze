---
status: plan
summary: "Keep secret-dependent control flow, addresses and variable-latency operations out of generated code."
date: 2026-12-03
phase: unstarted
---
# Constant-time compilation

Mark secret inputs by type and require explicit declassification.
Propagate secrecy through SSA values, block arguments and spilled memory
to a fixed point. Follow aliases through pointer arithmetic and selects.
Refuse unverified calls that receive secrets or pointers to secret data.

Check after inlining and simplification. Reject secret-dependent branches,
indirect targets, addresses, copy lengths and variable-latency operations.
A branchless select carries secrecy to its result. Preserve that constraint
through instruction selection and register allocation. Inspect emitted
code for branches introduced by later rewrites and for fixed spill offsets.

On AArch64 targets with data independent timing support, save the caller's
DIT state across calls, enable it on entry and restore it on every exit.
Clearing it unconditionally would change the outer caller's state.

Include a test that branches on a secret reloaded from a spill. Disable
slot tracking as a control and check that the test detects the omission.
