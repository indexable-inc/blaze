---
status: plan
phase: partial
built: [packages/machine, packages/core/src/request.rs]
summary: "Compile suspending workflows to the same typed requests as explicit state machines and drive them directly on Linux and macOS."
date: 2026-11-27
---
# One machine for workflows and protocols

## Today

See `packages/machine` and `packages/core/src/request.rs`.

[Explicit machines](../../../packages/machine/src/lib.rs) can already issue
[typed requests](../../../packages/core/src/request.rs). A blocking call in a workflow
still hides when the task may yield. Give the native compiler a direct way to express
the same transitions.

## Suspension

Mark each yield with `.do` and run lexical `defer` blocks in reverse order on early
return. Reject a borrow of a local that crosses a yield. Lower each continuation to a
waiting state that owns its live values and can be resumed only once. This lets a task
move without pinning and keeps a handle's obligation to close across suspension.

Specialize a higher-order function on the effects of its callback. A callback that
returns directly needs no frame. Reject a suspending callback behind an unboxed
dynamic function when the frame size is unknown. Check the frame bound after lowering.

Distinguish inert handles from the authority to execute requests. Reject a handle that
contains that authority, even indirectly. Check a workflow's syscall requirements
across package boundaries so a handler can grant just the required domains.

## Drivers

Drive typed requests directly with Linux `io_uring` and macOS `kqueue`. Migrate
blocking package calls before retiring the generic effect and completion enums.
Compare the hand-written and compiled machines on the same scripted answers,
including cancellation during a linked operation. Neither may reuse a buffer
until the kernel has finished with it.
