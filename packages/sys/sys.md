# Runtime services

The [Unix ABI index](headers.md) maps the names in the comparison tests to their headers.

## Today

The [runtime](/packages/runtime/src/rt.bl) still needs services from
Rust's standard library. Move startup, threads and task failure onto the
[system interface](src/lib.bl) without changing
what a Rust program observes.

## Entry and failures

On Linux, read arguments, environment and the auxiliary vector from the
start block. On macOS enter through dyld. Pass only the grants the entry
point declares. Allocate worker stacks with a guard page and keep the
worker pointer in thread-local storage. Retain unwind information so a
panic can end one task and run its cleanup.

## Compatibility

Provide the libc interface that Rust's standard library calls. Keeping
its signatures lets the upstream platform code stay intact. Check layouts
and call behavior against libc before changing a target's default.

On macOS forward to libSystem. On Linux decide from the whole link closure
before the build. C objects and dynamic loading require the system runtime.
A second runtime would let a C call interpret a Rust worker's thread pointer
as a glibc thread descriptor. Allocation and unwinding must also agree
across the boundary.

Start with static Rust-only helper programs. Their runtime must supply
per-thread errno, TLS initialization and destruction, guard pages, allocation
and backtrace support. An absent name service or different host lookup is
observable, so a Rust-only link alone cannot justify changing the default
for user programs.

A compile-time child should use the same typed interface with a sandbox
provider chosen at entry. Reject unsupported operations before execution.
Compare the standard library suites and real applications on each target
with and without the new provider.
