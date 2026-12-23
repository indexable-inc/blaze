---
status: plan
summary: "Compile C and import declarations with a pinned helper that reads headers only through Blaze."
date: 2026-11-20
phase: partial
built: [packages/c, packages/roots]
---
# C in Blaze

## Today

See `packages/c` and `packages/roots`.

The [declaration model](../../../packages/c/src/lib.rs) needs a front end.
Keep Clang outside the compiler so that another front end can produce the
same declarations and be compared on the same headers.

## The toolchain side

Ship a helper linked to Clang. A command running on the host filesystem
cannot tell us every failed include lookup, and adding a header that was
missing can change the build.

Pin the helper, resource headers, runtime and target libraries together.
Include the SDK digest, target and deployment version in every job key.
Request consent before using a platform SDK that requires it. Report a
missing toolchain by name. Never search the host PATH.

Start the helper in confinement with only its protocol channel. Require
confirmation of confinement before sending a job. Use a virtual filesystem
backed by [granted roots](../../../packages/roots/src/lib.rs). Clear the
environment and disable implicit config files. Report a path outside the
mounts at the requesting import.

Serve status, open and directory requests over a bounded, versioned wire
protocol. Record misses and directory listings alongside successful reads.
Return diagnostics with guest paths and byte offsets. Reject unexpected
outputs. Keep the object in memory and import its sections, symbols and
relocations into code records.

## Import and compile

Import declarations during checking. Check edited workspace C sources per
translation unit. Compile dependency objects only when reached. Interpret
a build script's compiler or archiver request as a unit with explicit
inputs and reject unknown flags by name.

Use the target layout for records and bitfields. Report every declaration
without a faithful translation. Compile static inline bodies in C. Wrap a
function-like macro only when the import supplies types and evaluating each
argument exactly once preserves its meaning.

## C++

Start with functions and types that cross the ABI directly. For nontrivial
objects, keep construction, moves and destruction in C++ thunks and expose
ownership explicitly. Catch exceptions at the boundary or require a
nonthrowing declaration. Instantiate templates on the C++ side.

Compare layouts and calls against C probes on real headers, including
packed fields, callbacks, static inline functions and macros. Repeat with
a formerly missing header present and with an undeclared read.
