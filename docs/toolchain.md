---
status: current
summary: "Why every project uses one Rust library pin and how to update it."
---
# Why one toolchain

Blaze compiles your code and the standard library itself. Following every project's
Rust pin would mean checking type layout, calling conventions, symbol names and
the test harness against every release. Instead, each Blaze release targets one
revision of Rust's library.

Even a build script's compiler probe must get its answer from Blaze. Using an
object or metadata from a previous rustc run would make the build depend on
a second compiler just as surely as invoking it directly.

## What it means for a project

Blaze ignores rustup overrides and both forms of the Rust toolchain file.
A project can fail if it needs a newer library item or a feature that nightly
removed. Keep testing with the project's own Rust toolchain in CI.

## Moving the pin

Update the Rust source URL and checksum in [the patch](../compiler/library.patch).
Reapply Blaze's additions to the new source and [rebuild the patch](../.agents/skills/blaze/SKILL.md#rebuild-librarypatch-offline).
From `compiler/`, run `zig build release -- library library.patch zig-out/native`.
If the archive checksum changes, review the inputs, update `library.sha256`
in [the pins](../compiler/src/store/pins.zig) and rerun the command.
