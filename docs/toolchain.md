---
status: current
summary: "blaze's own pinned nightly: what it is, how it is fetched and checked, and how its pin moves."
---
# blaze's own toolchain

Each [release](release.md#what-an-archive-holds) ships one compiler. Run `blaze toolchain` to see the
digest of the standard library it expects. Both `blaze toolchain` and `blaze warm-toolchain` work
offline. The first command that needs a missing input fetches it.

## Why one toolchain, and why blaze's

blaze compiles your code and the standard library itself. It needs to know how the pinned Rust nightly
lays out types, calls functions, names symbols and runs tests. Following each project's pin would
mean knowing and checking those facts for every release.

## What it is today

The standard library comes from Rust nightly 2026-10-27. The release tool reads the URL and SHA-256
of `rust-src` from the `UPSTREAM` entry in [library.patch](../compiler/library.patch). It checks
the download, applies the patch and packs the result. Build scripts that compile C use a pinned
copy of Zig on macOS and Linux.

[The pins](../compiler/src/store/pins.zig) give the SHA-256 of each archive.
[The downloader](../compiler/src/project/inputs.zig) checks the bytes before unpacking them and
only moves a complete directory into place. By default blaze keeps library source under
`~/.blaze/library/<digest>` and Zig under `~/.blaze/zig/<version>`.

## Moving the pin

When changing nightlies, update the `rust-src` URL and checksum and reapply Blaze's additions to the
new source. [Rebuild the patch](../.agents/skills/blaze/SKILL.md#rebuild-librarypatch-offline).
Update both the patch's `DIGEST` and `library_digest` in the pins. From `compiler/`, run
`zig build release -- library library.patch zig-out/native`. If the archive checksum changes,
review the inputs, update `library.sha256` and rerun the command.

The repository's Rust tools still have separate pins in [packages/pins/data](../packages/pins/data/README.md).
Changing those alone has no effect on the published library.

## What it means for a project

blaze ignores `rust-toolchain`, `rust-toolchain.toml`, rustup overrides and `RUSTUP_TOOLCHAIN`.
A project that relies on a library item newer than the pin or a feature that nightly removed may
fail. Keep testing with the project's own Rust toolchain in CI.

## No rustc

blaze compiles Rust itself ([no-rustc.md](no-rustc.md)). Installing it leaves your Rust installation alone.
