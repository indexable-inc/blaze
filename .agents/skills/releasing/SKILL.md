---
name: releasing
description: Load before naming a version, changing the release workflows or publishing a build.
---

# Publish a release

Use two version components for milestones (`v0.2`) and three for fixes (`v0.2.1`).
For a canary use the date and a sequence number, as in `v0.20261202.0`.

## Before stable publication

Run the [local release checks](../build-and-test/SKILL.md).
Dispatch `.github/workflows/ecosystem-release-gate.yml` on the candidate with `release_gate=true`.
Check that the tested commit still matches the candidate before tagging or publishing.
The publishing workflow runs independently, so waiting until the tag push risks publishing before the gate finishes.

- Require `zig-compiler-3os` to pass for the native compiler on macOS, Linux and Windows.
- Require `ecosystem-stable-gate` to pass every `stable-required` entry in `ci/ecosystem.json`.
  A `climbing` failure does not block publication.

## Choose the channel

Dispatch `.github/workflows/release.yaml` from the verified branch with the desired `tag`.
Set `promote_stable=true` to update both channels or explicitly set `promote_stable=false` for canary only.
Never push a canary tag directly. `.github/scripts/release-meta.sh` promotes tag pushes to stable.
Check both channel pointers against `.github/scripts/release-publish.sh` after publication.

## Older Rust compiler

Trace packaged binaries through `.github/scripts/release-build.sh`, which stamps `crates/blaze-cli/RELEASE`.
For a new development cycle update that file to the next development version.
`crates/blaze-tool-rt/src/lib.rs` reads it when `BLAZE_RELEASE` is unset.
