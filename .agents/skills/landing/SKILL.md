---
name: landing
description: Load when triaging issues, reviewing contributions, preparing a pull request or publishing a release.
---

# Triage

Compare the reported command and platform on current main and the latest release.
The pin in `.github/blaze-cli-version` is a bootstrap floor.
Search open and closed reports by crate and diagnostic. Link exact duplicates to the
original. Keep distinct reproductions open. Agree with a maintainer before closing
or merging external contributions.

| Priority | Impact |
| --- | --- |
| P0 | Wrong results, data corruption, sandbox escape or broken installation on a primary target |
| P1 | Compile failure, crash, hang or regression blocking a real project |
| P2 | Slowdown, misleading diagnostic or failure with a practical workaround |
| P3 | Polish, minor documentation gap or optional feature |

Lead with the finding and priority. Say that an assistant model helped with triage.
For a fix, link the pull request and commit and say which released tag contains it, if any.
For an open bug, give the failing step and separate source inspection from results you reproduced.

## Verify the tree

Stage only the agreed files and inspect the staged diff before committing.
Credit each contributor's diagnosis, suggestion or patch in the message.
Keep each `Co-authored-by: Name <id+login@users.noreply.github.com>` trailer through the squash.

Rebase onto current `origin/main` after writers finish. Repeat checks if the merge
would change the tested tree. From the root, run all three duplicate checks.
[The gate](../../../tools/gate.txt) includes only the first.

```sh
blaze run -q -p scripts --bin dups -- '{"command":"check"}'
blaze run -q -p scripts --bin dups -- '{"command":"vocab-check","base":"origin/main"}'
blaze run -q -p scripts --bin dups -- '{"command":"jank"}'
```

- For workflow edits, run both commands from the repository root.
  ```sh
  LC_ALL=C bash .github/scripts/check-ci.sh
  bash .github/scripts/test-assets.sh
  ```
- For changes under `crates/`, run the affected tests and the [gate runner](../../../scripts/src/bin/gate.rs).
  Build the older Rust compiler and launcher from the clean commit and keep them together.
  Use an absolute binary path and an empty work directory outside the checkout.
  ```sh
  blaze run -q -p scripts --bin smoke -- '{"blaze":"<absolute path to blaze>","work":"<empty directory>"}'
  ```
  Include the full `blaze-smoke 2` output in the pull request.
  Require the matching tree, no `+dirty` marker and `verdict ok`.

## Publish

Before tagging stable, dispatch [the release gate](../../../.github/workflows/ecosystem-release-gate.yml)
with `release_gate=true` and verify the tested commit still matches the candidate.
Publication runs independently.

- Require `zig-compiler-3os` to pass for the native compiler on macOS, Linux and Windows.
- Require `ecosystem-stable-gate` to pass every `stable-required` entry in `ci/ecosystem.json`.
  A `climbing` failure does not block publication.

Dispatch `.github/workflows/release.yaml` from the verified branch with the desired `tag`.
Set `promote_stable=true` to update both channels or explicitly set `promote_stable=false` for canary only.
Use `v0.YYYYMMDD.N` for canaries. Never push a canary tag directly. `.github/scripts/release-meta.sh` promotes tag pushes to stable.
Check both channel pointers against `.github/scripts/release-publish.sh` after publication.

Trace packaged binaries through `.github/scripts/release-build.sh`, which stamps `crates/blaze-cli/RELEASE`.
For a new development cycle update that file to the next development version.
`crates/blaze-tool-rt/src/lib.rs` reads it when `BLAZE_RELEASE` is unset.
