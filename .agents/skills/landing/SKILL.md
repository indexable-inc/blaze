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

Then `tools/land.sh "Title" body.md` rebases, runs the compiler gate, pushes and merges
([contributing](../../../docs/contributing.md#landing-a-change)).

- For changes under `crates/`, run the affected tests and the [gate runner](../../../scripts/src/bin/gate.rs).
  Build the older Rust compiler and launcher from the clean commit and keep them together.
  Use an absolute binary path and an empty work directory outside the checkout.
  ```sh
  blaze run -q -p scripts --bin smoke -- '{"blaze":"<absolute path to blaze>","work":"<empty directory>"}'
  ```
  Include the full `blaze-smoke 2` output in the pull request.
  Require the matching tree, no `+dirty` marker and `verdict ok`.

## Publish

Follow [release.md](../../../docs/release.md): `release.yaml` publishes a version, `channel.yml` moves a channel to it.
Never upload by hand, and never call a version working before `install.yml` passed for it.
