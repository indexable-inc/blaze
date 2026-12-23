---
name: landing
description: Issue triage, contribution review, pull requests, releases, or coordinating worker agents and their scoring rounds.
---

# Triage

Reproduce the command on the reported platform, on main and on the latest release. Search open and closed reports by crate and diagnostic. Link exact duplicates. Keep distinct reproductions open. Get a maintainer's agreement before you close or merge an external contribution.

- P0 wrong results, corruption, sandbox escape or broken primary-target install
- P1 compile failure, crash, hang or regression that blocks a real project
- P2 slowdown, misleading diagnostic, or a problem with a practical workaround
- P3 polish, minor docs gap or optional feature

Lead with the finding and its priority. Say that an assistant did the triage. Link the fix PR, the commit and the released tag if there is one. For an open bug say what you read in the source and what you reproduced, and name the failing step.

## Coordinate workers

One coordinator gives out work, merges and scores, so that workers never wait for a score.

- Give each worker its own checkout, `/tmp/blaze-slot-1` to `/tmp/blaze-slot-8`, with its own caches and with files that no other worker edits.
- Put in each brief: shared signatures, invariants, helper homes, the [switch](../../../tools/switches.txt) it opens or closes, the command that verifies it, and the rule to [make a hard change easy first](../../../AGENTS.md#evolve). Ask for changed paths, evidence and open questions.
- Merge at least once an hour with `dev join BRANCH...`. It tests after each branch and leaves out one that breaks something.
- Build and score once per round with `dev round OUT`, then give OUT to the workers. The first round scores the library and the top 300 crates (`ALL=1`: 5000). Later ones score the failures and a tenth of the rest. Set `FULL=1` before landing. Exit 1 means a lost function or a newly accepted invalid program.
- Run `dev join-check LEDGER` before you push.

## Verify the tree

Stage only the agreed files and review the staged diff. Credit diagnoses, suggestions and patches. Keep every `Co-authored-by: Name <id+login@users.noreply.github.com>` through the squash.

If you cannot test a system that the change can break, label the PR `ci:windows`, `ci:macos`, `ci:linux` or `ci:all`: all tests then run there before the merge. Else they run [on main](../../../docs/harness.md#ci), one run at a time, newest commit next.

For a change in `crates/` run the affected tests and the [gate runner](../../../scripts/src/bin/gate.rs). Build the older Rust compiler and its launcher together from a clean commit. Use an absolute binary path and an empty work directory outside the checkout.

```sh
blaze run -q -p scripts --bin smoke -- '{"blaze":"<absolute path to blaze>","work":"<empty directory>"}'
```

Put the full `blaze-smoke 2` output in the PR. Require a matching tree, no `+dirty` and `verdict ok`.

From a clean checkout run `dev land "Title" body.md` ([workflow](../../../AGENTS.md#work), [contributing](../../../docs/contributing.md#landing-a-change)). It merges main in, runs `zig build quick` (format, layers, type checks for every system) if `compiler/` or `tools/` changed, pushes the branch, opens the PR and squash-merges it as admin. It starts over when main moved.

## Publish

Follow the [release instructions](../../../docs/release.md). `release.yaml` publishes, installs on clean machines and then makes the version the latest. Never upload by hand. Report success only after `install.yml` passed for that version.
