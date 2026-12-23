---
name: landing
description: Issue triage, contribution review, pull requests or releases.
---

# Triage

Reproduce the command on the reported platform on main and latest release. Search open and closed reports by crate and diagnostic. Link exact duplicates, keep distinct reproductions open. Get maintainer agreement before closing or merging external contributions.

- P0 wrong results, corruption, sandbox escape or broken primary-target install
- P1 compile failure, crash, hang or regression blocking a real project
- P2 slowdown, misleading diagnostic or practical workaround
- P3 polish, minor docs gap or optional feature

Lead with finding and priority. Disclose assistant triage. Link fix PR, commit and released tag if any. For open bugs distinguish source inspection from reproduced failures and name the failing step.

## Verify the tree

Stage only agreed files. Review staged diff. Credit diagnoses, suggestions and patches. Preserve every `Co-authored-by: Name <id+login@users.noreply.github.com>` through squash.

For `crates/` changes run affected tests and [gate runner](../../../scripts/src/bin/gate.rs). Build older Rust compiler and launcher together from clean commit. Use absolute binary path and empty work directory outside checkout.

```sh
blaze run -q -p scripts --bin smoke -- '{"blaze":"<absolute path to blaze>","work":"<empty directory>"}'
```

Include full `blaze-smoke 2` output in PR. Require matching tree, no `+dirty`, `verdict ok`.
From clean checkout run `dev land "Title" body.md` per [workflow](../../../AGENTS.md#work) and [contributing](../../../docs/contributing.md#landing-a-change).

## Publish

Follow [release instructions](../../../docs/release.md). `release.yaml` publishes, installs on clean machines and promotes to latest. Never upload manually. Require passing `install.yml` for that version before reporting success.
