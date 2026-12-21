---
name: respond-to-issues
description: Load before triaging GitHub issues or reviewing an external pull request.
---

# Triage a report

Compare the reporter's version, platform and command with current `origin/main` and the latest published release.
Distinguish the native compiler in `compiler/` from the older Rust implementation in `crates/`.
Use the [release channels](../releasing/SKILL.md) to check what users can install.
The pin in `.github/blaze-cli-version` is a bootstrap floor.

Search open and closed issues for the failing crate and diagnostic.
Close an exact duplicate with the `duplicate` label and a link to the original when authorized.
Invite a distinct reproduction. Keep related reports open and explain the difference.

## Choose one priority

| Priority | Impact |
| --- | --- |
| P0 | Wrong results, data corruption, sandbox escape or broken installation on a primary target |
| P1 | Compile failure, crash, hang or regression blocking a real project |
| P2 | Slowdown, misleading diagnostic or failure with a practical workaround |
| P3 | Polish, minor documentation gap or optional feature |

## Reply

Lead with the finding and priority. Say that an assistant model helped with triage.
For a fix, link the pull request and commit and say which released tag contains it, if any.
For an open bug, give the failing step and separate source inspection from results you reproduced.
If blocked, ask only for the missing evidence, such as a minimal example or the full diagnostic.
For external contributions, agree with a maintainer before merging or closing.
Use the [community links](../../../README.md) for human follow-up.
