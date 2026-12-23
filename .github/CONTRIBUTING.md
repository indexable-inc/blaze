# Contributing

How we work is in [AGENTS.md](../AGENTS.md). To start:

```
git clone https://github.com/indexable-inc/blaze
cd blaze/compiler
zig build           # the compiler, in Zig 0.17.1
zig build quick     # what a pull request must pass
zig build test      # all tests; main runs them on macOS, Linux and Windows
```

- Add a reduced case that fails before your change and passes after.
- Say in the pull request what you ran and on which platform.
- Credit anyone whose idea, diagnosis or patch the change carries ([how](#credit)).
- Contributions are accepted under MIT OR Apache-2.0, the project's licence.

Security problems go through [SECURITY.md](SECURITY.md), not public issues.

## Credit

Cite the source issue or comment. After a blank line at the end of the message, add one
`Co-authored-by: Name <email>` per contributor. Use their commit address, or
`id+login@users.noreply.github.com` with the ID from `gh api users/<login> -q .id`.
Keep every trailer through squashes and merges.

## Review and issues

- Reproduce an issue on the reported system, on main and on the latest release. Link duplicates and keep
  distinct cases open. Say when an assistant did the triage, and separate what was reproduced from what was
  read in the source.
- Lead with impact. P0: wrong results, corruption, a sandbox escape, a broken primary install. P1: blocks a
  project. P2: has a workaround, or affects speed or diagnostics. P3: polish.
- Get a maintainer's agreement before you close or merge an outside contribution.
- In a report, link each finding to code or a trace, and label estimates.

## Release

Publish through `release.yaml` only. Report success after `install.yml` passed for that version.
