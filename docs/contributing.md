---
status: current
summary: "Build Blaze, choose a regression test, submit a change and credit contributors."
---
# Contributing

## Build

    git clone https://github.com/indexable-inc/blaze && cd blaze/compiler
    zig build

Use Zig 0.17.1. The compiler lands in `zig-out/bin/blaze`. To find where to make a change,
start with the [symptom](../compiler/README.md#where-to-change-things). Put code that many
programs need in a package of its own under `packages/`.

## What a change needs

Start with a small case that fails before your change and passes afterwards. State the expected
answer in the test. For an incremental build bug, include the edit and check what Blaze rebuilds.
For a bug in a real project, run its own tests with Blaze. For code that could lose data, follow
the [simulation guide](../.agents/skills/bstd/SKILL.md#simulation-tests).

- In `compiler/`, run `zig build check` and `zig build test -Dfilter=TOPIC`. Before submitting,
  run `zig build quick`. Run `zig build test` for the full suite.
- For a package, run `blaze check .` from the root and `blaze test DIR` for the changed package.
  Compare failures with [known failures](../tools/harness/known-failures.toml). Remove a row
  when its test passes. A new row needs an owner and a cause.
- For docs, follow the [writing guide](../.agents/skills/writing/SKILL.md).

Fix the general case. Rust editions must agree with rustc. A Blaze edition can change
the rules for every library, including ours. See [why](philosophy.md).

## Landing a change

Open a pull request from a branch. Explain the change, which checks you ran on which systems
and what remains untested. This applies equally to changes written with AI.

Maintainers can [land a branch](../.agents/skills/landing/SKILL.md#verify-the-tree)
and request [CI](../.github/workflows/ci.yml) on a system they cannot test locally.

## Credit

A commit or pull request that carries someone else's idea, diagnosis, workaround or patch
(from an issue, a review, a discussion or another pull request) names them with a
`Co-authored-by:` trailer, one line per person, after a blank line at the end of the
message, so GitHub shows them as an author:

```
Co-authored-by: Name <id+login@users.noreply.github.com>
```

Use the address their own commits use, or GitHub's private one built from
`gh api users/<login> -q .id` and their login. Name the issue or comment the idea came
from in the message too. When a squash or a merge rewrites commits, keep every trailer.

## Licence

blaze is MIT or Apache-2.0, like rust-analyzer. Contributions are accepted under the same
terms.
