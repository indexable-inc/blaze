---
name: landing
description: Load before committing, taking over a branch or merging a pull request.
---

# Land a change

Never run `git stash` in a shared checkout. It can move another writer's uncommitted work.
Stage only the agreed files and inspect the staged diff before committing.
Credit each contributor's diagnosis, suggestion or patch in the message.
Keep each `Co-authored-by: Name <id+login@users.noreply.github.com>` trailer through the squash.

## Verify the tree

After writers finish, rebase the branch onto current `origin/main`.
Run the applicable [Mac checks](../build-and-test/SKILL.md) on that tree.
If the merge would change the tested tree, integrate the new base and verify again.

Before opening a pull request, run the duplicate checks from the root.
The [gate list](../../../tools/gate.txt) runs only the first of these three.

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
- For changes under `crates/`, run the affected tests and the gate in `scripts/src/bin/gate.rs`.
  Build the older Rust compiler and launcher from the clean commit and keep them together.
  Use an absolute binary path and an empty work directory outside the checkout.
  ```sh
  blaze run -q -p scripts --bin smoke -- '{"blaze":"<absolute path to blaze>","work":"<empty directory>"}'
  ```
  Include the full `blaze-smoke 2` output in the pull request.
  Require the matching tree, no `+dirty` marker and `verdict ok`.

## Merge

Summarize local results in the pull request. Never push directly to `main`.
For an approved ordinary change, run `gh pr merge --squash --admin --delete-branch` after local verification.
For stable publication, follow [releasing](../releasing/SKILL.md).
