---
status: plan
summary: "Expose item changes and conflicts as REPL rows and check a merge before accepting it."
date: 2026-12-23
phase: partial
built: [compiler/src/project/merge.zig]
---
# Compare and merge by item

## Today

See `compiler/src/project/merge.zig`.

The [file merge](../../../compiler/src/project/merge.zig) needs a project
view. Keep source as text so people and tools can still edit it directly.

## In the REPL

```rust
project.diff("main").where(.change == .Signature)
let m = project.merge("main")
m.conflicts[0].take(.Both)
m.accept()
```

Return the item, change, before and after text and callers. Keep the item identity through a move or rename when attaching callers.

Show the base, both edits and reason for each conflict. Flag files compared
by lines. Allow a user to supply a reader for another format with the same
keys, child order constraints and attached comments.

Check the combined project for errors absent from either parent, such as a
new call to a function whose signature changed. Accept the result as
[one transaction](code-is-data.md#a-change-is-a-transaction).

## Where git needs a command

Before enabling the merge driver in `dev land`, replay past merges with
[merge_replay](../../../compiler/tools/merge_replay.zig). Each result must
match the committed file or report a conflict. Review every silent difference.
Include the item diff in the pull request so reviewers can see it even when
the hosting service compares lines.
