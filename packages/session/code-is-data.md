# A project is a database

## Today

See `compiler/src/project/recheck.zig`.

[Individually tried fixes](/packages/site-web/guides/repl.md#preview-and-write-fixes) can interfere.
Check their combination before writing. Keep a plan as a value so an agent
can inspect it, combine it with another or hand it on.

## A change is a transaction

For the store-backed session library, see [branches, edits and file
views](/packages/session-store/README.md). Its time coordinate is a
publication number. Git remains authoritative.

```rust
project.item("Job.run").uses().where(.file.starts_with("src/net"))
let plan = project.item("Job.run").rename("start")
plan.write()
```

Name the item even if its line moves. Preview the diff and every error
added or removed across the project. Report the checked scope if incomplete.
Refuse new errors unless the caller chose `.write_with_errors()` for a
deliberately partial change.

On write, name any file changed since the preview and refuse stale edits.
Recover all files together after a crash. Exercise interruption at each
write, including during rollback.

Extend rename to replacing a body, moving an item, changing parameters and
all callers together, and removing an item only when nothing uses it.

## Which fixes to apply

Apply a unique fix automatically only when it preserves meaning. For several
answers, show the outcome of each and let one call select it. Adding `?`
can return before a later payment completes, so always ask and write the
choice into the source. Never offer a clone, unwrap or weaker check just
to silence an error.
