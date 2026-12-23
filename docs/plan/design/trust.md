---
status: plan
summary: "Deny dependencies ambient authority and unsafe code unless the workspace grants them explicitly."
date: 2026-11-13
phase: unstarted
---
# Trust: dependencies get only what the workspace grants

A compromised release can use every power its predecessor held. Require a grant
for each capability before code generation, and let the workspace pin the grant
to a reviewed release.

## The table

```toml
[workspace.metadata.blaze.trust]
libc = { allow = ["unsafe", "ffi"], reason = "the C library's bindings" }
left-pad = { allow = ["fs"], reason = "reads its config", version = "=1.4.0" }
```

- One entry per package, `-` and `_` read as one. Every malformed entry is an error naming the
  manifest, the entry and what is wrong: an unknown key or capability, no `allow`, an empty
  `reason`, a version without `=`, a toolchain crate, two spellings of one name.

## Attribution

Count unsafe blocks and declarations, assembly, build scripts, procedural
macros and foreign declarations anywhere in a dependency. For runtime
effects, collect file, network, process, environment, clock, thread, mutable
global state, randomness and foreign calls. An unknown call requires every
capability it might use.

**Attribution.** A capability is the crate's whose body makes the call into the toolchain, or
does the thing itself: what the toolchain does below (its own
`unsafe`, foreign calls, statics) is the toolchain's, and code the toolchain calls back (a
closure, a trait impl) is attributed to its own crate.

**Reached and not.** Uses are the union over the functions the workspace's crates reach from
every one of their functions. A dependency function nothing reaches is read on its own
(`unreached`), so a capability only there is a warning, not a denial: the next call may reach
it.

## Review

For each denied use show the package, version and shortest call chain.
Break ties by crate order. Warn on unused grants and stale pins. Propose
a table from the same facts, leaving the reason for the reviewer to supply.
