---
status: plan
phase: unstarted
summary: "Diagnose missing error members, widen returned results and keep union layout stable across renames."
date: 2026-11-12
---
# Error sets

## Diagnostics

For a failed conversion at `?`, report only the missing members. Treat a single
error type as a set of one. Offer to extend the return type or handle the failure
locally.

  ```text
  error[E0277]: `fs.open_dir()?` can fail with `FsError`, which the error set of `run`, `Missing`, does not have
  14 | pub fn run() -> Result<u8, Missing> {
     |                            ------- the error set of `run`
  16 |     let dir = fs.open_dir()?;
     |               ^^^^^^^^^^^^^^ fails with `FsError`
  help: add `FsError` to the set, or handle it at the call
  14 | pub fn run() -> Result<u8, Missing | FsError> {
  ```

For a private function, offer to remove a member no return or propagation can
produce. A public function may reserve a member.

## Widening and layout

Widen a returned `Result<T, A>` directly into `Result<T, A | B>` so a caller can
omit `Ok(f()?)`. Check the emitted code against a hand-written enum, including
the case where widening remaps the tag.

Order members by an identity stable across renames and moves. Otherwise a
rename can reorder a set and invalidate all users of its layout. Before admitting
generic members, decide how injection and matching work when substitution
makes two members equal.

## Cancellation

When a package separates cancellation from its area error, let a caller
handle cancellation from every operation in one arm. Preserve the wait's
span so it still identifies which operation stopped.
