# Error sets

In `.bl` files a function says its set after `!`, as in `fn run() -> u8 ! Missing | FsError`: [the signature](/compiler/design/signature.md).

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

## What the adapters do

The pre-migration inventory covers every tracked Blaze source under packages,
including text that generates code. The rows partition the 10,371 literal
`.map_err(` sites. The last column counts the subset with a one-name closure
calling `format!` directly. Exactly 894 of those closures spell the name `e`.

| Apparent intent | All | Direct format |
|---|---:|---:|
| Convert or project the error | 6,045 | 49 |
| Add fixed words | 1,426 | 677 |
| Discard the cause | 910 | 7 |
| Include another value | 1,990 | 485 |
| Total | 10,371 | 1,218 |

These are syntactic estimates. Balance the call past strings and comments.
An ignored or unused closure parameter counts as discarded. Next count
additional lower-case value names, including format captures. Next count
literal letters outside placeholders. The rest count as conversions,
including 3,438 bare paths. A named helper can discard a cause, and a
projection can lose information. Check the resolved operation before editing.

## Rewrite decisions

Apply these decisions to a checked package with its callers. Recheck the whole
change. Keep a choice for the author whenever a precondition is unknown.

| Source | Replacement | Required evidence |
|---|---|---|
| `x.map_err(E::from)?` | `x?` | Same conversion and same destination. A conversion through an intermediate type may be essential. |
| `x.map_err(variant)?` | `x?` | The inferred or declared set injects the same member without losing the variant's meaning. |
| `x.map_err(\|e\| format!("read: {e}"))?` | `x?` | The report retains this site and cause. Nobody consumes the wording or relies on its failure category. |
| Setup error including a path | `x.context(path)?` | The value is ready, implements Display and the caller accepts a harness failure. For several values use `format_args!("{path} at {offset}")`. |
| Setup error with only a cause | `x.harness()?` | A setup fault must invalidate the test even in a planted run. |
| Ignored error | Keep it | Decide whether redaction, recovery or loss of the cause was intended. |
| `Fs::need(&io)?` | `using fs: Fs` | The caller can grant the same root and rights. Keep acquisition at host boundaries and in tests of missing grants. |

For example, dropping a conversion from a batch error to a storage error
inside a time travel operation would require a different conversion to
the outer error. A successful type check alone cannot establish equivalence.

Use `Result<T, _>` to infer the escaping set from the body. A test crate
can register `blaze_sim::trace_failures!()` once. On the residual arm of
`?`, after conversion, the hook receives the function name and caller
location. A `Report<E>` keeps the original cause and appends each frame.
A `Broke` keeps the oracle or harness category. A typed `Broken<E>` records
frames on harness errors only. Other results pass through unchanged.

## Test setup inventory

Of 11,563 line-leading test attributes on functions, 8,279 have a nonempty
prefix totalling 41,833 lines. Mask comments and strings, including byte and
raw strings. Count nonblank lines through consecutive initial top-level
`let`, `use`, `const` and simple name or field assignments, balancing each
statement to its semicolon. This includes actions and closures in bindings
and misses setup behind helpers. Locations below precede migration.

| Function line under packages | Lines | Repeated work |
|---|---:|---|
| cad/src/tests.bl:2132 | 289 | Geometry fixture |
| sysmon/src/lib.bl:2551 | 150 | Process sample |
| sys/src/linux/tests.bl:87 | 146 | System call table |
| cad-out/src/tests.bl:2800 | 134 | Texture scene |
| sim/src/formal/tests.bl:741 | 132 | Queue oracle closure |
| lir/src/lto.bl:6774 | 119 | IR builder |
| lir/src/simplify/sched.bl:4456 | 119 | IR builder |
| mem/src/frame/shelf_tests.bl:310 | 110 | Thread coordination |
| lir/src/inline.bl:3548 | 104 | IR builder |
| lir/src/simplify/sched.bl:4129 | 103 | IR builder |

Four long prefixes build IR and two construct CAD fixtures. Shared fixture
builders would address those directly. Across all prefixes, 1,277 mention
`heap()`, 657 mention `TestHeap`, 69 acquire a capability with `::need(`,
32 mention `Io::simulated`, 33 mention `SimWorld::`, and 38 use `.map_err(`.
These groups overlap. For seeded disk models, `blaze_file_system::test::disk`
returns the isolated host and its filesystem grant. Pass `None` to keep
the default delay or `Some(us)` for a tape's latency bound.

| Package | Tests before | Prefix lines before | All Blaze lines before | After |
|---|---:|---:|---:|---:|
| kv | 15 | 32 | 2,008 | 1,989 |
| block | 5 | 31 | 5,298 | 5,310 |
| vfs | 17 | 31 | 7,935 | 7,912 |
| storage | 8 | 30 | 9,563 | 9,560 |
| runtime | 684 | 2,358 | 111,106 | 111,062 |

The last two columns count all tracked Blaze source lines in each package,
including new checks. Shared code and examples in sim grew from 27,741 to
27,873 lines and assert grew from 401 to 407.

Across the source directories of kv, block, vfs and storage plus runtime's
tests module and its submodules, literal `.map_err(` sites fell from 443
to 266 and `::need(` sites from 184 to 170. The latter include tests that
exercise explicit refusal. A task returning a string as data, such as the
scope test that compares the joined failure with the task's exact message,
still needs that payload.

## Applying a rule

`rewriteErrors` in [recheck.zig](/compiler/src/project/recheck.zig) takes
a checked crate, its database and an `ErrorRule`. Supply the adapter name
and the two setup method names from the target API. The evidence function
gets the method call's syntax node and database. Return `keep` unless the
resolved operation and its use satisfy a row above. For example, for
`read().map_err(E::from)?`, compare the selected conversion with the one
that direct propagation would select, including its destination. A method
called `from` on a user's type can do arbitrary work.

The rule removes the adapter for the first three rows, substitutes a setup
method for the next two, and leaves the question mark in place. It skips
comments inside the adapter, expanded source and unavailable source bytes.
One in-memory trial checks the combined edits. The result is a single fix
with original bytes for stale-source checks. No files are written by the trial.

The session still needs to supply the evidence function and expose the fix
to upgrade. It needs both conversion selections, observable uses of error
text and categories, and proof that a context expression can run on success.
Changing capability parameters also requires coordinated edits to callers.
Recheck affected callers before writing a package change.
