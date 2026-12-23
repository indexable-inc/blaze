# A definition is its content, a name is a label

Reuse a calculation when its inputs agree. Keep distinct declarations even
when their code is identical. Two empty structs can implement different
traits. Two identical functions can have different exported addresses.
Even a blank line can change a constant in `[0; line!()]`.

## What exists

Paths below start at compiler/src. See also [builds](builds.md) and
[below the syntax](syntax-without-habits.md#below-the-syntax).

- rust/facts.zig:272 and :308 hash label and parent into the identity
  of a checked definition. References carry that identity at :372.
  rust/reuse.zig:306 propagates changed facts through saved readers.
  This is distinct from the records exported by the world query.
- rust/world/id.zig:54 makes an item address. rust/world/uses.zig:36 maps
  words to targets, including declarations, and marks uncertain words.
  rust/world/digest.zig:33 hashes head and body tokens, member addresses
  and used names. Ordinary comments and space disappear, docs remain.
- rust/mono/code_digest.zig hashes what an instance and all that it reaches do. It is
  the one `CodeDigest`. `blaze_function_digest` (rust/mono/quote.zig) is something else:
  how one item is written, for a session to find the same text again.
- ir/opt/cache.zig:44 drops the function name and reads callee attributes.
  codegen/native_store.zig:58 drops the name and reads register masks.
  Both hash instruction columns including numeric callees (ir/ssa/digest.zig:54).
  ir/opt/pack.zig:29 separates target, features, compiler and round.
  Output names choose local slots, so a new output can still miss.
- codegen/native.zig:79 exercises a rename with reordering. The leaf hits
  but the caller misses. codegen/aarch64/module.zig:339 already patches calls
  after placement. x86_64/module.zig:235 does the same in bytes.
- rust/mono/symbols.zig:15 produces the symbol table by instance. See
  [debug records](/compiler/src/codegen/debug-side-file.md#the-side-file-is-records)
  for the independent per-function ranges and strings.
  rust/mono/locations.zig:30 replays sites and :86 interns file, line
  and column in initialized globals. rust/mono/intrinsics.zig:599 puts
  the display string into the constant pool during lowering.
- rust/mono/mod.zig:321 separates locations and type names from kept state.
  rust/mono/expand.zig:164 can observe a type name during compilation.
  ir/opt/profile.zig:48 uses a symbol path to identify profile samples.

## First cut

Keep the SSA instruction index in each direct call relocation. In the native
key omit just its target number. Keep the operation, operands, convention,
and each consumed register mask in order. On a hit bind the saved site to the
current SSA call before computing summaries or laying out code. One caller
can call two different targets in either order. Never infer which one from
the order of machine instructions. Machine input with its own patches stays
outside this path. Compare hits and final linked bytes with a fresh build.

## Then

Apply the same principle to function addresses, data references and local
optimization. An optimizer that compares two targets needs their equality
relation. An inlined body contributes its own instructions. Never erase an
index while its old value could escape from a saved answer.

Keep four late outputs by instance and site. Write linker symbols from export
and linkage choices, debug ranges from final instruction offsets and current
spans, panic locations from the current expansion stack, and type display
strings from the current type paths. Load runtime observations through
relocations. If a name or position feeds a constant, macro, layout, lookup
or branch, track that value as an ordinary dependency. Reuse only while the
observed result agrees.

Use the existing world rows and [edit plan](/packages/session/code-is-data.md).
Keep item addresses for selection. For duplicate candidates, number local
binders by introduction, replace references by resolved inputs, and compare
typed bodies including ABI, effects and constants. Compare recursive groups
together. Verify equality within each digest bucket before reporting all
package and item addresses. Never coalesce nominal identities.

Rename produces one checked plan for a selected declaration, references and
resolved documentation links across packages. Preserve alias spellings and
expand shorthand. Refuse incomplete coverage, ambiguous macro origins,
collisions or capture, naming both places. Resolve again in the overlay,
compare every binding including unedited words, and require current source
before writing. A clean type check alone can miss capture.

## Measurement

Use a fixed output and a warm baseline. Record bodies made, mono work,
optimizer hits and native hits separately with BLAZE_TIMES. Compare each
edit with the baseline and check fresh output for the same edited program.
Count an artifact hit separately from function hits. Exercise private and
public renames (50 callers), binder rename, file and package moves, plain
comment and leading blank line. Expected native misses are zero when all
observed inputs agree.

`blaze world . --duplicates` lists candidate groups across workspace roots,
one JSON array of package and item pairs per line. The query compares head
and body tokens and used names, skipping declaration labels and doc comments.
It excludes generated items without source, modules, imports and bodyless
functions. Local spelling still matters. Matching rows can differ in inferred
types or context. Check the command status for incomplete coverage.

From one package, preview with `blaze eval 'project.rename("crate::old", "fresh")'`
or enter the same expression in the REPL. Append `.write()` with an existing
write grant to apply the checked plan. This first cut accepts private free
functions, edits resolved words and bracketed code links (full item path or
same-parent name), and conservatively refuses a spelling used in any source
scope. Coverage is the active crate. It does not search external prose.
