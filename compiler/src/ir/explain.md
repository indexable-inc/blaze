# Optimisation explanation, version 2

Run `blaze build main.rs --opt speed --explain proof.jsonl --explain-only scale`.
Use a new path. Omit the last option for every symbol in one program.
The filter is a case-sensitive substring, including on stripped builds.
Each UTF-8 line is an independent object for a checker. Treat every field as a claim.
An absent line proves nothing. Check the executable's target, entry points,
reachable functions, addresses and code independently.

## Module

Even under a filter the file starts with the whole input, captured before
optimisation. Reject an unfamiliar `version`, `revision` or `target` first.
The revision is the hex digest of compiler source tokens reachable from
the CLI, using [the store's source walker](/compiler/sources.zig).
The header gives each section's initialized size and alignment, named
sections and the thread block. Thread number i starts at `threads.at`
plus `threads.offsets[i]` in globals coordinates. Its template ends at
`globals_size`. The rest of the block up to `threads.size` is zero.

1. `global` is a dense ID in address order, rodata then globals. `at` is
   section-relative. Anonymous ranges, including padding, use section.offset
   names. Decode `bytes` as hex and append `zeros` zero bytes to get `size`.
   All sizes, offsets, widths and alignments are in bytes. `writable` says
   whether the program may write the object. Loader writes are separate.
   `tls` denotes per-thread storage. Each relocation replaces `width` bytes
   at object-relative `offset`. For `pointer` use the address of `target`
   number `id` plus signed `addend`. For vtable `pc32` subtract the address
   of the slot itself. Native object fields use [Machine.Field](ssa/mod.zig)
   kinds, including absolute values, thread numbers and the TLS index.
2. `entry` names the C main function by ID. Mach-O `LC_MAIN` enters it
   directly. ELF passes it to `__libc_start_main` when dynamically linked.
   Otherwise the start stub passes argc, argv and envp, then calls exit_group
   (`main_exit_group`). The `tls_` prefix adds initial thread setup. PE
   `main_exit` calls main with zeros then passes its result to exit.
3. `indirect` is an instruction ID in the input graph of `caller`, ordered
   by caller then instruction. `signature` describes the call site. Each
   target gives its kind, ID and signature. When `unknown` is true, the
   list is incomplete and may be empty. Never infer a closed set from it.
4. `import` is the input symbol index. `library` is null when unspecified.
   `signatures` lists distinct observed call signatures in first-use order.
   No observed call gives an empty array, including for imported data.
   `definition` records a symbol resolved within the program. Omit those
   rows when numbering the linker's remaining imports.

## Functions

* `version` is 2. `id` is a module index. `function` is its symbol.
  `goal` is build, speed or size. `target` is the triple. `params` is an
  array of type names. `result` and `convention` are names.
  `calls` contains {id,function,signature} for direct calls and function
  pointers. A signature contains params, result, convention and variadic.
* `before` and `after` are arrays of blocks in layout order.
  `stages` contains intervening graphs in time order, including effects
  so a checker can reconstruct the context of intermediate values.
  A block has its zero-based block number in `block`, predecessor numbers
  in `preds`, arrays `phis` and `instructions`, and one `terminator`.
  Machine bodies have no blocks. Check control flow, dominance, types,
  effects, edge multiplicity and order independently.
* Instructions (including phis and terminators) are [id,op,type,operands,fields].
  Names and field meanings follow [ops](ssa/ops.zig) and [Inst](ssa/mod.zig).
  IDs in before are SSA indices, including a gap per block header. Intermediate
  indices add the sum of preceding graph lengths including headers and extra terms.
  After uses -1 minus the index. Operands are IDs in field order, or
  [predecessor,value] pairs for phi. Calls list arguments, preceded by
  the function pointer for indirect calls. Fields are the raw unsigned
  32-bit lhs,rhs,aux in local indices (4294967295 means absent).
  Offsets into phi and call arrays are redundant. Constant bits are
  lhs + rhs times 2^32. Direct function IDs and parameter indices are aux.
* `equal` contains ordered [left,right,reason] obligations. Check each
  using only established equalities, wherever both sides are defined.
  ["same"] requires congruence including all semantic fields.
  ["unknown",pass] discharges nothing. Either endpoint can be null for
  additions and deletions. Positional matches across an unknown change
  are candidates only. Reject any proof depending on an unknown.
* `roots.before` and `roots.after` each list [block,events] in block order.
  Each event is [instruction ID,operands] for every side effect and
  terminator in order. Recompute both lists and check corresponding events
  and their operands, even if no equality mentions them.

## Scalar steps

`stages` holds the intervening graphs described above. `terms` is a flat
instruction array for extra constants and the inputs of chained rules.
Each stage reserves the local indices immediately following its instructions
for these extra terms. Use the explicit IDs, including for operand lookup.

* ["rule",text,bindings] names a line of [the table](/compiler/src/learned/words.rules):
  all that stands behind the word `rule`. Match the left and
  right trees and check the guard with W=64. x,y,f are IDs, A,B,C unsigned
  constants (including gep scale). Unused bindings are null. Require a
  proof that f is boolean. Allow reversal at commutative operations.
* ["fold"] requires constant operands and the computed bit pattern at the
  operation's width. ["phi"] requires equal incoming values on every edge,
  ignoring a self edge only with a non-self input. ["same"] also permits
  a copy of an equal operand and commutative operand exchange.

## Compaction and layout

`roots.maps` has one {pass,blocks,values,extra} per stage. Each maps the
previous graph to that stage. extra counts trailing terms in the stage's
ID space. For dce, blocks and values are old-to-new local index arrays
(empty is identity), with 4294967295 for a removed value. For scalar the
indices are unchanged. For unknown changes derive correspondence or
refuse it. Compose these maps and the ordered equalities to pair roots.
Check surviving edges and phi predecessor labels under the permutation.
Recompute liveness from roots through operand and phi edges. No discarded
value may still be needed and no effect may disappear without proof.
The final stage maps to after by index. Without stages use before.

## Machine evidence

`offset` is a byte offset from the start of the module's code, `frame`
is the allocator's size in bytes. `words` is the compiled image slice,
unsigned little-endian u32 on Arm, bytes on x86. The final file can
resolve address sites. Check every relocation and compare all other bits.
`relocations` groups patches by operation, with pos in function units,
rd (255 absent) and value (function ID, data offset or symbol index).
A machine body has null homes and its original Machine.Ref array instead.

`homes` describes allocation *before* Arm peephole changes. If a backend
changed the graph, `lowered` is the actual allocation input in its own
after namespace and `lowering` is unknown. Otherwise use after.
All SSA references here use local indices. Look up each operand and
result in locations by index. {tag,val} means reg number, spill or
stack_obj byte offset from body SP, remat constant index or none.
vectors overrides with a nonzero vector register. ranges lists
[index,start,end,extra] in emission order, half-open in units. Empty
ranges emit nothing. A fused run can share its first mark (extra names
the loop bound, otherwise 4294967295). starts are block positions.
jumps, landings and relocations have the layouts in
[the allocation check](/compiler/src/codegen/regalloc_check.zig). frame holds
entry_sp, incoming stack arguments, alignment gap and frame base
relative to body SP, plus body_end and end positions. units is the
original code. cuts maps its boundaries into words, 4294967295 inside
a rewrite, empty for identity. Verify every rewrite between cuts.
moves includes transfers throughout units, including prologue and
epilogue, as [pos,next,kind,rd,rd2,a,b,base,index,disp,width] from Step.
decoded is the end of the decoded prefix. Derive the full stream from
units, including implicit register reads and writes. Check the ABI,
spills, reloads, branches and joins against the locations and SSA.

## Inlining

`inlines` contains {stage,site,callee,range,result,before,body}. stage
is one-based in stages. site is the call's local index just before it.
range is the half-open interval of new local indices in the destination,
possibly empty for parameter substitution. result is the replacement
index or 4294967295 for void. before and body have independent local
namespaces starting at zero. They give the callee at entry (null for
a new specialization) and at substitution, even under a symbol filter.
["inline",k] requires checking entry and substituted graphs agree, the
signature and arguments match, the straight-line body was copied in
execution order under parameter substitution, and the returned value
and continuation agree. Maps give the entry block and value indices of
the caller, empty for identity. Changed callees, graph splits and
forwarding through another call stay unknown.

`refused` contains {callee,why,cost,limit} for each function that `after`
still calls. why is the reason in [Refusal](opt/call_graph.zig) when the
inliner last looked at a call to it. cost counts the instructions of the
body that this call can reach, limit is what they may be. It is a hint
for people and needs no check.

`asked` is null, or {inlining,decisions,changed} for a function whose
source says `always` or `never`. decisions counts how often the inliner
looked at a call to it, once per round. changed counts those that would
have come out the other way without the attribute. With changed zero and
decisions above zero the attribute did nothing in this program. Another
program can still need it.

## Control flow

For cfg and join, maps are old-to-new as for dce. For ["cfg",stage]
check the whole corresponding transition before using its equalities.
Fold branches on literal conditions or identical targets, bypass empty
jump blocks except entry and edges into phis, retain a self edge in a
cycle, then recompute reachability from entry. Remove only unreachable
blocks. Restrict each phi to the surviving edges. A copy may replace it
only when every remaining input is the copied value. A join removes an
unconditional jump to the next block when that block has just that
predecessor and no phi. Verify predecessor lists, target renumbering,
the surviving instructions and the resulting effect and return order.

## Coverage

From compiler/ run `dev explanation FILE...` on complete JSON Lines
files. Each function counts once, including runtime functions. A function is
complete when it has no unknown obligation or unknown lowering. Count
non-void instructions and phis in after once each. Mark right endpoints
of unknown steps and propagate marks forward over equality rows and
after operand uses. Report unmarked values and the number of unknown
steps per pass. These are coverage measures. They do not check proofs.

For a repeatable ladder sample, run this in `compiler/` after `zig build`.
Compare complete functions divided by total functions for each goal.

```sh
out=$(mktemp -d .zig-cache/explain.XXXXXX)
for goal in build size speed; do
    for src in src/ladder/steady.rs src/ladder/packages/floats_generic.rs; do
        file="$out/${src##*/}-$goal"
        zig-out/bin/blaze build "$src" --opt "$goal" --explain "$file.jsonl" -o "$file" || exit 1
    done
done
tools/bin/dev explanation "$out"/*.jsonl
```

## Unwind edges

`leaves` lists [callee ID,before] with independent local indices for
["no_unwind",callee ID]. Only calls can unwind in this IR. Check the
callee's entry graph is nonempty and contains neither call nor
call_indirect. Match its signature and the direct call immediately
before the unwind. Require a jump to exactly the normal successor,
with no other change. The next cfg step rebuilds the predecessors.
A callee that lost its last call during optimisation needs a separate
proof and remains unknown here.
