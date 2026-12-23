---
status: design
summary: "Choose rows or columns per private allocation after exposing field reads. Preserve runtime allocation and release."
---
# Private heap tables

## What exists

- [Meaning for speed](/compiler/design/meaning-for-speed.md#the-remaining-heap-proof)
  explains why the canonical type layout must remain available.
- [Resolution](/compiler/src/rust/mono/dispatch.zig#L272) identifies the runtime
  allocator and release. [Lowering](/compiler/src/rust/mono/mod.zig#L2101)
  marks the resolved targets. An allocation effect alone says too little.
- [Stack promotion](/compiler/src/ir/opt/sroa.zig#L328) already checks literal
  size and alignment and a matching release. Its one-block rule excludes scans.
- [Private layout](/compiler/src/ir/opt/private_layout.zig#L120) checks every use,
  then permutes uniform cells. [Release rounds](/compiler/src/ir/opt/driver.zig#L409)
  expose field reads by inlining. [Profiles](/compiler/src/ir/opt/profile.zig#L111)
  count functions. [Range proofs](/compiler/src/rust/flow/range/prove.zig#L943)
  run before SSA and do not certify all stores to a buffer.

## First step

For a call like `price(&rows[i])`, inline the reader first. A remaining
load of one field needs no contiguous row. A remaining unknown call does.
After the last inline round, use the stack proof on fixed allocations with
known extent too. This covers a user table, an arena that owns one buffer
and a vector whose growth and indexing have simplified to these operations.
Leave the allocation, null test, failure path and matching release in place.
Only scalar accesses change. A release accepts the original base, size and
alignment. Reject derived pointers there. No release is needed on a path
that leaks the allocation. Do not redirect a copy or a reallocation.

Use the same permutation for initialization and scans. Keep dense rows.
Count fields read from the same row address in a loop block together,
separating one-field scans from dense ones. A loop containing independent
scans of different fields need not fetch a whole row for either. A repeated
load of the same field adds no traffic after forwarding. Prefer columns only
when the expected traffic saved pays for extra streams and address work.
Function samples can veto cold work. Never invent loop counts from them.
Use affine unit strides and exact trip counts where proved before claiming
a vector opportunity. Compare the final vector loads and scalar tail.

## Ask the optimizer

Call `opt.explainHeapLayout(scratch, f, functions, allocation_id)` on the
final SSA caller before rewriting. A pin names the instruction and
`pin.remedy()` gives a next step. Otherwise inspect `columns` and
`cell_bytes`. This answers for one candidate. The driver examines at most
four and changes at most one heap buffer per function.

Index `reads.alone`, `reads.together` and `reads.sequential` by original
cell number. A group is one indexed row address in one loop block.
The diagonal counts the groups reading each cell. Unit induction steps
mark possible sequential reads. Neither count estimates dynamic frequency.
More than 32 row addresses in a block keeps rows. The current cutoff is
half the fields on average. Stores constrain legality but have no cost yet.

For buffers of at least 4096 bytes with a sequential read, the existing
byte analysis can prove every stored integer fits one byte. With u64 loads
and values, use byte stores and zero-extending loads throughout. The
allocation size stays unchanged. The threshold is a heuristic. It gives
no guarantee about elapsed time, vectorization or resident memory.

## What needs earlier facts

Return the first pin and its instruction from the same admission walk.
For source lines, carry an origin through lowering, cloning and rewrites.
SSA alone has lost both the source span and the representation declaration.
Keep a promised representation at the boundary. Suggest a private copy for
foreign calls or exported bytes, and field arguments for an escaping loan.
For a known reader too large to inline, specialize on its read set only
when loads can move to the call without crossing a write, trap or branch.

For growth, prove that every live element moves to its new column base,
including partial construction, unwind and drop. For example, doubling
capacity moves the second column even when the first column stays put.
Join all users at ownership transfers. One unknown observer pins the group.

Packing needs a range on every incoming store, including initialization
and copies. Store the difference from the lower bound in the bit width of
the inclusive span. Preserve signed arithmetic on decode. Reject shared
word writes that could race. Charge extraction, read-modify-write and lost
vector lanes against measured traffic. Keep rows on missing evidence.

Compare the [package probes](/compiler/design/meaning-for-speed.md#five-package-probes-for-a-combined-build)
with identical answers, alternating builds, recording elapsed time, peak
resident bytes and text bytes. Include a dense control and report unchanged
code when the admission proof fails.
