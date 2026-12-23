# Optimisation explanation, version 1

Run `blaze build main.rs --opt speed --explain proof.jsonl --explain-only scale`.
Use a new path. Omit the last option for every symbol in one program.
The filter is a case-sensitive substring, including on stripped builds.
Each UTF-8 line is an independent object for a checker. Treat every field as a claim.
An absent line proves nothing. Check the executable's target, entry points,
reachable functions, addresses and code independently.

* `version` is 1. `id` is a module index. `function` is its symbol.
  `goal` is build, speed or size. `target` is the triple. `params` is an
  array of type names. `result` and `convention` are names.
  `calls` contains {id,function,signature} for direct calls and function
  pointers. A signature contains params, result, convention and variadic.
* `before` and `after` are arrays of blocks in layout order.
  `terms` contains intervening graphs in time order, including effects
  so a checker can reconstruct the context of intermediate values.
  A block has its zero-based block number in `block`, predecessor numbers
  in `preds`, arrays `phis` and `instructions`, and one `terminator`.
  Machine bodies have no blocks. Check control flow, dominance, types,
  effects, edge multiplicity and order independently.
* Instructions (including phis and terminators) are [id,op,type,operands,fields].
  Names and field meanings follow [ops](ssa/ops.zig) and [Inst](ssa/mod.zig).
  IDs in before are SSA indices, including a gap per block header. Intermediate
  indices add the sum of preceding graph lengths including headers.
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

* ["rule",text,bindings] names a complete trimmed tuple line of
  [the table](opt/rules.zig), including punctuation. Match the left and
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
