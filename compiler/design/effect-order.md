# Where order matters

## What exists

Paths below start at /compiler/src unless marked otherwise.

- [Exact effects](effects.md) distinguishes an instance from its definition.
  rust/mono/effects/mod.zig:58 follows drops and calls. The row is an upper
  bound on observations. Two different capabilities can reach the same file.
- rust/code/lower.zig:142 has statement and terminator origins. SSA keeps
  operands (ir/ssa/ops.zig:426), but linearization renumbers instructions
  (ir/ssa/graph.zig:259). A line can own zero, one or many instructions.
- ir/opt/driver.zig:334 takes a batch snapshot. ir/opt/effects.zig:49 infers
  purity, reads, unwinding and removability independently of incoming flags.
  ir/ssa/mod.zig:243 separates exclusive inputs and scoped borrows.
  ir/opt/memory_ssa.zig:33 checks byte overlap.
- ir/opt/licm.zig:108 moves calls, pass.zig:237 shares them, dce_layout.zig:200
  drops them. [Their proof obligations](/compiler/src/ir/opt/facts.md) differ.
- ir/opt/profile.zig:68 counts samples. /packages/tasks/src/scope.bl:139
  schedules cooperatively. /packages/runtime/src/replay.bl:381 observes the
  ready set. None measures both work per invocation and task overhead.

## Ask before changing the schedule

Ask for two source lines in one lowered instance. Keep a side table only
when asked, through SSA renumbering. Return a path of instruction pairs and
reasons, independence, or missing evidence. Check all operations of each
line, in both directions. A folded line is missing, never proof of freedom.

Use SSA itself as the graph. Follow def-use edges and add a conflict edge
for overlapping bytes with at least one writer. Use the same borrow facts
as dead store elimination. Keep potentially faulting accesses ordered.
Unresolved calls, volatile operations, synchronization, cleanup, and unknown
effects fence other observations. A pure total computation needs only its
inputs. Initially stay on straight paths. Refuse branches, joins and loop
edges until the query can name controlling predicates and iteration distances.
Bound the search and report exhaustion separately.

A panic, nontermination, cancellation or early error can suppress later work.
Memory includes allocation failure, address identity, interior mutation and
the last use that ends a loan. Time, randomness, a log line, floating point
flags and rounding mode can expose a schedule even with disjoint arguments.
An empty row alone proves neither termination nor repeatability. Preserve
[the end of each value](end-of-a-value.md) on normal and exceptional exits.

## Use the same evidence

Move or discard only a total deterministic call with no observable effects.
For sharing, a dominating equal call already returned on every reaching path.
For example, two calls to a scalar quotient with the same arguments need
one division. Keep the first even when the result dies. Compare every
argument after hashing. Hidden result storage and unwind edges stop reuse.

Next carry instance reads and writes to actual argument ranges. For example,
to cross a write to y with a call reading x, prove the regions separate and
prove the call returns without another observation. A row saying only that
memory is read cannot identify x. Keep unknown ranges conservative.

## When to run together

Keep whole-kernel placement with anywhere and gpucore. For independent
calls require a scoped parallel operation with unobservable worker dispatch.
Require a lower bound on saved time above an upper bound on launch, join
and transfer on the same target, or comparable calibrated profile evidence.
For two calls the smaller duration bounds the ideal saving. Missing evidence,
a tie, or a cooperative-only executor keeps the sequential schedule.

Start with total, transferable, drop-free inputs and results. Publish results
in text order. Never race for the first error. Join before any input ends,
propagate cancellation and drain siblings before leaving the scope. Refuse
a split if speculative work can change cleanup, cancellation points, visible
task identities, ready sets or seeded choices. Compare serial and split traces
with reversed completion, failures on both sides and cancellation at each wait.

## Asking today

Set `mono.Product.order` before compiling. Explicit roots take function numbers
in request order. The product arena owns the answer and its line map.

```zig
var query: mono.OrderQuery = .{
    .function = 0, .file = "entry.rs", .left = 9, .right = 10,
};
var product: mono.Product = .{ .order = &query, .audit_caps = true };
try rust.compile.single(a, source, null, &product);
```

Read `query.answer`. For each edge in `.ordered`, index `query.lines` with
`before` and `after`. A value edge names a producer. A possible alias, row,
capability or opaque call means the compiler keeps order conservatively.
An independent pair is free of these edges in this trace only.

The query traces one root-crate body before loop rewrites. Stored flow drops
statement origins, so only terminators such as calls retain their source lines.
A missing body, folded line or unavailable location returns `.missing_line`.
A branch or join between lines returns `.control_flow`. More than 1024
instructions in the interval returns `.limit`. Use `opt.whyOrdered` with an
SSA module and its dense line map for generated functions.

The optimizer uses the direct call proof shared with this query. Source rows
and capability masks currently refine the explanation only. There is no
automatic task split or new placement policy.
