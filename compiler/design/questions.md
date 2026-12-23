# Forty questions about a change

## Repository baseline

Pinned the compiler part of this branch at `B=b8f55d33de` and the main revision
it incorporated at `P=491bbfaf73`. Git is still the source of history. These are
Git baseline commands, not measurements of Blaze or of the later package edits.
Wall milliseconds on the shared Mac, cores unrestricted, measured with zsh
EPOCHREALTIME around command substitution. 🔅 is the immediate repeat. The
first process started fresh, but the OS cache was uncontrolled. 🧊 cold cache
times are unavailable. Both runs returned the same rows. Empty means no paths.

| # | Question | One line | Answer | First ms | 🔅 ms |
|---|---|---|---|---:|---:|
| 1 | Which packages changed on this branch? | `git diff --name-only $P $B -- packages` | None | 23.06 | 23.992 |
| 2 | Which compiler modules changed? | `git diff --name-only $P $B -- compiler/src \| cut -d/ -f3 \| sort -u` | all_tests.zig, cli, rust | 24.94 | 25.765 |
| 3 | How many files were added? | `git diff --name-only --diff-filter=A $P $B \| wc -l` | 2 | 24.596 | 26.175 |
| 4 | Which files disappeared? | `git diff --name-only --diff-filter=D $P $B` | None | 22.884 | 25.258 |
| 5 | How many tracked paths changed? | `git diff --name-only $P $B \| wc -l` | 6 | 24.77 | 24.704 |
| 6 | Which commits touched the planner? | `git log -3 --format=%h $B -- packages/rows/src/plan.bl` | fde63160d8, 1953c0c0e9 | 311.755 | 461.936 |
| 7 | Which commit last touched the call graph? | `git log -1 --format=%h $B -- compiler/src/rust/world/graphs.zig` | 45f557d552 | 72.742 | 36.152 |
| 8 | What is the largest Zig source by bytes? | `git ls-tree -rl $B compiler \| rg '\.zig$' \| sort -k4nr \| head -1` | compiler/src/rust/tests/flow.zig, 281025 bytes | 102.542 | 61.985 |
| 9 | Which package source is largest? | `git ls-tree -rl $B packages \| rg '\.bl$' \| sort -k4nr \| head -1` | packages/lir/src/simplify/vectorize.bl, 461537 bytes | 339.71 | 576.243 |
| 10 | Which package has the most Blaze files? | `git ls-tree -r --name-only $B packages \| rg '\.bl$' \| cut -d/ -f2 \| sort \| uniq -c \| sort -nr \| head -1` | harness, 305 | 47.37 | 59.637 |
| 11 | How many paths share the same content with another path (extra copies)? | `git ls-tree -r $B \| cut -f1 \| cut -d' ' -f3 \| sort \| uniq -c \| awk '{s+=$1-1}END{print s}'` | 96 | 60.426 | 68.32 |
| 12 | How many executable files need mode preservation? | `git ls-tree -r $B \| rg -c '^100755'` | 4 | 53.257 | 89.975 |
| 13 | How many files would a compiler-only index read? | `git ls-tree -r --name-only $B compiler \| wc -l` | 1477 | 30.473 | 25.663 |
| 14 | Which source directories changed in the parent commit? | `git diff --name-only $P^ $P \| cut -d/ -f1-2 \| sort -u` | code-store, format-core, store | 30.957 | 21.717 |
| 15 | Which package has the most churn in the last 20 main commits by path touches? | `git log -20 --format= --name-only $P \| rg '^packages/' \| cut -d/ -f2 \| sort \| uniq -c \| sort -nr \| head -1` | entry, 266 | 121.865 | 96.412 |
| 16 | Which definitions of project policy apply to the rows package? | `git ls-tree -r --name-only $B -- AGENTS.md packages/AGENTS.md packages/rows \| rg 'AGENTS.md$'` | AGENTS.md and packages/AGENTS.md | 23.454 | 24.01 |

## Blaze measurements

The [row benchmark](/packages/ask-measure/src/main.bl) ran the same sixteen
questions on the same tree. It reads the paths, edits and history once.
All answers agreed with the baseline above. Questions 8 and 9 returned
the path, with the byte count shown above obtained from Git.

One worker on the shared Mac. Wall nanoseconds from Instant. 🧊 is the
first evaluation of each question after loading its input rows. 🔅 is
its immediate repeat over the same rows. Each rebuilds any temporary
collections. Neither includes Git, input decoding, compilation or startup.
No OS cache flush, no core pinning. Two samples cannot establish a speedup.

| Question | 🧊 ns | 🔅 ns |
|---|---:|---:|
| 1 | 2958 | 459 |
| 2 | 14709 | 5209 |
| 3 | 667 | 334 |
| 4 | 1333 | 417 |
| 5 | 375 | 167 |
| 6 | 6000 | 1000 |
| 7 | 1125 | 417 |
| 8 | 281958 | 217292 |
| 9 | 332125 | 454083 |
| 10 | 3994917 | 4553708 |
| 11 | 29924792 | 51077875 |
| 12 | 212125 | 117625 |
| 13 | 175458 | 184416 |
| 14 | 71458 | 9333 |
| 15 | 716625 | 688417 |
| 16 | 315334 | 291750 |

To reproduce from this checkout with the two pinned commits available,
feed five NUL-separated sections to the benchmark. The input assumes the
paths in this tree, with no tabs, newlines or renames in the selected diff.

```sh
B=b8f55d33de
P=491bbfaf73
{
    git ls-tree -r --format='%(objectmode) %(objectname) %(objectsize) %(path)' $B
    printf '\0'
    git diff --name-status $P $B
    printf '\0'
    git diff --name-only $P^ $P
    printf '\0'
    git log -20 --format= --name-only $P
    printf '\0'
    git log --format=@%h --name-only $B -- packages/rows/src/plan.bl compiler/src/rust/world/graphs.zig
} | blaze run packages/ask-measure
```

## Questions for the fact table

These are target calls over pinned typed inputs, not claims that a REPL
binding exists. In this checkout no complete pair of typed snapshots for B
and P was available. **Unknown** applies to every answer below. Both 🧊 and
🔅 times are unmeasured. The last column is the handoff to facttable. It
names the input that would settle the question. A missing row in an incomplete
scan cannot settle a negative question.

Use `records(slice)` to enter the existing row planner. Below, plural names
stand for queries over projections with their definition, context and place
preserved. The projections are requirements, not extra compiler analyses.
`id` and `site` name the selected definition and syntax place, `a` is a
caller allocator. Resolve yesterday and branch names once at query start.

| # | Question | One line | Needed from facttable or the store |
|---|---|---|---|
17 | Who can reach the network through this function? | `calls.recheck(id, mut scratch)` | First confirm network reachability for id in the same configuration. Supply resolved call edges, including indirect ones, and mark gaps.
18 | What must be checked again after this edit? | `dependencies.recheck(id, mut scratch)` | Union old and new dependency edges, including non-call uses.
19 | Which functions nearly do the same thing? | `shapes.join(shapes, similar).take(10)` | Normalized body features, a declared similarity metric and threshold. Similarity cannot prove equivalence.
20 | What slowed down since yesterday and which edit caused it? | `today.join(yesterday, same_case).where(.slowdown > 0).join(trials, attributed)` | Comparable whyslow runs, uncertainty and controlled change isolation. A commit timestamp is insufficient.
21 | Which eliminated checks returned here? | `changes.where(.restored())` | Matched check keys, operation and gone → stays transition.
22 | Who depends on this order? | `orders.where(.predecessor == site)` | Required order and consumer from flow/order, including the reason.
23 | Which allocations depend on input? | `allocations.join(input_flow, size_or_count_depends)` | Dependence of size, execution or multiplicity on an input. Unknown size alone proves nothing.
24 | Which functions does nobody call? | `incoming.where(.count == 0)` | Complete definition domain and incoming counts including callbacks, exported roots and generated calls.
25 | What test catches a wrong result at this line? | `mutations.where(.place == site && .killed)` | Named mutation, baseline pass and failing test under that mutation. Coverage alone cannot answer.
26 | Did the branch change meaning or machine code? | `review(a, parent, branch)` | Complete canonical meaning and machine-code digests scoped to one configuration, plus both fact snapshots.
27 | Which calls bind to another implementation now? | `changes.where(.kind == Target && .before != .after)` | Paired selected definitions and generic arguments at stable call sites.
28 | Which loop copies the most bytes? | `copies.join(visits, same_site).sort(-.total_bytes).take(1)` | Layout bytes and measured execution counts by run and loop.
29 | Which call consumes its third argument? | `arguments.where(.index == 2 && .mode == Move)` | Argument index and mode from the checked call, zero based.
30 | Which calls supply this value implicitly? | `given.where(.definition == id && .source == site)` | Implicit input and its source place.
31 | Which functions can fail in the same way? | `failures.group(a, .name, one)` | Resolved failure identities and propagation.
32 | Which assumptions support this answer? | `reasons.fix(a, rounds, ancestors).where(.known == Assumed)` | Complete because edges and certainty states.
33 | What changed in inferred types? | `changes.where(.kind == Type)` | Inferred type and stable correspondence across edits.
34 | Which loops lost vectorization? | `widths.where(.before > 1 && .after == 1)` | Both vector widths including explicit scalar results, same target and options.
35 | Where was this function inlined? | `inlined.where(.callee == id)` | Inliner decisions by instance and site.
36 | Which locks survive the final protected use? | `held.where(.last_use < .release)` | Per-path last use and release with comparable execution order.
37 | Which checks still lack a proof? | `checks.where(.state == Stays && .known == Open)` | Retention decision and certainty of the underlying obligation.
38 | Which public signatures changed on another branch? | `signatures.join(parent_signatures, same_id).where(.different)` | Export visibility, resolved signature and cross-branch identity. Include additions and removals separately.
39 | Which callers newly block after this edit? | `added.where(.effect == Blocks)` | Transitive effects with certainty on both heads.
40 | What changed in my answer since the last revision? | `watch.advance(a, tip)` | A fresh complete table for the same scope. Keep the previous one alive through consumption.

## Running a question

`commands().where(.name == "demo::read").count()` counts without collecting a vector.
`project.test().take(1).explain()` plans the row operations without invoking
the project test runner. The compiler-side `Table.where(.{ .target = id })`
selects a posting list. Call `explain()` on that query to see its choice.
A plain borrowed slice has no index and reports a scan. For a saved
`world --facts` answer from facttable, use `Table.fromWorld(a, bytes)` only
after the producer has finished successfully. An unread record fails the
load. The input does not certify which crates were included. Keep scope
and configuration with the pinned revision.

`Calls.recheck` uses the store's proposal walk. Each growing round adds
a previously absent identity. A round with no addition ends the walk.
Insufficient scratch returns an error. For general recursive rules use
the positive reachability engine from `codex/delta` and a finite round
limit including the final stable round. For example, over call edges:

```rust
let rows = row_delta::collect(records(edges), a, |e| (e.caller, e.dependency))?;
let mut watch = row_delta::callers(id, rounds).keep(a);
let initial = watch.apply(rows.rows())?;
```

See [retaining an answer](/packages/row-delta/README.md) for deletions.
Budget exhaustion is incomplete. Never publish the partial frontier as
an answer.
