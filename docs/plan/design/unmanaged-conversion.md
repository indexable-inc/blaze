---
status: plan
summary: "Converting the whole workspace in one batch, with no bridge left, from collections that store their allocator (`AVec`, `AString`, maps) to the unmanaged arena family (`FrameVec`, `FrameString`, `FrameMap`, `Arena<'a>` passed in): the classification of every allocator parameter and field, a ten-step signature procedure, the ast-grep rules and driver, the groups and order, and the risks."
date: 2026-11-27
---
# Unmanaged conversion: one batch, no bridge

Owner decision, 2026-11-27 17:04: "delete bridge and just change all code to the form we want".
`Alloc::arena()` and `Alloc::expect_arena()` (`crates/blaze-own/src/alloc_ref.rs`) are gone
(the first step, below: no route leads from an `Alloc` back to an `Arena`). A
function that builds arena-lived collections RECEIVES `arena: Arena<'a>`. HEAP-lived data keeps
`Vec<T, A>`. The forms and methods are the v3 contract's (the lane scratchpad's
`UNMANAGED-RULES-v3.md`; its section 8 is the old-form to new-form table with M/J marks); the
tree-wide shape counts are in [drop-with.md](drop-with.md#converting-the-tree).
This doc says WHICH sites convert, how, in what order, and what can go wrong.

Nothing here has been compiled. The numbers come from read-only analysis of `dedup-1127` on
2026-11-27 (scripts and every table in the lane's scratchpad `conv/`).

## A. Where each allocator comes from

Every function parameter and struct field whose type is an allocator (`Alloc<'a>`,
`SharedAlloc`, a generic `A: Allocator`, `Option<Alloc>`, `Bump`, `&Frame`, `Arena`, `Heap`,
`Root`) was found by a token-level scan of all 6,145 `.rs` files of the 249 workspace members.
Each call site was resolved to its candidate callees, and the origin of every allocator argument
was traced back to a source: an arena (`Frame`, `Bump`, `Erased<bump>`, `testing::arena()`, ...)
or a heap (`Heap::alloc`, `Root`, `testing::heap()`, `Global`, ...). The sources were then
propagated forward to a fixpoint. The output is `alloc-flows.tsv`, one row per parameter or field,
with its deciding origins (the first witness of each kind, with the chain of call sites it came
through).

| verdict | meaning | rows |
|---|---|---:|
| ARENA | only arenas reach it | 205 |
| ARENA* | arenas in production; only tests hand it a heap | 860 |
| ARENA-BY-TYPE | its type is a bump (`Bump`, `&Frame`, `Arena`) | 1,232 |
| HEAP / HEAP-BY-TYPE | only heaps reach it | 1,463 / 88 |
| MIXED | both reach it in production (446 of them only through a name collision) | 1,763 |
| UNFED | no resolved caller (trait objects, closures, macros) | 1,003 |
| ARENA-TEST / HEAP-TEST / MIXED-TEST | the item itself is test code | 190 / 2,172 / 206 |

That is 9,182 rows. Per crate: `alloc-flows-crates.tsv`.

What converts: 1,759 functions (1,594 non-test) with an ARENA or ARENA\* allocator parameter
or a `Bump` one (`converted-fns.tsv`), and 106 struct fields (97 non-test; `converted-structs.tsv`).

Precision, honestly:

- Resolution is by name, arity, call form and the receiver's type where a parameter, `let` or
  field declares it; no trait resolution, no macro expansion, no closures or function pointers.
  Dev-dependencies are not transitive; a crate's test items are invisible to other crates. A `?`
  on a verdict means one origin was not resolved.
- 446 MIXED verdicts come only from a method name with several families (`collisions.tsv`:
  `to_value` 74, `new_in` 43, `new` 36, `try_clone_in` 30, `allocator` 20, `run_proc_macro` 13,
  `clone_in` 11, `write` 11). They stay general, the safe side. blaze-data's `ToValue` (110
  impls, called with `Global` by blaze-audit) is the largest source of false MIXED.

## B. The signature procedure (ten steps)

Apply the steps in order to each allocator parameter or field. The first step that applies decides.

1. **Classify.** Look up the row in `alloc-flows.tsv`. Two allocator parameters of one function
   are classified separately: a scratch can convert while the output's allocator stays.
2. **HEAP stays exactly.** HEAP, HEAP-BY-TYPE, UNFED, every `SharedAlloc`, and every error that
   is `Send + 'static` (v3 section 0) keep their spelling.
3. **ARENA or ARENA\*** (`a: Alloc<'_>`, `alloc: Alloc<'a>`, `&Alloc`, `bump: Bump<'a>`, any
   name: `scratch`, `g`, `fn_alloc`): `arena: Arena<'a>`, first after `self`/`cx` (`'_` stays
   when no returned type names it); the body by rules 10, 20 and 30; what is left of the old name
   goes down as `arena.alloc()` (the allowed downgrade); an ARENA\* parameter's test heaps become
   `blaze_own::testing::arena()`, or `testing::with_arena(|arena| ..)` inside a
   `blaze_sim::check` case so each case's arena is freed (`crates/blaze-own/src/testing.rs:146`).
4. **A struct with an allocator field** beside its collections (`alloc`, `bump`, or a
   `frame: &'f Frame` field):
   every such field goes and the collections become Frame types; each method that read a deleted
   field or grows a collection takes `arena` first after `self`; a constructor that only stored
   the allocator loses it (`new_in(alloc)` becomes `const fn new()`), one that sizes keeps it; a
   public stateful type has no forwarding form, so its callers in other groups port in the batch.
5. **MIXED stays general** (`Alloc<'a>` / `Vec<T, A>`); an arena caller passes `arena.alloc()`.
   The exceptions are the 256 MIXED parameters fed by one or two production heap sites
   (`mixed-heap-sites.tsv`): `crates/blaze-audit/src/report.rs:44` (31, blaze-data `Global`),
   `crates/blaze-cli/src/names.rs:1706` (23), `crates/blaze-audit/src/audit.rs:232` (16),
   `crates/blaze-emit/src/lib.rs:649` (13). Each becomes ARENA when its site is handed a frame,
   the owner's call per site. The command-level heaps (`crates/blaze-cli/src/program.rs:140`,
   about 670 MIXED each) are not exceptions: a frame there grows garbage for a command (risk 1).
6. **A generic `alloc: A`** (`A: Allocator + Copy`), ARENA or ARENA\*: used only in locals,
   the type parameter goes and it becomes `arena: Arena<'a>`; a parameter of a struct the
   function returns or stores (`MemSsaOutput<A>`) converts with that struct when every
   construction is ARENA, else both stay generic. JUDGEMENT: 350 parameters, 207 in blaze-lir.
7. **A `frame: &'f Frame` parameter** used only to allocate becomes `arena: Arena<'f>` (the
   caller writes `frame.arena()`; the driver does this at resolved call sites); one that also
   resets, marks or makes children owns the frame, keeps `&Frame` and takes
   `let arena = frame.arena();` once (typed, not the bridge). JUDGEMENT: 699 non-test parameters.
8. **Traits.** A trait method converts only when its row and every impl's are ARENA; otherwise
   it keeps `Alloc<'a>` and arena callers downgrade. 113 trait methods in 69 traits (496 impl
   methods): 21 convert, 49 HEAP, 43 MIXED (`traits.tsv`). `ToValue::to_value` (110 impls),
   `CloneIn::try_clone_in` and `DefaultIn::try_default_in` stay allocator-generic.
9. **Sinks and returned buffers.** One trait covers "append to a growing buffer" per kind:
   `&mut AString` / `&mut String<A>` out-parameters become `&mut impl blaze_text::Put` (115
   functions; callers pass `&mut s` or `&mut fs.sink(&arena)`); `&mut AVec<'_, u8>` /
   `&mut Vec<u8, A>` become `&mut impl blaze_format::cursor::Put` (202; it is already implemented
   for `Vec<u8, A>`; callers pass `&mut fv.sink(&arena)`). An encoder returning `Vec<u8, Alloc>`
   (`Outcome::encode`) becomes `fn encode(&self, out: &mut impl Put)`, which ends that MIXED.
   `Writer` keeps `Own(alloc)` (grown across calls, a stored arena would break v3 section 3.2):
   record bytes go in `arena.alloc()`. A collection returned across a crate boundary converts
   with its function (58, `returns-cross-crate.tsv`; `signatures.tsv` lists every caller).
10. **Elements.**
    - Boxes: `Box::new_in(v, a)` / `ABox` becomes `FrameBox::new_in(&arena, v)` /
      `FrameBox<'a, T>` (9887d4fcf7; `T`, `[T]` and `dyn`; it drops its value).
      `Box::into_bump_ref(Box::new_in(v, a))`, which was never dropped before either, becomes
      `arena.put(v)`.
    - Freezing a vector: `leak()` / `into_bump_slice()` become `into_slice()`, which refuses at
      compile time a `T` that needs drop. Such a `T` takes `into_boxed_slice()` instead, a
      `FrameBox<'a, [T]>` whose drop runs the destructors.
    - Sorted and flat forms: `ASortedMap` / `ASortedSet` become `FrameSortedMap` /
      `FrameSortedSet`; `ATexts` / `ALists` become `FrameTexts` / `FrameLists`.
    - These stay on their current types (JUDGEMENT, not converted in this batch):
      - `ABTreeMap`, `ABTreeSet` and `BTreeMap::new_in`, unless the map stays under about 512
        entries with no interleaved random inserts (then `FrameSortedMap`);
      - `ARc` / `AArc` uses that rely on reference counts (`make_mut`, `into_inner`);
      - `ASoa` (later a `FrameVec` per column) and `APaths` (later `FrameTexts`).
    - A buffer that can pass `u32::MAX` elements is a `LargeFrameVec`.

The procedure was tested on 30 real parameters from 10 crates, three each, picked across verdicts
(`procedure-test.tsv`, before and after). It was ambiguous in six places, fixed above: `&A`
parameters, two allocator parameters on one function, two allocator fields on one struct, a
`&Frame` field, a constructor that sizes versus one that stores, a generic `A` used only in
locals. Three examples:

| site | verdict | before | after |
|---|---|---|---|
| `crates/blaze-ladder/src/front2/links.rs:195` | ARENA (3) | `fn taken_inputs<'a>(c: &CrateNames<'a>, alloc: Alloc<'a>) -> Result<AVec<'a, Spot>, _>` | `fn taken_inputs<'a>(arena: Arena<'a>, c: &CrateNames<'a>) -> Result<FrameVec<'a, Spot>, _>` |
| `crates/blaze-expand/src/kept.rs:126` | ARENA\* (4) | `pub fn new_in(alloc: Alloc<'a>) -> Asked<'a>` | `pub const fn new() -> Asked<'a>`, growing methods take `arena` |
| `crates/blaze-remote/src/exec.rs:259` | MIXED (9) | `pub fn encode<'o>(&self, alloc: Alloc<'o>) -> Vec<u8, Alloc<'o>>` | `pub fn encode(&self, out: &mut impl Put)` |

## C. The rewriter

The conversion used ast-grep rules (`--lang rust`), one per shape. The rule files were
removed in commit `6211797f43`. The table records the original passes.

| file | passes |
|---|---|
| `10-constructors.yml` | Vec, String, map, set, deque, sorted-map/set, texts and lists constructors; `vec_in!`; `collect_in`; `to_vec_in` to `from_slice_in`; `format_in!` to `frame_format!`; `text_in` to `frame_text_in`, `text_exact_in` to `text_exact_in_arena`; `Box::new_in` to `FrameBox::new_in` (or `arena.put` under `into_bump_ref`); `alloc_val` |
| `20-growth.yml` | one rule per receiver kind (vec, string, deque, map/set, sorted, texts, lists; the driver reads the kind from the binding), each naming only the methods that Frame type has: growing calls take `&arena` first; `entry(k)` / `try_entry(k)` take `&arena` (map and sorted); `.clone()` / `clone_in(a)` to `clone_in(&arena)` (vec, string, map); `shrink_to*` deleted; `leak`/`into_bump_slice` to `into_slice` (vec), `leak`/`into_bump_str` to `into_str` (string); `write!`/`writeln!`/`format_into!` through `.sink(&arena)` (string, byte vec). A name bound to two kinds, or rebound by a closure, is logged per site, not rewritten |
| `30-types.yml` | `AVec`, `Vec<T, Alloc>`, `AString`, `ADeque`, `HashMap`/`HashSet<.., Alloc>`, `ABox` to `FrameBox`, `ASortedMap`/`ASortedSet`, `ATexts`/`ALists` |
| `40-parameters.yml` | the parameter becomes `arena: Arena<'a>`; the downgrade |
| `50-struct-fields.yml` | the stored allocator field and its initializers |

Their placeholders (`__P__`, `__S__`, `__F__`, and pass 20's per-kind `__VEC__`, `__STR__`,
`__DEQ__`, `__MAP__`, `__SORTED__`, `__TEXTS__`, `__LISTS__`, `__SINK__`, `__ANY__`) match
nothing when a rule is run raw.

The driver is `conv/drive.py` in the lane's scratchpad (`uv run --script`; dry by default, into
a copy, with `--diff`; `--apply` writes). It restricts each rule to the converting functions'
exact ranges (`inside: {range: ..}` from ast-grep's own output) and runs, in order: struct
fields; parameters and the arena moved first; constructors; types; growth on bindings a
converted constructor or Frame-typed parameter declared and on converted structs' fields;
methods that gained the arena and their callers, to a fixpoint; call sites from
`signatures.tsv` reordered (a test heap becomes `testing::arena()`); constructors that no longer
need the arena; imports; the downgrade. ast-grep makes every edit; the driver writes only rule
files and the `fix` strings of parameter and argument lists (rule 72). Re-running it changes
nothing more.

Dry-run hit counts over the tree (each rule's matches inside converting functions):

Whole-tree dry run (2026-11-27, against the v4 rules, at 14ba6d0975, on a `git archive` copy of
the tree): 328 files rewritten, in a copy, by ast-grep. Hits per rule:

| pass | hits |
|---|---|
| parameters | `param-alloc` 764, `param-bump` 153, `param-generic` 3, `param-first` 812, `param-added` (methods of converted structs) 451, `param-added-caller` 11, `lifetime-named` 8 |
| struct fields | `field-decl` 106, `field-init` 127; constructors `ctor-no-arena` 17, `ctor-renamed` 4, `ctor-call` 52 |
| constructors | `vec-new` 1,239, `vec-with-capacity` 560, `vec-from-elem` 41, `vec-from-slice` 39, `vec-from-iter` 14, `collect-in` 2, `string-new` 121, `string-from-str` 157, `string-with-capacity` 12, `format-in` 25 (+ `format-in-own` 27, `format-in-bstd` 1), `text-in` 1, `map-new` 35, `set-new` 2, `deque-*` 6, `sorted-map-new` 1, `box-new` 5, `bump-put*` 84 |
| types | `type-avec` 1,178, `type-vec-alloc` 404, `type-astring` 210, `type-map` 56, `type-adeque` 3, `type-set` 3, `type-sorted` 2 |
| growth | `grow-vec` 3,612, `grow-string` 253, `grow-map` 35, `grow-deque` 1, `write` 42, `format-into` 19, `into-slice` 36, `into-str` 8, `entry` 2, `clone`/`clone-in` 3 |
| calls | `call-order` (signatures.tsv sites reordered) 5,454, `call-gained` 767 |
| what is left | `downgrade-alloc` 597, `downgrade-self-alloc` 231 (passed down as `arena.alloc()`), `imports` 313 |

Notes, which the writer acts on:

- 339 generic-`A` parameters were left alone (step 6).
- 182 callers of a method that gained the arena have no arena of their own.
- 130 growth sites were logged, not rewritten: 49 on a name bound to two kinds (or to a Frame
  and to something else), 81 inside a closure that rebinds the receiver's name.
- 2 functions already had a parameter named `arena` (blaze-mem's `&Arena`, in the superseded
  module-compile path); their allocator parameter is left.
- 9,328 calls whose name matches a converted signature have another arity (another family) and
  10,483 more match a name but no row places them (`std::fs::write` against a converted
  `write`): neither is an edit.
- No driver errors. `probe_clang.rs` (a `"$OUT_DIR"` literal in a copied argument list, which
  ast-grep read as a metavariable) now converts: copied text goes through a `replace` transform.
- No crate lacks a dependency the converted files name (blaze-text, blaze-own, blaze-hash).

v4 changes against the v3 run: per-kind method lists drop the rewrites onto methods a type lacks;
22 `grow-map` sites and 5 `map-new` were blaze-data's value `Map` (no longer matched); a
string's freeze is `into_str`; `.clone()` becomes `clone_in(&arena)`; qualified `format_in!` and
`format_into!(&mut v, ..)` are matched.

**Against the two human ports.** Dry runs on the pre-port files (`b294d4e818^` blaze-tokens
`build.rs`; `c7f4e81552^` blaze-expand `token_record.rs`):

- `build.rs`: 47 of the human's 55 added non-comment lines reproduced exactly (v4 rules; v3: 46
  of 54, counted with comments trimmed differently). Differences: an empty
  line where the field went, imports as a second `use` line, no `const fn`, no `Default` or size
  assert (human additions).
- `token_record.rs`: the driver writes the no-bridge form (`arena: Arena<'b>` first,
  `TokensBuilder::new()`, `out.context(arena, ..)`, `out.finish(arena)`); the human port, made
  before the decision, kept `alloc.expect_arena()`. Not made: `made.push(arena, ..)` at two sites
  (a receiver of an untracked struct; E0061 names them) and the `write_token`/`spell_token` split
  (step 9's `&mut impl Put` is the better form). Parameter lists come out on one line (format).

## D. The batch

**First step, one writer, before the fan-out** (brief `CONVERT-lib.md`).

The rules target the family already on the branch:

- in-place growth (51725edf4d);
- `FrameMap::entry` (41dd851635) and `with_capacity_in` (39dcbf853e);
- `frame_text_in` / `text_in_arena` / `text_exact_in_arena` (1712aad0fc);
- `frame_format!` and `FrameVec::from_slice_in` (24cc59f02c);
- `FrameBox` (9887d4fcf7);
- `FrameSortedMap` / `FrameSortedSet` (688f595144);
- `FrameTexts` / `FrameLists` (60e607fa30);
- `bstd::arena` (7f660bf057);
- `testing::with_arena`.

v3 section 7, built by the first step (branch `dedup-1127`):

- `FrameVec<'a, u8>::sink(&arena)` gives a `FrameBytes`, with its `blaze_format::cursor::Put`
  impl (`crates/blaze-own/src/frame_bytes.rs`, `crates/blaze-format/src/cursor/frame.rs`);
  `TokensBuilder::finish(arena)` returns the record as `&'b mut [u8]` in the arena;
- `ToValue` for `FrameVec`, `FrameString`, `FrameBox`, `FrameSortedMap` and `FrameSortedSet`
  (`crates/blaze-data/src/frame_types.rs`); none for `FrameMap` / `FrameSet`, whose hash order
  would reach the value;
- `Frame: Headed` (a45a2073ec);
- `Alloc::arena` / `expect_arena` deleted, with the header table's `arena` and `type_name`
  entries, `IsArena` and `BumpAlloc`'s specialization marker (`rustc_attrs` is off).

The bridge's uses went so:

- **The one production use**, `crates/blaze-expand/src/token_record.rs`: `token_record`,
  `Expansion::token_record`, `Expansion::write_record`, `kept::write_entry` and
  `Failed::write_record` take `arena: Arena<'b>` first and return the token record as
  `&'b [u8]`; the general callees (`parser_words`, `write_columns`, the record buffer) get
  `arena.alloc()`. Two callers outside blaze-expand still pass an `Alloc`: blaze-scope
  `names_record.rs` `failed_section` (the driver converts it with `encode`) and `resolve.rs`
  `expand_call`'s `write_entry` (its `alloc` is a call scratch's: `CallScratch` hands an
  `Arena<'_>` once the five `call_scratch` impls give `erased.arena()`).
- **Two tests in blaze-own** (`tests/arena.rs`) are deleted: that a bump gives an `Arena` and a
  heap gives none is now a fact of the types.
- **The blaze-mem asserts** (`frame.rs`) are replaced by a test that `frame.arena()`,
  `shared.arena()` and `local.as_arena()` each give a working arena.

`.arena()` on `Erased`, `Frame`, `CountingBump` and `TestArena` was never the bridge.

The 22 functions the classification lists in these crates are the allocator's own code (`Bump`'s
`Allocator` impl, `crates/blaze-own/src/alloc_ref.rs:708`) and blaze-mem's generic `OsString` /
`PathBuf` constructors: they stay, and the driver is not run on blaze-own or blaze-hash.

**Twelve writers, one owner per crate** (blaze-cli split by file: `engine_*.rs` vs the rest).
Each has a brief, `CONVERT-<group>.md`, in the scratchpad. The groups are listed in their compile
and error hand-out order, bottom of the dependency graph first:

| # | group | crates | fns | structs | MIXED left | HEAP left |
|---:|---|---|---:|---:|---:|---:|
| 1 | lib | blaze-own, -hash, -text, -mem, -format, -data | 22 | 1 | 104 | 141 |
| 2 | std | blaze-std, -sysmon, -spawn, -run | 73 | 8 | 21 | 113 |
| 3 | front | blaze-expand, -lower, -body-lower, -body, -borrow, -typeck, -consteval, -tokens | 93 | 3 | 208 | 38 |
| 4 | lir | blaze-lir, -flow, -flow-lower | 308 | 4 | 48 | 49 |
| 5 | store | blaze-remote, -cas, -cbor, -world, -code, -unit-graph, -drive, -base-tools | 123 | 12 | 37 | 54 |
| 6 | emit | blaze-emit, -export, -native, -launch-rt | 105 | 3 | 48 | 44 |
| 7 | scope | blaze-scope, -file-items, -surface | 292 | 28 | 126 | 33 |
| 8 | scripts | blaze-proc-macro, blaze-build-script | 191 | 2 | 54 | 52 |
| 9 | tail | 45 smaller crates (`groups.tsv`) | 124 | 10 | 480 | 1,311 |
| 10 | ladder | blaze-ladder | 217 | 13 | 488 | 152 |
| 11 | cli-rest | blaze-cli minus engine_*.rs | 171 | 17 | 28 | 111 |
| 12 | cli-engine | blaze-cli engine_*.rs | 40 | 5 | 68 | 278 |

**`signatures.tsv`** has 1,162 changed signatures; 1,040 are non-test.

- Columns: the old signature, the new one, the defining crate, the arena's old and new argument
  positions, and every resolved call site as file:line (`~` marks a name match with more than
  one family).
- 337 of the signatures are called from another crate.
- Call sites: 8,069 in non-test signatures, 4,460 unambiguous. Of those, 3,268 land in another
  crate's files, and its own group makes the edit.

**Mechanical vs judgement**, inside converting functions:

- Mechanical:
  - 3,563 constructor sites (`shape-counts.tsv`);
  - 4,859 growing calls on locally declared bindings;
  - the types, parameters and resolved call sites.
- Judgement:
  - 2,673 growing calls on receivers the driver cannot name (elements of nested vectors, fields
    of non-converted structs). The compiler names each one with E0061.
  - 350 generic `A` parameters and 699 `&Frame` parameters;
  - 317 sink out-parameters;
  - 18 `BTree*` constructors, which stay unless under the threshold, and 12 `clone_in` calls.

The 16 `Box::new_in` sites, the 21 `.entry(` calls and the 60 `leak` / `into_bump_slice` /
`into_boxed_slice` sites are now mechanical: `FrameBox`, `FrameMap::entry`, and an
`into_slice` that the compiler refuses for a `T` with drop. By these counts the work inside
converting functions is about 67% mechanical (8,498 sites) and 33% judgement (4,069).

### Reconciling with drop-with.md

[drop-with.md](drop-with.md#converting-the-tree) counts every mention of a form tree-wide as if
all of it converts, and finds 68% MECHANICAL / 32% JUDGEMENT by position. This plan converts
only what the flow analysis puts in an arena. Inside that scope the split comes out about the
same: 67% / 33%. Where the two differ:

| subject | drop-with.md | this plan | why |
|---|---:|---:|---|
| `alloc: Alloc` parameters converted | 4,403 (all; MECHANICAL "when every caller hands a bump") | 1,065 ARENA/ARENA\* rows + 1,232 by type | 1,551 HEAP, 1,763 MIXED and 1,003 UNFED stay `Alloc` (owner: HEAP data keeps `Vec<T, A>`) |
| stored `Alloc` fields deleted | 474 (JUDGEMENT) | 106 | the rest are fed by a heap or have no resolved constructor |
| collection fields | 4,512 (JUDGEMENT) | the fields of those 106 structs | a struct with no stored allocator converts only when its owner function does |
| constructor sites | about 21,000 | 3,563 | only the ones inside converting functions |
| `Global` / `Alloc::global()` roots | 978 (JUDGEMENT) | 0 | a `Global` feed makes the parameter HEAP; removing it is the rule-75 ratchet, not this batch |
| `.entry(k)` | 502, JUDGEMENT ("no entry") | 21, MECHANICAL | `FrameMap::entry` landed (41dd851635) |
| `Box::new_in` | 272, JUDGEMENT (`arena.put`, drop) | 16, MECHANICAL | `FrameBox` keeps the drop (drop-with.md's update, 1a963f71d4, agrees) |
| `format_in!` | two statements via `sink` | one `frame_format!` | `frame_format!` landed (24cc59f02c) |
| B-trees, refcounts, `ASoa`/`APaths` | JUDGEMENT | not converted in this batch | v3 section 5 |
| sim-test heaps | a `Frame` per case | `testing::with_arena` per case | the same idea; `with_arena` landed (51725edf4d) |

## E. Risks

1. **Memory: growth in long-lived frames.** A `FrameVec` (now `FrameVecIdx`) whose buffer is the
   arena's newest block grows in place (`try_extend_top`, `crates/blaze-own/src/indexed_vec.rs:678`);
   any other growth copies and leaves the old buffer in the arena until the frame resets.
   - Interleaved growth is the bad case: the 11 columns of `TokensBuilder`
     (`crates/blaze-tokens/src/build.rs:79`) take turns being newest, so the record's build peaks
     at up to twice the column bytes per frame.
   - Per-item frames bound this. A frame that lives for a command does not; such frames are the
     sources of `crates/blaze-cli/src/engine_script_reads.rs:1067` (reaching 464 parameters).
   - Size with `with_capacity_in` where a count is known (1,064 sites already do), and never turn
     a command-level heap into a frame to win a MIXED.
2. **Drop.**
   - `into_slice` refuses, at compile time, a `T` that needs drop
     (`crates/blaze-own/src/indexed_vec.rs:1291`). 60 `into_bump_slice`/`into_boxed_slice`/`leak`
     sites are in converting functions, e.g. `crates/blaze-cli/src/build/mod.rs` and
     `crates/blaze-cli/src/engine_native.rs:1013`. Each one with a drop type becomes
     `into_boxed_slice()`, a `FrameBox<[T]>` that runs the destructors.
   - `arena.put(v)` never runs `v`'s drop; the driver writes it only where a box was already
     leaked (`Box::into_bump_ref`, e.g. `crates/blaze-cli/src/engine_native.rs:1006`, a
     `StoredFiles`, and `crates/blaze-cli/src/native_module_compile.rs:2750`). Owned boxes become
     `FrameBox`, which drops.
   - A `FrameVecIdx` drops its elements (`crates/blaze-own/src/indexed_vec.rs:776`).
3. **Send/Sync.**
   - `Arena` is `!Send` and `!Sync`: it wraps `Alloc`, whose header is a `NonNull`
     (`crates/blaze-own/src/alloc_ref.rs:355`). `FrameVecIdx` is `Send`/`Sync` when `T` is
     (`crates/blaze-own/src/indexed_vec.rs:517`). A worker can read a `FrameVecIdx` it was sent but
     cannot grow it.
   - The 541 `SharedAlloc` parameters (the cross-thread arenas, e.g. blaze-mem's `SharedBump`)
     stay, by step 2.
   - Errors that cross threads stay HEAP. `ProbeAnswerer::id` returns `AString<'a>` errors to
     four crates (`crates/blaze-build-script/src/c_tasks_probe.rs:1338`); it is `'a`, so it may
     convert. Check that none is boxed into a `Send` error.
4. **Keys and records.**
   - `FrameVec`'s length is `u32`, so a byte buffer past 4 GiB fails to grow (it panics, naming
     the arena). Whole-file buffers in converting functions must be `LargeFrameVec` or stay HEAP:
     `crates/blaze-proc-macro/src/native_script.rs:1079` (`read_all` into `bytes`) and
     `crates/blaze-proc-macro/src/record.rs:531` (probe bytes).
   - `FrameVecIdx` and `Vec<T, A>` both hash the slice through `impl_vec_slice_traits!`
     (`crates/blaze-own/src/macros.rs:99`), so the conversion preserves key hashes.
   - No persist impl writes a container's own length field, and blaze-format's `Put` writes
     `len as u64` (`crates/blaze-format/src/cursor.rs:557`).
   - Record bytes stay in `Writer`'s `Vec<u8, A>`.
5. **Resolution misses.**
   - 1,003 UNFED and 446 collision-MIXED rows were not decided by flow. They stay general, which
     is safe.
   - An UNFED parameter that is really ARENA is a missed conversion, not a bug. A wrong ARENA is
     a compile error at a heap caller (the bridge no longer exists to hide it).
