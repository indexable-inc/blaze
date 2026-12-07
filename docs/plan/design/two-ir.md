---
status: plan
summary: "Blaze's 2-Flat-SoA-IR Architecture (untyped per-file flat SoA ZIR + unified two-stage typed SSA flat SoA SIL/AIR) plus an in-RAM DBSP/differential overlay over blaze-code-db and LtHash for < 1 ms live edits, a 3-phase strangler/whole-port execution plan with net-negative LOC deletion targets, and a differential blaze-sim DST oracle + bottom-up real-crate graduation ladder."
date: 2026-12-07
phase: partial
built: [crates/blaze-zir, crates/blaze-air, crates/blaze-code-db/src/diff_overlay.rs]
---
# Two Flat-SoA IRs and an In-RAM Differential Overlay

## Today

- `crates/blaze-zir` and `crates/blaze-air` have initial implementations that the `blaze-two-ir` binary exercises. Integration into the main compiler pipeline remains planned.
- Built: `crates/blaze-code-db/src/diff_overlay.rs` implements the differential overlay. Integration with the daemon, IDE, and REPL remains planned.

## Thesis

Blaze's current compiler pipeline translates source bytes across **seven overlapping intermediate representations and lowerings** before emitting machine code (`syntax::Tree` → `blaze-file-items::Outline` / `blaze-surface::FileItemsRoot` → `blaze-lower::LoweredRoot` → `blaze-typeck::BodyView` + sparse `Checked` side-tables → `blaze-flow::Flow` → `blaze-body::Body` → `blaze-body-flow` projecting back into `Flow` → `blaze-lir::Func`), coordinated by ~180k LOC of `crates/blaze-ladder/src/front2` glue. Every redundant lowering duplicates CFG construction, place projection tables, span attribution, and serialization traffic across L1/L2 caches.

This spec defines Blaze's end-state compiler core: **exactly two immutable, zero-copy, flat Structure-of-Arrays (SoA) IRs** plus **one in-RAM differential overlay** layered over stateless content-addressed storage:

1. **IR 1 — `ZIR` (`crates/blaze-zir`):** Untyped, per-file, flat SoA representation lowered directly from `crates/parser` tokens, with a cold item-relative span side-table, opaque macro-call nodes, and identical-format macro-expansion side-slabs. Zero dependency on types, name resolution, `cfg`, or other crates.
2. **IR 2 — `SIL/AIR` (`crates/blaze-air` unified with `crates/blaze-lir`):** Unified typed SSA flat SoA buffer with **single-buffer, two-stage in-place lowering** — Stage A high-level ownership/place/region ops checked in-place by borrowck, moveck, drop elaboration, and O(1) typed lints, then lowered in-place to Stage B raw SSA ops consumed directly by `aegraph` (hot path) and TPDE `DirectFastIselSink` (cold path, `lir_op_allocs == 0`) — paired with check-once polymorphism, Swift-style witness tables, and PGO-guided hot specialization.
3. **In-RAM Differential Overlay (`crates/blaze-code-db/src/diff_overlay.rs`):** Thin DBSP Z-set overlay over persistent `crates/blaze-code-db` (`CodeDb`/`CodeDbTx`) and `crates/blaze-cas` (`LtHash`, `HomogeneousRibbon`, `PtrHash`, plain segments) delivering `< 1 ms` live daemon/IDE/REPL edit latency while preserving 100% stateless CAS durability and cold-restart determinism ([bottom.md](bottom.md)).

---

## 1. Current Seam Inventory & Duplication Audit

Measured non-test physical source lines under each crate's `src/` (2026-12-07):

| Crate / Seam | Non-test LOC | Primary IR / Record | Structural Overlap Replaced |
|---|---:|---|---|
| `crates/parser` | 18,637 | `Tokens<'t>` (`&[u32]`), `Output` event words | **Kept** — feeds `ZIR` directly in one pass |
| `crates/syntax` | 35,074 | `Parse<T>`, lossless green `Tree`, `TextRange` | Compiler hot-path tree replaced by `ZIR` |
| `crates/blaze-file-items` | 11,534 | `Outline`, file-relative `Item` rows | Subsumed into `ZIR` per-item directory |
| `crates/blaze-surface` | 12,153 | `FileItemsRoot` v4, `ModuleDeclsRoot`, `ImplRow` | `FileItemsRoot` replaced by `ZIR` header |
| `crates/blaze-expand` | 21,731 | `TokenStream`, `Expansion`, `CtxNode` hygiene | **Kept** — emits identical-format `ZirSlab` |
| `crates/blaze-lower` | 21,223 | `LoweredRoot` v7 (`Node { a..f: u32, tag, flags }`) | Deleted — replaced by `ZIR` |
| `crates/blaze-typeck` | 86,738 | `BodyView` + `Checked<'a>` (`bzchkd13`, 20+ sparse SoA tables) | Emits Stage-A `AirFunc` directly; drops sparse side-tables |
| `crates/blaze-flow-lower` | 34,745 | Lowers `BodyView`+`Checked` → `Flow<A>` | Deleted — Stage-A `AirFunc` *is* the borrowck IR |
| `crates/blaze-flow` | 15,783 | `Flow<A>` (`PlaceRow`, `StmtRow`, `LoanRow`), Tier-1/2 borrowck | Analysis kept; duplicate `Flow<A>` builder deleted |
| `crates/blaze-borrow` | 7,771 | `relate::Cx`, `FlowConstraints` | **Kept** — emits constraints onto Stage-A `AirFunc` |
| `crates/blaze-body-lower` | 9,857 | Lowers `BodyView`+`Checked` → `blaze_body::Body` | Deleted — second AST re-walk eliminated |
| `crates/blaze-body` | 11,975 | `Body` / `BodyRoot` v1 / `BZIR01` (duplicate CFG+places+loans) | Deleted — subsumed by `AirFunc` |
| `crates/blaze-body-flow` | 3,630 | Projects `blaze_body::Body` *back* into `Flow<A>` | Deleted — zero round-trip projection |
| `crates/blaze-body-drops` | 2,769 | Drop elaboration copy over `blaze_body::Body` | Deleted — in-place over Stage-A `AirFunc` |
| `crates/blaze-body-build` | 9,433 | Lowers elaborated `Body` → `blaze_lir::Func` | Deleted — replaced by Stage-A→B in-place pass |
| `crates/blaze-hlir` | 14,371 | `HlirModule` RVSDG (`ValColumns`, `NodeColumns`, `RegionColumns`) | Structured GPU/combinator ops fold into Stage-A `AirFunc` |
| `crates/blaze-build` | 54,924 | `LayoutCx`, `Instance`, `WitnessBodyTarget`, `VtableRef`, AST→LIR | Keeps layout/vtable/witness engine; drops legacy AST→LIR |
| `crates/blaze-ladder` | 237,597 | `crates/blaze-ladder/src/front2` (179,708 LOC) orchestration glue | Collapses as `ZIR` + `AIR` remove 5 inter-stage adapters |
| `crates/blaze-lir` | 164,963 | `Func<A>` / `View<'a>` + `LirTables` + `aegraph` | **Kept & unified** as Stage-B plane of `AirFunc` |
| `crates/blaze-emit` | 123,407 | `DirectFastIselSink<'a>`, V3 `MFunc`/`misel`/`mra`/`mencode` | **Kept** — streams directly from Stage-B `LirSink` |
| `crates/blaze-lint` | 35,727 | `SEQ_DFA` (`bstd::automaton::TokenDfa`) + typed lints | **Kept** — runs over `ZIR` tokens/tags and Stage-A `AIR` |

Four root duplications dominate compile latency and codebase complexity:

1. **4x front-end syntax transforms:** Every source file is tokenized (`parser`), optionally tree-built (`syntax`), outlined (`blaze-file-items` / `blaze-surface`), lowered to untyped nodes (`blaze-lower`), and re-indexed into `TypeckBody` (`BodyView`) before type checking starts.
2. **Sparse `Checked` side-tables force double lowering:** `blaze_typeck::Checked<'a>` (`bzchkd13`) stores 20+ parallel side-tables (`expr_ty`, `pat_ty`, `adjusts`, `callees`, `expr_defs`, `captures`, `capture_places`, `closures`, `call_using_args`, `local_region_owners`, `findings`) keyed by `ExprId`/`PatId`. Both `blaze-flow-lower` and `blaze-body-lower` must independently re-walk the body AST, re-apply adjustments, re-desugar pattern matches, and re-construct drop scopes.
3. **3x overlapping CFG/place/statement IRs:** `blaze-flow::Flow<A>`, `blaze-body::Body` (`BZIR01`), and `blaze-lir::Func` each define separate local tables, basic block ranges, operand pools, and span columns. `blaze-ladder`'s kept-body path literally builds `blaze_body::Body`, projects it *back* into `Flow<A>` via `blaze-body-flow`, elaborates drops into a second `Body` copy via `blaze-body-drops`, verifies again, and finally lowers to `blaze_lir::Func` via `blaze-body-build`.
4. **Disk-oriented commits on interactive keystrokes:** `crates/blaze-code-db` (`CodeDb` / `CodeDbTx`, `BZDB01` superblock + ring WAL + append slab) and `crates/blaze-cas` guarantee crash-safe cold restarts, but interactive daemon/IDE/REPL sessions lack an in-RAM differential layer for sub-millisecond single-item propagation.

---

## 2. IR 1 — Untyped Per-File Flat SoA (`ZIR`, `crates/blaze-zir`)

### 2.1 Contract and Invariants

- **Pure per-file function:** `lower_file(bytes: &[u8], edition: Edition, ext: Extensions) using (alloc: Alloc<'_>) -> ZirFile` consumes only the file's bytes, edition, and enabled Blaze extensions. It has **zero dependency** on types, name resolution, `CrateGraph`, `cfg` evaluation, or any other file or crate.
- **Record format (`BZZIR01`):** One 8-byte-aligned, verify-once (`blaze-format`, Rule 74) immutable record per file, mapped or `pread` directly in place with zero heap allocation (`ZirView<'a>`). Zero stored allocators (`using alloc: Alloc<'_>`).
- **Direct streaming from `crates/parser`:** `parser::Tokens<'t>` and parser event words lower straight into `ZIR` columns in one linear pass without building a `syntax::Tree`, `Outline`, `FileItemsRoot`, `LoweredRoot`, or `TypeckBody`.

### 2.2 Exact Flat SoA Column Layout (`ZirFile` / `ZirView<'a>`)

```text
ZirView<'a> (magic = b"BZZIR01\0", 8-byte aligned sections)
├── Hot Instruction Columns (length = N_inst, indexed by ZirInst(u32))
│   ├── tags:  &'a [u8]          // ZirTag: item decls, mod/use/glob, MacroCall, Attr, CfgGate,
│   │                            //   FnSig, AdtSig, TraitSig, ImplHead, untyped lexical SSA ops,
│   │                            //   Block, MatchArm, Closure, Async, UsingClause, Refine, Machine
│   ├── flags: &'a [u8]          // Visibility, unsafe/const/async/pure, extension bits
│   ├── data:  &'a [u64]         // Inline payload: (lhs: u32, rhs: u32) | ExtraRef(u32) | lit64
│   └── extra: &'a [u32]         // Variable-length operand/arg/generic/field/attr/macro payloads
│
├── Per-Item Directory (length = N_item, indexed by ItemIdx(u32); replaces FileItemsRoot v4)
│   ├── item_kind:       &'a [u8]        // Fn, Struct, Enum, Trait, Impl, Mod, Use, MacroDef, MacroCall...
│   ├── item_flags:      &'a [u16]       // HasInnerItems, HasNonInertAttr, HasMacroCall, CfgGated...
│   ├── item_parent:     &'a [u32]       // Parent ItemIdx or NONE
│   ├── item_name:       &'a [u32]       // Offset+len into strings pool
│   ├── item_disambig:   &'a [u32]       // Deterministic sibling disambiguator
│   ├── item_sig_range:  &'a [RangeU32]  // [start, end) in ZirInst for signature / header
│   ├── item_body_range: &'a [RangeU32]  // [start, end) in ZirInst for body (lazy-parsed on demand)
│   ├── item_sig_hash:   &'a [[u8; 32]]  // BLAKE3 of normalized signature ZIR (0 spans, 0 whitespace)
│   └── item_body_hash:  &'a [[u8; 32]]  // BLAKE3 of normalized body ZIR (0 spans, 0 whitespace)
│
├── Cold Item-Relative Span Side-Table (NEVER hashed into item_sig_hash / item_body_hash)
│   ├── inst_span_delta:  &'a [u16]      // Compact item-relative (lo_delta, len) or overflow sentinel
│   ├── span_overflow:    &'a [ItemSpan] // Full { lo: u32, hi: u32 } item-relative spans (> 64 KiB)
│   ├── item_file_starts: &'a [u32]      // File-relative byte start per item (presentation only)
│   └── line_starts:      &'a [u32]      // File newline offsets (materialized only when printing)
│
└── Pools
    ├── strings:    &'a [u8]             // UTF-8 identifiers, literals, attribute text
    ├── raw_tokens: &'a [u32]            // Packed 4-byte parser token words (macros + SEQ_DFA lints)
    └── hygiene:    &'a [CtxNode]        // Structural hygiene chain (empty for root source files)
```

**Cache & Invalidation Properties:**
- **10 bytes/instruction hot footprint** (`1 B tag + 1 B flags + 8 B data`): ~6 instructions per 64-byte cache line. Cold spans (`inst_span_delta`, `item_file_starts`, `line_starts`) sit in separate trailing pages and never enter L1 during hashing, name resolution, or type checking.
- **Span-free structural hashing by construction:** `item_sig_hash` and `item_body_hash` hash normalized `(tags, flags, data, extra, strings)` slices with local binding indices instead of byte offsets. Reformatting, editing comments, or reordering items in a file changes `item_file_starts` / `line_starts` only and leaves every `item_sig_hash` and `item_body_hash` **byte-identical** ([token-keys.md](token-keys.md), `crates/blaze-code-db` `SemanticItemId`).
- **Lazy body lowering for large files:** Outlining a 30k-line file populates the per-item directory and signature ranges while leaving untouched body ranges as `raw_tokens` slices lowered to `ZirInst` on first demand (or re-lowering only the edited item range on incremental edits).

### 2.3 Opaque Macro-Call Nodes and Identical-Format Expansion Side-Slabs

Macros never mutate or splice into a parent file's `ZIR` buffer:

1. **Opaque `MacroCall` node in parent `ZirFile`:** Every macro invocation (item, statement, expression, pattern, type, attribute, or derive) emits a single `ZirTag::MacroCall` row whose `extra` payload records `MacroCallExtra { path_inst: ZirInst, place: MacroPlace, delim: u8, tok_start: u32, tok_len: u32, hygiene_ctx: u32 }`. The call's raw input tokens live untouched in `raw_tokens[tok_start..tok_start + tok_len]`.
2. **Expansion produces an identical-format `ZirSlab`:** `crates/blaze-expand` executes declarative rules, built-in derives/macros, Tier-0 `#[blaze::reflect]`, or Tier-1 Lean-4 AArch64 SFI proc-macros and streams the output tokens directly through `crates/parser` into a `ZirSlab` sharing the **exact `ZirView<'a>` column layout (`BZZIR01`)**, keyed by `(macro_content_hash, call_tokens_hash, call_hygiene, reads)`.
3. **Origin & `Hole` side-columns:** A `ZirSlab` appends two cold columns — `origin_map` (mapping slab `ZirInst` → call-site/def-site span) and `holes` (`line!()`, `column!()`, `file!()`, `module_path!()` resolved only at presentation or literal evaluation) — plus structural `hygiene: &[CtxNode]`.
4. **Uniform traversal without re-splicing:** `crates/blaze-scope` (R1–R11 module cells), `crates/blaze-typeck`, and `crates/blaze-lint` address instructions by `(SlabId, ZirInst)` (`SlabId(0)` = source file; `SlabId(k)` = expansion side-slab `k`). This eliminates `blaze-lower`'s `expanded_text` byte-buffer concatenation and prevents macro expansions from invalidating untouched sibling items in the parent file.

### 2.4 Direct O(1) Token & Structural Lints on `ZIR`

`crates/blaze-lint`'s const-compiled `SEQ_DFA` (`bstd::automaton::TokenDfa`) runs directly over `ZirView::raw_tokens` per item, while structural syntactic rules scan `ZirView::tags` in one linear pass — eliminating the separate re-lexing and `syntax::Tree` construction path.

---

## 3. IR 2 — Unified Typed SSA Flat SoA (`SIL/AIR`, `crates/blaze-air` + `crates/blaze-lir`)

### 3.1 Single-Buffer, Two-Stage Architecture

`AirFunc` (`BZAIR01`) unifies `blaze-typeck::Checked`, `blaze-flow::Flow<A>`, `blaze-body::Body`, and `blaze-lir::Func` into **one flat typed SSA SoA buffer** that transitions **in-place** from high-level ownership/semantic ops (**Stage A**) to canonical low-level machine-targetable SSA ops (**Stage B**), sharing `crates/blaze-lir/src/func.rs`'s proven 9 hot op/block columns + split `LirTables` metadata:

```text
AirFunc<'a, S: AirStage>  (single frame-arena SoA buffer; S = StageA | StageB)
├── Core 9 Hot Columns (shared verbatim with crates/blaze-lir/src/func.rs)
│   ├── ops:          Vec<u8>   // 0x00..0x7F = Stage-B canonical LIR ops
│   │                           // 0x80..0xBF = Stage-A ownership/place/region ops
│   │                           // 0xC0..0xDF = Stage-A polymorphic/structured/compute ops
│   ├── flags:        Vec<u8>   // PURE, TRAP_FREE, NOALIAS, LINEAR, CONSTANT_TIME, CONVERGENT
│   ├── tys:          Vec<u16>  // Stage A: AirTy (into poly_tys); Stage B: concrete blaze_lir::Ty
│   ├── data:         Vec<u32>  // Inline operand / PlaceId / LoanId / SlotId / SigId
│   ├── extra:        Vec<u32>  // Operand lists, block args, switch arms, witness args
│   ├── attrs:        Vec<u32>  // Cold MemAttrsRec index (0 = none)
│   ├── locs:         Vec<u32>  // Cold position-free SpanRef index (0 = none)
│   ├── block_starts: Vec<u32>  // Contiguous block instruction ranges (SSA block params, 0 phis)
│   └── block_kinds:  Vec<u8>   // Normal, Cleanup, Catch, Terminate
│
├── Split Metadata Tables (LirTables: sigs, slots, refs, datas, compounds, intrinsics, asms, spans)
│
└── Stage-A Ownership & Semantic Scratch Columns (freed on Stage-A -> Stage-B transition)
    ├── poly_tys:          PortableTys<'a>             // Generic/parametric types + region vars
    ├── places:            Vec<PlaceRow>               // Parent-indexed place projections (Field, Fields,
    │                                                  //   Deref, DerefBox, Index, ConstIndex, Downcast)
    ├── loans:             Vec<LoanRow>                // { place, BorrowKind, origin, at_inst }
    ├── subsets:           Vec<(InstId, Origin, Origin)> // Base outlives constraints (at Mid(inst))
    ├── local_origins:     Lists<Origin>               // Per-local live & no-drop origins
    ├── known_outlives:    Vec<(Origin, Origin)>       // Placeholder / where-clause bounds
    ├── drop_flags:        BitCol                      // Populated in-place by drop elaboration
    └── check_summary:     CheckSummary                // Sealed Reads, opaque hidden tys, consts, findings
```

### 3.2 Stage A: High-Level Typed SSA (In-Place Borrowck, Moveck, Drops & Typed Lints)

`crates/blaze-typeck` walks `ZirView<'a>` once — reading external facts exclusively through its sealed `World`/`Reads` recorder (`Seal`) — and emits Stage-A `AirFunc` directly:

- **Stage-A Ownership & Semantic Ops (`0x80..0xDF`):**
  - `BorrowPlace { kind: Shared | Mut | TwoPhase | Shallow | Out, place, loan } -> &'r [mut|out] T` (including disjoint view borrows `&self.{a, b}` via `Proj::Fields` bitmask)
  - `TwoPhaseActivate(loan)` (RFC 2025 activation at method call entry)
  - `LoadPlace(Copy | Move, place) -> T` and `StorePlace(place, val)`
  - `ProjectPlace(base, proj) -> Place`
  - `DropPlace(place)` and `DropWith(place, ctx_val)` (for `#[blaze::linear]` and unified `using alloc: Alloc<'_>` containers; see [using-alloc-unification.md](using-alloc-unification.md))
  - `StorageLive(local)` / `StorageDead(local)`
  - `CallPoly { callee, witness_args, using_args, args } -> R`
  - `MakeClosure` / `Suspend` (async coroutine yield points) / `Assume` / `RefineCheck` / `RegionMap` / `RegionReduce` (structured GPU/combinator ops absorbing `crates/blaze-hlir`)
- **In-Place Verification Directly on Stage A (Zero IR Copies):**
  1. **Move & Initialization Analysis (`moves::inits`):** Operates directly on Stage-A basic blocks and `places` using the exact `Point::start(i) = 2*i`, `Point::mid(i) = 2*i+1` lattice from `crates/blaze-flow` (accesses/kills at `Start`, loans/base subsets at `Mid`).
  2. **Tiered Borrow Check (`try_certify_linear_flow` → Tier 1 → Tier 2 Polonius):** Consumes Stage-A `BorrowPlace`, `LoadPlace`, `StorePlace`, `DropPlace`, `TwoPhaseActivate`, `loans`, and `subsets` directly in place, emitting `FlowSafetyProof` without constructing `Flow<A>`.
  3. **In-Place Drop Elaboration & `DropWith` Elision:** Runs `moves::drop_kind` once over Stage-A `DropPlace` / `DropWith` instructions. Dead drops rewrite in-place to `Op::Nop`; static drops resolve to direct drop calls; conditional drops bind SSA boolean drop flags; `DropWith<Alloc<'_>>` on `BumpAlloc` regions with `!needs_drop::<T>()` elides in-place to **0 instructions**.
  4. **O(1) Typed Lints:** A single linear sweep over Stage-A `ops`, `tys`, `flags`, and `places` executes all typed lints (`args_inline`, `capability`, `pod_check`, `unsafety`, `discarded_error`, `Send`-across-`Suspend`, effect/purity checks, and `Secret<T>` constant-time IFC) and appends item-relative `TypedFinding`s to `check_summary`.

### 3.3 Stage A → Stage B In-Place Lowering & Dual Backend Paths

Once Stage A passes verification, a single linear pass lowers `0x80..0xDF` instructions in the same arena buffer into canonical Stage-B `0x00..0x7F` SSA ops (`SlotAddr`, `Load`, `Store`, `PtrAdd`, `Call`, `CallIndirect`, `Switch`, `Br`, `Jump`):

- **Non-escaping locals stay pure SSA:** Locals never targeted by a live address-taken `BorrowPlace` promote directly to SSA values and block parameters during lowering — eliminating the `alloca` + `mem2reg` round-trip entirely.
- **Address-taken locals map to `SlotRec`:** Only escaping/indirectly-borrowed locals allocate stack slots in `LirTables::slots`; `ProjectPlace` + `LoadPlace`/`StorePlace` lower directly to `SlotAddr`/`PtrAdd` + typed `Load`/`Store` with exact `MemAttrsRec` alignment and `NOALIAS` provenance from borrowck!
- **Coroutines, closures, enums, and drops:** `Suspend` splits into poll/drop state machines using the exact live-across-suspend set from Stage A; closures lower to aggregate structs + call shims; enums lower using `crates/blaze-build`'s `LayoutCx` niche layouts.
- **Stage-A columns drop immediately:** `places`, `loans`, `subsets`, `local_origins`, and `known_outlives` are reclaimed with the scratch arena before backend codegen begins.
- **Verify-once Stage-B proof token (`VerifiedAir<'a, StageB>`):** A single SIMD scan (`ops.iter().all(|&op| op < 0x80)`, 16–32 bytes/cycle) seals the buffer into `VerifiedAir<'a, StageB>`, statically guaranteeing no high-level ownership op can ever reach codegen.

Two zero-copy backend paths consume Stage B directly:

| Path | Target Workload | Mechanism | Key Invariant |
|---|---|---|---|
| **Cold / Tier-0 Path** | Unprofiled, loop-free, or live-edited functions (`blaze run` / `blaze test` / REPL) | Stage-A→B lowering streams Stage-B ops directly into `DirectFastIselSink<'a>` (`crates/blaze-emit/src/opt/direct_isel.rs` implementing `blaze_lir::LirSink`) → frame-arena `MFunc` → `allocate_mfunc_tpde_forward` → `insert_prologue_epilogue` → `mverify(PostRa)` → `mencode_preverified` → `bzcode10` (`crates/blaze-tier/src/record/form.rs`) | **`lir_op_allocs == 0`** (deforested; zero Stage-B op-column allocation) |
| **Hot / Tier-1 & `--release` Path** | Hot JIT tier-ups, `--compile-all`, `--aot-experimental` | `VerifiedAir<'a, StageB>` feeds `aegraph` (`crates/blaze-lir/src/simplify/aegraph.rs`: single-pass dominator-tree e-graph, `ScopedGvn`, `DiseqTable`, `ScopedCtxEq`, `Op::Assume`, `Flags::PURE` call GVN, bottom-up cost extraction, integrated DCE) → V3 `MFunc` backend (`misel` → `mopt` → `msched` → `mra` → `mencode`) → `bzcode10` + optional `crates/blaze-formal/src/tv.rs` translation validation | Single-pass mid-end; zero fixpoint loops; optional zero-TCB TV proof |

### 3.4 Polymorphic Check-Once, Swift Witness Tables, and Hot-PGO Specialization

1. **Check once per generic definition:** `ZIR` → Stage-A `AirFunc` (typeck, borrowck, moveck, drop elaboration, typed lints) executes **once** per generic item — never once per concrete instantiation — producing one polymorphic Stage-A `AirRecord` keyed by the item's `ZIR` hash and sealed `Reads`.
2. **Cold generics execute via shared Swift-style witness tables:** By default, a polymorphic Stage-A `AirRecord` lowers Stage-A→B **once** into a single shared `bzcode10` body taking explicit value-witness and protocol/trait-witness table pointers (`(size, align, stride, drop_fn, clone_fn, trait_method_ptrs...)`), integrating directly with `WitnessBodyTarget` (`crates/blaze-build/src/instance.rs`) and `VtableRef` (`crates/blaze-build/src/vtable.rs`). Cold generic codegen scales in **O(generic definitions)** rather than O(monomorphizations).
3. **Hot-PGO monomorphic specialization:** `WitnessSpecializationPlanner` (`crates/blaze-cli/src/pgo_store.rs`) reads the content-addressed join-semilattice PGO table (`BPG3` / `BLZPGO01` `CallContextKey` weights) and selects only the top-weight `(caller, callee, type_shape)` contexts within the specialization budget. Selected contexts re-run Stage-A→B lowering with concrete `Layout` substitution into devirtualized, inlinable Stage-B `AirFunc` → `aegraph` → `bzcode10`, and publish atomically into the runtime call slot via one release store.

---

## 4. In-RAM Differential Overlay over `blaze-code-db` + `LtHash` (`crates/blaze-code-db/src/diff_overlay.rs`)

### 4.1 Design Goal: `< 1 ms` Live Edits Without Weakening Stateless CAS

Persistent `crates/blaze-code-db` (`CodeDb` / `CodeDbTx` over `BZDB01` alternating superblock, ring WAL, and append-only slab in `crates/blaze-code-db/src/store.rs`) and `crates/blaze-cas` (plain content-addressed segments, `HomogeneousRibbon` filter, `PtrHash`, `LtHash`) are designed for crash-safe, stateless cold restarts (Rule 51). For interactive daemon, IDE/LSP, and `blaze repl` loops, mutating disk on every keystroke or rebuilding module tables from scratch adds unnecessary milliseconds.

`DiffOverlay<'a>` is a **thin, strictly ephemeral, in-RAM DBSP / differential Z-set overlay** stacked over an immutable `VerifiedSnapshot` and `blaze-cas` plain store:

```text
Live Daemon / IDE / REPL Query
   │
   ▼
DiffOverlay<'a>  (in-RAM Z-set deltas + LtHash fingerprints; 0 disk writes)
   │  miss -> fall through read-only
   ▼
VerifiedSnapshot (crates/blaze-code-db) + Plain CAS Segments (crates/blaze-cas)
```

### 4.2 Z-Set Delta State and Exact Reverse-Read Propagation

- **Signed Z-set deltas (`Δ`):** Every editable layer holds only changed entries with integer multiplicity (`+1` inserted, `-1` retracted):
  - `delta_zir: Map<FileId, ZirOverlayEntry>` — newly lowered `ZirFile` for edited buffers plus the item-level diff `ΔItems: Vec<(ItemKey, HashDelta)>`.
  - `delta_scopes: ZSet<(ModuleId, Ns, Name), Binding>` — propagated incrementally through `blaze-scope`'s glob-edge graph via DBSP fixpoint operators without touching unaffected modules.
  - `delta_impls: ZSet<(TraitKey, SelfShape), ImplRow>` — sparse impl-bucket delta.
  - `delta_air: Map<ItemKey, AirOverlayEntry>` — re-checked Stage-A `AirFunc`, `CheckSummary`, and item-relative findings.
  - `reverse_reads: ReverseReadIndex` — built **strictly from each cached record's exact sealed `Reads` list** (never a hand-maintained speculative dependency graph). When a fact `q` changes, `reverse_reads` yields the exact set of items whose sealed read list contains `q`.

### 4.3 O(1) Homomorphic State Fingerprinting & Early Cutoff with `LtHash`

`crates/blaze-cas/src/lthash.rs` already ships pure `#![no_std]` `#![blaze::sans_io]` `LtHash([u16; 1024])` (2,048 bytes of 1,024 independent wrapping `u16` lanes expanded via BLAKE3 XOF, supporting `add`, `remove`, `combine`, `subtract`, and `checksum`).

1. **O(1) incremental aggregate digests:** Each module export class, impl bucket, crate declaration set, and active workspace view maintains a running `LtHash`. Editing `k` items updates the affected aggregate digest in **O(k)** (`h.remove(&old_digest); h.add(&new_digest)` — ~150 ns/item via NEON/AVX-512 lane arithmetic).
2. **Instant early cutoff:** If an edit leaves `item_sig_hash` unchanged (body-only edit), the module's export `LtHash` and impl-bucket `LtHash` deltas are **zero** (`Δ = 0`). Scope propagation, impl-bucket updates, and all caller checks terminate immediately — only the edited body's Stage-A `AirFunc` re-runs.
3. **Algebraic equivalence with stateless CAS:** Because `LtHash` forms a commutative abelian group (`(Z / 2^16 Z)^1024`), applying any sequence of live overlay deltas in RAM yields the **byte-identical `LtHash::checksum()`** as committing the resulting files to `CodeDb` and rebuilding cold from scratch.
4. **Zero-weakening durability:** On explicit save/commit/build, `CodeDbTx` flushes only dirty `BZZIR01` / `BZAIR01` / `bzcode10` records to `blaze-cas`, commits one `AlternatingSuperblock` flip, and clears `DiffOverlay` (`Δ = ∅`). If the daemon crashes or restarts at any point, zero corrupted state exists on disk; the next invocation resumes cleanly from the last committed `VerifiedSnapshot` and CAS segments.

### 4.4 Single-Body Live Edit Latency Budget (`< 1 ms` P99, Apple M-Series)

| Step | Work | Target Budget |
|---|---|---:|
| 1. Incremental `parser → ZIR` | Re-parse edited file (or item range for >10k-line files) into `ZirFile` | `80–250 µs` |
| 2. Item diff + `LtHash` cutoff | Diff `item_sig_hash`/`item_body_hash`, confirm `Δ_sig == 0` | `~1 µs` |
| 3. Single-body `ZIR → Stage-A AIR` | Typeck + in-place moveck/borrowck/drops + O(1) typed lints | `150–400 µs` |
| 4. Live Tier-0 slot swap (optional) | Stage-A→B → `DirectFastIselSink` (`lir_op_allocs == 0`) → `bzcode10` slot store | `150–300 µs` |
| **Total** | **Edit → diagnostics (`230–650 µs`) / Edit → live JIT swap (`< 1 ms`)** | **`< 1,000 µs`** |

---

## 5. Three-Phase Strangler / Whole-Port Execution Plan (Net-Negative LOC)

Each phase follows Rule 24 (**whole-ports**: once parity reaches 100%, delete the replaced layer in the same wave so no dual pipeline lingers) and Rule 30 (**one concept, one home**).

### Phase 1 — Unify `blaze-flow` Borrowck/Moveck Directly onto `Checked` SSA

- **Scope:** Introduce `crates/blaze-air` Stage-A columns (`ops`, `flags`, `tys`, `data`, `extra`, `block_starts`, `places`, `loans`, `subsets`, `local_origins`, `known_outlives`, `drop_flags`). Emit Stage-A ownership SSA directly from `crates/blaze-typeck` (alongside `CheckSummary`). Port `crates/blaze-flow`'s `try_certify_linear_flow`, `moves::inits`, `tier_one`, `tier_two`, and `moves::drop_kind` to operate directly on Stage-A `AirFunc`, wiring `crates/blaze-borrow` constraints straight into `subsets`.
- **Invariant checks:**
  - 100% pass parity on all rustc moveck/borrowck fixtures and `crates/blaze-flow` planted-bug DSTs.
  - `moves::drop_kind` drives both borrowck and drop elaboration from one single function over Stage-A `AirFunc`.
  - Sealed `Reads` completeness oracle (`crates/blaze-typeck`) catches every planted unrecorded read.
- **Deletion targets:** Delete `crates/blaze-flow-lower` (-34.7k LOC), `crates/blaze-body-flow` (-3.6k LOC), `crates/blaze-flow`'s standalone `Flow<A>` builder (~-6k LOC), and `crates/blaze-ladder/src/front2/borrows.rs` re-lowering glue (~-5k LOC).
- **Phase 1 net LOC delta:** **`~-40k to -45k LOC`**.

### Phase 2 — Unify `Checked` + `blaze-body` + `blaze-lir` into One Flat Typed SSA Buffer

- **Scope:** Merge Stage-A `AirFunc` and `crates/blaze-lir::Func` into the single-buffer two-stage `AirFunc` (`BZAIR01`). Implement the single-pass Stage-A→B in-place lowering (in-place drop elaboration + `BumpAlloc` `DropWith` 0-inst elision, non-escaping SSA local promotion, coroutine poll/drop split, closure/enum/aggregate lowering, witness-table polymorphic lowering + PGO `WitnessSpecializationPlanner` monomorphic specialization). Route Stage B directly to `DirectFastIselSink` (cold Tier-0) and `aegraph` (hot Tier-1 / `--release`). Absorb `crates/blaze-hlir` structured GPU/combinator ops into Stage-A `AirFunc`.
- **Invariant checks:**
  - `VerifiedAir<'a, StageB>` SIMD invariant (`all op < 0x80`) enforced at every backend entry point.
  - `DirectFastIselSink` `lir_op_allocs == 0` scaling assertion on cold/loop-free functions.
  - Witness-table vs monomorphic differential equivalence + `crates/blaze-formal/src/tv.rs` translation validation.
  - Full `blaze build --aot-experimental` + `blaze-fact-shim` smoke pass.
- **Deletion targets:** Delete `crates/blaze-body` (-12.0k LOC), `crates/blaze-body-lower` (-9.9k LOC), `crates/blaze-body-drops` (-2.8k LOC), `crates/blaze-body-build` (-9.4k LOC), `crates/blaze-typeck` legacy sparse `Checked` tables & `bzchkd13` codecs (~-18k LOC), `crates/blaze-build` duplicate AST→LIR lowering (~-35k LOC), and duplicate `crates/blaze-hlir` lowering glue (~-8k LOC).
- **Phase 2 net LOC delta:** **`~-80k to -95k LOC`**.

### Phase 3 — Collapse `syntax` / `blaze-file-items` / `blaze-lower` / `blaze-surface` / `front2` into `ZIR` + Wire In-RAM Overlay

- **Scope:** Implement `crates/blaze-zir` (`BZZIR01`) lowering directly from `crates/parser` events, and route `crates/blaze-expand` directly into identical-format `ZirSlab`s. Port `crates/blaze-scope` (R1–R11 module cells), `crates/blaze-typeck`, and `crates/blaze-lint` (`SEQ_DFA` + structural rules) onto `ZirView<'a>`. Enable `crates/blaze-code-db/src/diff_overlay.rs` (`DiffOverlay` + `LtHash` early cutoff) for daemon, IDE, and `blaze repl`.
- **Invariant checks:**
  - Byte-identical `ZirFile` across 1-thread vs N-thread execution; zero `item_sig_hash`/`item_body_hash` churn across formatting, comment, or item-reordering edits.
  - 100% pass rate on all R1–R11 randomized completion-order name-resolution DSTs.
  - `DiffOverlay` `LtHash::checksum()` matches cold `CodeDb` rebuild checksum across `crates/blaze-sim` edit/crash/fault DSTs with typed `plants!` negative controls.
  - Measured `< 1 ms` P99 single-body edit latency in daemon/REPL span profiles.
- **Deletion targets:** Delete `crates/blaze-file-items` (-11.5k LOC), `crates/blaze-lower` (-21.2k LOC), `crates/blaze-surface` file/item wrappers (~-9k LOC), `crates/syntax` compiler-path tree/glue (~-25k LOC), and `crates/blaze-ladder/src/front2` orchestration glue (~-110k to -140k LOC).
- **Phase 3 net LOC delta:** **`~-150k to -185k LOC`**.

**Cumulative Net Impact:** **`~-270k to -325k net LOC` deleted** across all three phases while collapsing 7 overlapping IRs into 2 flat SoA IRs and achieving sub-millisecond live edits.

---

## 6. Verification & Graduation Ladder

No phase ships on unit-tested islands (Rule 102) or code review alone (Rule 43). Every phase and final cutover is gated by two mandatory verification engines:

### 6.1 Differential DST Oracle (`crates/blaze-sim`)

Built on `crates/blaze-sim` (`Tape`, `Config::cases`, `shrink`, `differ`, `SimLimits`/`Tape::tiny_cap`, `StorageFaultSwarm`, and typed `plants!` negative controls):

- **Program Generator:** Synthesizes **thousands of deterministic `#![no_std]` Rust programs** from a single shrinkable `Tape`, exercising:
  - Borrows & lifetimes (shared, `&mut`, two-phase, reborrows, loops, NLL/Polonius edge cases, `&out T`, disjoint view borrows).
  - Moves, partial moves, drop order, conditional drop flags, and `DropWith<Alloc<'_>>` elision.
  - Enums, discriminant niches, nested pattern matching, match guards, and exhaustiveness.
  - Generics, trait bounds, associated types, witness-table dispatch vs hot-PGO monomorphization.
  - Declarative & attribute macros, hygiene (`$crate`, def-site vs call-site), nested expansions, and `Hole` spans.
  - Closures (`Fn`/`FnMut`/`FnOnce`), precise field captures, `async` coroutines, and `using` capabilities.
- **Live Oracle Assertion:** Every generated program compiles and runs through **both** the new 2-IR pipeline and the current pipeline as a live reference oracle, asserting:
  1. **Identical accept / reject verdict** (and matching diagnostic class: syntax, name, type, move, borrow, lint).
  2. **Identical runtime outputs** (return value, exit code, drop-order trace, trap/panic class, and emitted output bytes via `bzcode10` execution).
  3. **Overlay & durability equivalence:** Random sequences of live edits, rollbacks, and injected `StorageFaultSwarm` crashes assert `DiffOverlay` + `LtHash` produces byte-identical results and checksums to a cold stateless rebuild from `CodeDb`/`blaze-cas`, backed by planted-bug controls that prove the oracle catches stale reads, dropped invalidations, and torn commits.
- **Automatic shrinking:** Any divergence shrinks deterministically via `blaze-sim::shrink` to a minimal `BLAZE_SIM_TAPE` regression test before work proceeds.

### 6.2 Bottom-Up Real-Crate Graduation Ladder

Real-world parity is proven **rung by rung** from zero-dependency leaf crates up to full self-hosting and external flagship workspaces. No rung advances until the previous rung hits **100% diagnostic, test, and runtime parity**:

1. **Rung 1 — Tiny `#![no_std]` Leaf Crates:** `crates/blaze-ids` (6.4k LOC) and `crates/blaze-cas` (25.3k LOC, including `LtHash`, `HomogeneousRibbon`, `PtrHash`, plain segments). Validates core `#![no_std]` lowering, slices, bit-packing, borrowck, and `bzcode10` execution with minimal dependency fan-out.
2. **Rung 2 — Core Runtime, Standard Library & Compiler Backend:** `crates/blaze-std` (`bstd`), `crates/blaze-core`, and `crates/blaze-lir` (165.0k LOC). Validates `using alloc`, `Soa`, `DropWith`, sans-IO machines, heavy macro-generated columns (`columns!`), polymorphic witness tables, and self-compiling the optimizer.
3. **Rung 3 — Full Self-Host & External Flagship Workspaces:** Full `crates/blaze-cli` self-host (building and testing the entire Blaze workspace with the 2-IR Blaze binary, including `blaze build --aot-experimental` + `blaze-fact-shim`) plus full `reth` and `tempo` workspaces (Tier-1/Tier-2 proc macros and `build.rs`, deep trait solving, async/closures, massive incremental graphs).
4. **Atomic Legacy Deletion:** Once Rung 3 achieves **100% parity**, delete all legacy intermediate IRs and adapters (`syntax` compiler path, `blaze-file-items`, `blaze-lower`, `blaze-flow-lower`, `blaze-body`, `blaze-body-lower`, `blaze-body-flow`, `blaze-body-drops`, `blaze-body-build`, and legacy `front2` shims) cleanly in **one whole port** (Rule 24).

---

## 7. Speed-of-Light & Silicon Floor Summary

- **Memory bandwidth & cache locality:** `ZIR` (10 B/inst hot stream) and `AIR` (8–12 B/inst hot stream) scan sequentially at L1/L2 bandwidth with cold spans segregated to separate pages, replacing pointer-heavy trees and 7-pass copying.
- **Zero phase barriers (`Max`, never `Sum`):** `ZIR` lowering, Stage-A `AIR` checking, Stage-A→B lowering, and `DirectFastIselSink`/`aegraph` emission all run as item-grain forward-wake tasks on `crates/blaze-engine` with zero crate-wide barriers.
- **SIMD & custom-silicon boundary:** `LtHash` (`[u16; 1024]`) updates at 16–32 lanes/cycle on NEON/AVX-512 (~150 ns/edit); `VerifiedAir<StageB>` (`all op < 0x80`) validates at 32 B/cycle via SIMD MSB test. On single hosts (Macs and 128-core Linux servers), software SIMD BLAKE3 + `LtHash` sits within <=10% of memory-bandwidth floor; inline FPGA/SmartNIC BLAKE3+FEC acceleration only pays off in >100k-core distributed remote CAS fleets.
