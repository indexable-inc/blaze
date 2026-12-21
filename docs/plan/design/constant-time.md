---
status: plan
phase: partial
built: [crates/blaze-lint/src/marks.rs, crates/blaze-lint/src/engine.rs, crates/blaze-enc-a64/src/enc.rs]
unbuilt: [crates/blaze-lir/src/const_time.rs]
summary: "First-class PL constant-time verification stack across blaze-lint, blaze-lir, and blaze-emit: two-level information-flow control (Secret<T>/Choice + #[blaze::constant_time]), constant-time-preserving compilation (CT-PC) that prevents branch reintroduction, and ARMv8.4 FEAT_DIT hardware timing enforcement on Apple Silicon and ARM64 servers."
date: 2026-12-03
---
# Constant-Time Verification and Compilation

## Where it stands

- Built: `#![blaze::constant_time]` / `#[blaze::constant_time]` scope tracking and `blaze::constant_time` division lint (`crates/blaze-lint/src/marks.rs`, `crates/blaze-lint/src/engine.rs`), and AArch64 `FEAT_DIT` (`msr DIT, #1` / `msr DIT, #0`) instruction encoders (`crates/blaze-enc-a64/src/enc.rs`).
- Not built: `bstd::Secret<T>` / `Choice` surface types, SSA constant-time information-flow verifier (`crates/blaze-lir/src/const_time.rs`, deferred until `FnAttrs::CONSTANT_TIME` is wired end-to-end), and CT-PC optimizer preservation flags.

Cryptographic code in mainstream Rust relies on fragile conventions (`subtle`, `black_box` barriers) that LLVM is legally allowed to undo during optimization: turning branchless `select` masks back into conditional branches, folding Barrett reductions into variable-latency `udiv`, or spilling secret masks into table lookups. Because blaze owns the entire stack—surface linter (`crates/blaze-lint`), low-level SSA IR (`crates/blaze-lir`), and native codegen (`crates/blaze-emit`)—constant-time execution is enforced as a first-class compiler property rather than a best-effort library idiom.

## 1. Two-Level Information-Flow Control

Inspired by FaCT, CT-Wasm, and CompCert-CT, secrecy is enforced at two complementary layers:

### Level 1 — Surface Types and Scope Marks (`bstd` + `crates/blaze-lint`)

- **Secrecy types (planned in `bstd`):** zero-cost `#[repr(transparent)]` wrappers `Secret<T>` and `Choice` whose operations only expose branchless arithmetic, bitwise masks, and `ct_select`. Neither implements `Branch`, `PartialEq -> bool`, or unchecked division; transitioning a value from secret to public requires an explicit `declassify` call at an audited boundary.
- **Scope marks (built in `crates/blaze-lint`):**
  - Crate/module inner attribute `#![blaze::constant_time]` (parsed by `RootMarks::read` in `crates/blaze-lint/src/marks.rs`, carried in `Scope::constant_time` and `Scope::key`).
  - Item-level attribute `#[blaze::constant_time]` (tracked in `crates/blaze-lint/src/engine.rs` and propagated to child item scopes).
  - Source-level `Rule::ConstantTime` (`blaze::constant_time`, template `Template::ConstantTimeDiv`) flags variable-latency division and remainder operators (`/`, `/=`, `%`, `%=`) inside any `constant_time` scope—catching KyberSlash-class hazards before lowering—unless explicitly suppressed with a documented `#[expect(blaze::constant_time, reason = "..")]`.

### Level 2 — SSA Information-Flow Verifier (`crates/blaze-lir/src/const_time.rs`)

After lowering to LIR (`blaze_lir::View`), `verify_constant_time_in` runs a sans-IO, explicit-allocator, bounded monotone fixed-point analysis (`CtPolicy`, `CtReport<A>`, `CtViolation`):

1. **Taint sources:** entry-block parameters named in `CtPolicy::secret_params` and any additional SSA values in `CtPolicy::secret_values`.
2. **Transitive propagation across SSA and stack spills:**
   - Propagates secret taint through every LIR operation and across CFG edges into target block parameters (phi nodes).
   - Tracks local stack-slot provenance (`PtrOrigin::{Unknown, Slot(SlotId), AnySlot}`) from `Op::SlotAddr` through `Op::PtrAdd`, `Op::PtrWithAddr`, `Op::Freeze`, `Op::Select`, and block parameters. Storing a secret into a slot (via `Op::Store`, `Op::AtomicStore`, `Op::AtomicRmw`, `Op::Cmpxchg`, `Op::Memcpy`/`Op::Memmove`, `Op::Memset`, `Op::MaskedStore`/`Op::Scatter`) taints that slot so any subsequent load from it becomes secret-tainted transitively.
3. **Exhaustive per-instruction checks (all 148 `Op` variants classified):**
   - **Allowed branchless select:** `Op::Select` with a secret condition taints its result and emits **zero violations**. This is the blessed constant-time conditional primitive.
   - **`CtViolationKind::SecretBranch`:** secret value controlling `Op::Br`, `Op::Switch`, or the callee pointer of `Op::CallIndirect` / `Op::InvokeIndirect` / `Op::TailCallIndirect`.
   - **`CtViolationKind::SecretMemoryAddress`:** secret value used as an address or pointer offset in `Op::PtrAdd`, `Op::PtrWithAddr`, `Op::FromExposed`, `Op::Load`, `Op::Store`, atomics, bulk memory ops, masked loads/stores, or gather/scatter (cache-timing leak).
   - **`CtViolationKind::VariableLatencyOp`:** secret operand to `Op::Udiv`, `Op::Sdiv`, `Op::Urem`, `Op::Srem` (KyberSlash), floating-point `Op::Fdiv`/`Op::Frem`/`Op::Sqrt`, short-circuiting `Op::Memcmp` (including comparisons of secret-tainted stack slots), or secret-length `Op::Memcpy`/`Op::Memmove`/`Op::Memset`.
   - **`CtViolationKind::SecretCall`:** secret value (or pointer to a secret-tainted stack slot) passed to a callee, target intrinsic, or `asm!` block not listed in `CtPolicy::allowed_callees` / `allowed_intrinsics` (which preserve taint onto the return value) or `CtPolicy::declassify_callees` / `declassify_intrinsics` (which intentionally return public values).

## 2. Constant-Time-Preserving Compilation (CT-PC)

Static verification on source or IR is insufficient if a downstream optimization pass breaks the constant-time property—the classic LLVM failure mode where `SelectOptimize`, `SimplifyCFG`, or `DAGCombiner` converts a branchless `select` into a conditional branch or folds arithmetic into `udiv`.

Owning `crates/blaze-lir` and `crates/blaze-emit` lets blaze enforce CT-PC directly across the pipeline:

| Pipeline Stage | CT-PC Invariant |
| --- | --- |
| `crates/blaze-lir/src/simplify/` | In a `constant_time` function, no pass may turn `Op::Select` into `Op::Br`/`Op::Switch`, introduce `Op::Udiv`/`Op::Sdiv`/`Op::Urem`/`Op::Srem`, or synthesize a lookup table indexed by a secret value. |
| `crates/blaze-lir/src/const_time.rs` | Runs **after** LIR simplification and inlining (immediately before codegen), so every transformed SSA instruction and stack spill is verified on the exact IR handed to the emitter. |
| `crates/blaze-emit` (baseline & `opt`) | `Op::Select` lowers unconditionally to AArch64 `csel` / `csinc` / `csinv` / `csneg` (never `b.cond`, `cbz`, `cbnz`, `tbz`, or `tbnz`). Register spills and reloads use fixed frame offsets (`sp`/`fp + const`). |

## 3. ARMv8.4 Hardware Data Independent Timing (`FEAT_DIT`)

Even branchless, division-free machine code can exhibit operand-dependent microarchitectural latency (e.g. early-out multipliers, zero-value data speculation, or data-memory-dependent prefetchers such as DMP on Apple Silicon) unless the core is placed in Data Independent Timing mode (`PSTATE.DIT = 1`).

`crates/blaze-enc-a64/src/enc.rs` provides verified AArch64 `FEAT_DIT` encoders (pinned in `crates/blaze-enc-a64/src/enc_tests.rs` against ARM ARM DDI 0487 C5.2.4 / C6.2 and Apple Silicon's ARMv8.4 assembler):

| Helper (`crates/blaze-enc-a64/src/enc.rs`) | Assembly | Encoding | Purpose |
| --- | --- | --- | --- |
| `enc::msr_dit_enable()` | `msr dit, #1` | `0xd503_415f` | Set `PSTATE.DIT = 1` on CT entry |
| `enc::msr_dit_disable()` | `msr dit, #0` | `0xd503_405f` | Clear `PSTATE.DIT = 0` |
| `enc::mrs_dit(rt)` | `mrs xt, dit` | `0xd53b_42a0 \| (rt & 31)` | Save caller's `PSTATE.DIT` (bit 24) |
| `enc::msr_dit_reg(rt)` | `msr dit, xt` | `0xd51b_42a0 \| (rt & 31)` | Restore caller's `PSTATE.DIT` on CT exit |

### Nested Constant-Time Call Protocol

To avoid clearing an outer constant-time caller's `DIT = 1` bit when an inner constant-time helper returns, the planned `#[blaze::constant_time]` prologue/epilogue saves and restores `DIT` rather than unconditionally executing `msr dit, #0`:

```asm
; prologue (on targets with FEAT_DIT, e.g. Apple Silicon M1-M4 / Neoverse)
mrs x16, dit       ; save prior PSTATE.DIT (bit 24)
msr dit, #1        ; enforce hardware data-independent timing
...
; epilogue
msr dit, x16       ; restore exact prior PSTATE.DIT
ret
```

## 4. Verification and Planted-Bug Controls

Per Blaze's testing discipline (`bstd` skill), verification includes both positive/negative cases and a planted-bug control:

- **`crates/blaze-lir/src/const_time.rs` unit tests:**
  1. Branchless `Op::Select` + integer arithmetic/bitwise ops over secret inputs pass with 0 violations.
  2. Secret-dependent `Op::Br` fails with `CtViolationKind::SecretBranch`.
  3. Secret-dependent `Op::Udiv` / `Op::Urem` by `3329` (KyberSlash) fails with `CtViolationKind::VariableLatencyOp`.
  4. Secret-indexed `Op::PtrAdd` + `Op::Load` fails with `CtViolationKind::SecretMemoryAddress`.
  5. Secret spilled into a stack slot (`Op::SlotAddr` + `Op::Store`), reloaded (`Op::Load`), and branched on is caught transitively (`SecretBranch`).
  6. **Planted-bug control:** disabling stack-slot taint propagation (`propagate_slots = false`) on test #5 misses the violation (`0 violations`), proving test #5 genuinely exercises spill tracking.
  7. Callee policy check: unverified callee flags `SecretCall`, `allowed_callees` permits the call while preserving return taint, and `declassify_callees` clears return taint.
- **`crates/blaze-lint/src/tests.rs` (`constant_time_scope_and_div_lint`):** verifies `#![blaze::constant_time]` / `#[blaze::constant_time]` parsing, `RootMarks` and `Scope` key isolation, child-scope propagation, `/`/`/=`/`%`/`%=` detection, `#[expect(blaze::constant_time, reason = "..")]` suppression (refusing bare `#[expect]` without a reason), and silence on Barrett/bitwise code.
- **`crates/blaze-enc-a64/src/enc_tests.rs`:** pins exact binary fields and hex constants for `msr_dit_enable`, `msr_dit_disable`, `mrs_dit`, and `msr_dit_reg`.

## 5. Remaining Work

1. Add `FnAttrs::CONSTANT_TIME` in `crates/blaze-lir/src/func.rs` and lower `#[blaze::constant_time]` / `Secret<T>` parameter marks from MIR to LIR.
2. Invoke `blaze_lir::const_time::verify_constant_time_in` as a hard gate before emission for any `FnAttrs::CONSTANT_TIME` function.
3. Guard `crates/blaze-lir/src/simplify/` and `crates/blaze-emit/src/opt/` passes on `FnAttrs::CONSTANT_TIME` so no rewrite breaks CT-PC.
4. Emit the nested `mrs dit` / `msr dit, #1` / `msr dit` prologue and epilogue automatically in `crates/blaze-emit` when `FEAT_DIT` is enabled on the target ISA.
