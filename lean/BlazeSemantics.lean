import BlazeSemantics.AArch64
import BlazeSemantics.Air
import BlazeSemantics.RewriteVerify
import BlazeSemantics.TransVal
import BlazeSemantics.X86_64
import BlazeSemantics.X86TransVal
import BlazeSemantics.WasmGpu
import BlazeSemantics.NllSoundness

/-!
# BlazeSemantics — End-to-End Formal Semantics & Verified Optimizer Foundation

Umbrella module exporting the complete zero-TCB 4-target formal verification stack for Blaze
optimizer passes, declarative rewrite tables, and AIR → AArch64 / x86-64 / Wasm32-Wasm64 / GPU
translation validation:

- `BlazeSemantics.AArch64`: Unified AArch64 ISA operational semantics extending `BlazeAarch64`
  (zero ISA duplication), determinism & raw 32-bit word equivalence, 16/32/64-bit memory
  round-trips, all 10 `IntCond ↔ AArch64.Cond` NZCV flag theorems, and `BinaryVerifier` SFI bridge.
- `BlazeSemantics.X86_64`: Formal x86-64 ISA operational semantics (`RAX..R15`, `RIP`, `RFLAGS`,
  little-endian byte-addressed memory unified with `BlazeAarch64.Mem`), Intel SDM variable-length
  `REX.W` machine-byte encoder/decoder (`encodeX86`/`decodeX86`) with exact round-trip and length
  bounds (`1..15` bytes), raw machine-byte equivalence (`stepSeq_matches_stepsArch`), and all 10
  `IntCond ↔ X86_64.Cond` `RFLAGS` equivalence proofs (`x86_cmp_cond_matches_intCond`).
- `BlazeSemantics.Air`: Formal Blaze AIR SSA operational semantics (values, widths, poison/UB,
  expressions, basic blocks, fuel-bounded CFG execution, and Alive2 refinement).
- `BlazeSemantics.RewriteVerify`: Alive2-in-Lean verified peephole & strength-reduction engine
  with 30 machine-checked optimizer rules (`verifiedRules`), compositionality (`compose_sound`),
  strict polynomial termination order & strong normalization (`verifiedRules_strictly_terminating`,
  `tableStep_wellFounded`), and deterministic `.blzrules` / `#![no_std]` Blaze comptime exporters.
- `BlazeSemantics.TransVal`: Zero-TCB executable translation validators (`validateAirPass`,
  `validateAirPassChain`, `validateLowering`) with proved soundness theorems, concrete
  machine-checked end-to-end proofs down to raw 32-bit AArch64 machine words, and verified ISel
  comptime table exporter (`verifiedIselRules`, `renderBlazeIselTable`).
- `BlazeSemantics.X86TransVal`: Zero-TCB executable AIR → x86-64 translation validator
  (`validateX86Lowering`) with proved soundness (`validateX86Lowering_sound`,
  `validatePassChainAndX86Lowering_sound`, `validateX86Lowering_raw_bytes_sound`), concrete
  `decide`-verified Linux System V & Windows x64 raw machine-byte end-to-end proofs, and 26-rule
  declarative ISel exporter (`verifiedX86IselRules`, `renderBlazeX86IselTable`).
- `BlazeSemantics.WasmGpu`: Formal WebAssembly (`Wasm32`/`Wasm64`) stack-machine semantics,
  bounds-checked linear memory, exact W3C LEB128/opcode binary codec, and certified `AIR → WASM`
  translation validator (`validateWasmLowering_sound`, `validateWasmLowering_raw_bytes_sound`),
  plus formal GPU data-parallel thread-group semantics, Separation-Logic disjoint workgroup
  ownership (`GpuDisjointWrites`), and certified race-free `AIR → GPU` validator
  (`validateGpuLowering_sound`, `validateGpuLowering_race_free`, `execGpuMultiPhase_race_free`)
  with concrete `decide`-verified raw WASM bytecode and 4-lane GPU kernel proofs.
- `BlazeSemantics.NllSoundness`: Formal Lean 4 DTT soundness of full Rust NLL / Polonius CFG
  borrow checking: hierarchical `Place` paths and raw-address disjointness (`placesDisjoint_sound`,
  `struct_fields_0_1_disjoint`, constructive `canonicalLayout`), arbitrary CFGs with loop
  back-edges, two-phase borrows, and reborrow stacks, executable bounded RPO dataflow fixpoint
  checker (`checkNll`), master soundness theorem (`checkNll_sound : ∀ cfg, checkNll cfg = true →
  CfgMemSafe cfg`), `disjoint_field_borrows_safe`, `two_phase_borrow_sound`, and `decide`-verified
  Polonius Problem Case #3 (`polonius_conditional_return_safe`) plus loop/overlap/move/drop/dangling
  conflict rejections.
- `BlazeSemantics.Axioms`: Kernel `#print axioms` audit verifying all 126 master theorems rest
  solely on standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) with
  zero `sorry` and zero `Lean.ofReduceBool`.
-/
