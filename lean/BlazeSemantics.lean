import BlazeSemantics.AArch64
import BlazeSemantics.Air
import BlazeSemantics.RewriteVerify
import BlazeSemantics.TransVal

/-!
# BlazeSemantics — End-to-End Formal Semantics & Verified Optimizer Foundation

Umbrella module exporting the complete zero-TCB formal verification stack for Blaze
optimizer passes, declarative rewrite tables, and AIR → AArch64 translation validation:

- `BlazeSemantics.AArch64`: Unified AArch64 ISA operational semantics extending `BlazeAarch64`
  (zero ISA duplication), determinism & raw 32-bit word equivalence, 16/32/64-bit memory
  round-trips, all 10 `IntCond ↔ AArch64.Cond` NZCV flag theorems, and `BinaryVerifier` SFI bridge.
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
- `BlazeSemantics.Axioms`: Kernel `#print axioms` audit verifying all 29 master theorems rest
  solely on standard Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) with
  zero `sorry` and zero `Lean.ofReduceBool`.
-/
