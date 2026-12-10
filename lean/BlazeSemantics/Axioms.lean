import BlazeSemantics.AArch64
import BlazeSemantics.Air
import BlazeSemantics.RewriteVerify
import BlazeSemantics.TransVal

/-!
# BlazeSemantics.Axioms — Kernel Axiom Audit

Prints the exact Lean 4 kernel axioms depended on by every master theorem in
`BlazeSemantics.{AArch64, Air, RewriteVerify, TransVal}`.

Every theorem below must depend ONLY on standard Lean 4 kernel axioms
(`propext`, `Classical.choice`, `Quot.sound`) — ZERO `sorryAx`, ZERO custom axioms,
and ZERO `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`).

Run directly with:
```sh
cd lean && lake env lean BlazeSemantics/Axioms.lean
```
-/

-- AArch64 operational semantics & BinaryVerifier SFI bridge
#print axioms BlazeSemantics.AArch64.step_deterministic
#print axioms BlazeSemantics.AArch64.stepSeq_append
#print axioms BlazeSemantics.AArch64.stepSeq_matches_stepsArch
#print axioms BlazeSemantics.AArch64.store16_load16_same
#print axioms BlazeSemantics.AArch64.store32_load32_same
#print axioms BlazeSemantics.AArch64.cmp_cond_matches_intCond
#print axioms BlazeSemantics.AArch64.stepSeq_cmp_csel
#print axioms BlazeSemantics.AArch64.masked_offset_in_slice_bounds
#print axioms BlazeSemantics.AArch64.verified_blob_sfi_memory_bounds

-- Blaze AIR operational semantics & CFG determinism/monotonicity
#print axioms BlazeSemantics.Air.exprRefines_trans
#print axioms BlazeSemantics.Air.blockRefines_trans
#print axioms BlazeSemantics.Air.runAirCfg_deterministic
#print axioms BlazeSemantics.Air.runAirCfg_mono

-- Verified rewrite rule table, compositionality, and strong normalization
#print axioms BlazeSemantics.RewriteVerify.verifiedRules_all_sound
#print axioms BlazeSemantics.RewriteVerify.verifiedRules_count
#print axioms BlazeSemantics.RewriteVerify.verifiedRules_names_unique
#print axioms BlazeSemantics.RewriteVerify.verifiedRules_strictly_terminating
#print axioms BlazeSemantics.RewriteVerify.verifiedRules_instantiate_weight_lt
#print axioms BlazeSemantics.RewriteVerify.tableStep_wellFounded
#print axioms BlazeSemantics.RewriteVerify.compose_sound

-- Certified translation validators & concrete end-to-end AIR → AArch64 proofs
#print axioms BlazeSemantics.TransVal.validateAirExpr_sound
#print axioms BlazeSemantics.TransVal.validateAirPass_sound
#print axioms BlazeSemantics.TransVal.validateAirPassChain_sound
#print axioms BlazeSemantics.TransVal.validateLowering_sound
#print axioms BlazeSemantics.TransVal.validatePassAndLowering_sound
#print axioms BlazeSemantics.TransVal.validatePassChainAndLowering_sound
#print axioms BlazeSemantics.TransVal.validateLowering_raw_words_sound
#print axioms BlazeSemantics.TransVal.example_e2e_opt_and_lowering_verified
#print axioms BlazeSemantics.TransVal.example_e2e_raw_aarch64_words_verified
