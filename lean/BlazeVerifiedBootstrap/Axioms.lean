import BlazeVerifiedBootstrap.MiniBlaze
import BlazeVerifiedBootstrap.RefCompiler
import BlazeVerifiedBootstrap.ProofKernel

/-!
# BlazeVerifiedBootstrap.Axioms — Kernel Axiom Audit

Prints the exact Lean 4 kernel axioms depended on by every master theorem in
`BlazeVerifiedBootstrap.{MiniBlaze, RefCompiler, ProofKernel}`.

Every theorem below must depend ONLY on standard Lean 4 kernel axioms
(`propext`, `Classical.choice`, `Quot.sound`) — ZERO `sorryAx`, ZERO custom axioms,
and ZERO `Lean.ofReduceBool` / `Lean.trustCompiler` (`native_decide`).

Run directly with:
```sh
cd lean && lake env lean BlazeVerifiedBootstrap/Axioms.lean
```
-/

-- MiniBlaze operational semantics: determinism, monotonicity, and bounded-slice safety
#print axioms BlazeVerifiedBootstrap.MiniBlaze.evalExpr_deterministic
#print axioms BlazeVerifiedBootstrap.MiniBlaze.evalStmt_deterministic
#print axioms BlazeVerifiedBootstrap.MiniBlaze.evalProg_deterministic
#print axioms BlazeVerifiedBootstrap.MiniBlaze.evalStmt_mono
#print axioms BlazeVerifiedBootstrap.MiniBlaze.evalProg_mono
#print axioms BlazeVerifiedBootstrap.MiniBlaze.sliceAddr_in_bounds
#print axioms BlazeVerifiedBootstrap.MiniBlaze.execBackEdges_mono

-- Verified Reference Compiler (`MiniBlaze → AArch64` raw 32-bit machine words)
#print axioms BlazeVerifiedBootstrap.RefCompiler.compileExpr_straightLine
#print axioms BlazeVerifiedBootstrap.RefCompiler.stepSeq_emitConst64Insts
#print axioms BlazeVerifiedBootstrap.RefCompiler.compileExpr_correct
#print axioms BlazeVerifiedBootstrap.RefCompiler.compileStmt_correct
#print axioms BlazeVerifiedBootstrap.RefCompiler.compileToWords_preserves_semantics
#print axioms BlazeVerifiedBootstrap.RefCompiler.decode_eq_none_of_isSvcWord
#print axioms BlazeVerifiedBootstrap.RefCompiler.decode_eq_none_of_isMrsWord
#print axioms BlazeVerifiedBootstrap.RefCompiler.isSvcWord_encInst
#print axioms BlazeVerifiedBootstrap.RefCompiler.isMrsWord_encInst
#print axioms BlazeVerifiedBootstrap.RefCompiler.compileToWords_sfi_safe
#print axioms BlazeVerifiedBootstrap.RefCompiler.compileToWords_sfi_memory_bounds

-- Concrete end-to-end verified AArch64 programs (`sum_to_n`, `gcd`, `mem_checksum`)
#print axioms BlazeVerifiedBootstrap.RefCompiler.progSumToN_compiles
#print axioms BlazeVerifiedBootstrap.RefCompiler.progGcd_compiles
#print axioms BlazeVerifiedBootstrap.RefCompiler.progMemChecksum_compiles
#print axioms BlazeVerifiedBootstrap.RefCompiler.progSumToN_sfi_verified
#print axioms BlazeVerifiedBootstrap.RefCompiler.progGcd_sfi_verified
#print axioms BlazeVerifiedBootstrap.RefCompiler.progMemChecksum_sfi_verified
#print axioms BlazeVerifiedBootstrap.RefCompiler.progSumToN_aarch64_e2e_10
#print axioms BlazeVerifiedBootstrap.RefCompiler.progGcd_aarch64_e2e_48_18
#print axioms BlazeVerifiedBootstrap.RefCompiler.progMemChecksum_aarch64_e2e_4

-- Minimal ~250-line equational proof-certificate kernel (bottom anchor)
#print axioms BlazeVerifiedBootstrap.ProofKernel.termEq_sound
#print axioms BlazeVerifiedBootstrap.ProofKernel.eqGoalEq_sound
#print axioms BlazeVerifiedBootstrap.ProofKernel.evalTerm_applySubst
#print axioms BlazeVerifiedBootstrap.ProofKernel.checkCert_sound
#print axioms BlazeVerifiedBootstrap.ProofKernel.blaze_opt_rewrite_cert_valid
#print axioms BlazeVerifiedBootstrap.ProofKernel.blaze_opt_rewrite_bv64_sound
