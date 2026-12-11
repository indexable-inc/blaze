import BlazeVerifiedBootstrap.MiniBlaze
import BlazeVerifiedBootstrap.RefCompiler
import BlazeVerifiedBootstrap.ProofKernel
import BlazeVerifiedBootstrap.QttErasure
import BlazeVerifiedBootstrap.MultiFunc
import BlazeVerifiedBootstrap.BinFormat
import BlazeVerifiedBootstrap.ArenaSlices
import BlazeVerifiedBootstrap.SelfHostCore

/-!
# BlazeVerifiedBootstrap.Axioms — Kernel Axiom Audit

Prints the exact Lean 4 kernel axioms depended on by every master theorem in
`BlazeVerifiedBootstrap.{MiniBlaze, RefCompiler, ProofKernel, QttErasure, MultiFunc, BinFormat, ArenaSlices, SelfHostCore}`.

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

-- Quantitative Type Theory (`{0, 1, ω}`) ghost erasure & exact-once linear safety
#print axioms BlazeVerifiedBootstrap.QttErasure.Qty.left_distrib
#print axioms BlazeVerifiedBootstrap.QttErasure.Qty.fromNat_add
#print axioms BlazeVerifiedBootstrap.QttErasure.Qty.fromNat_mul
#print axioms BlazeVerifiedBootstrap.QttErasure.eraseGhost_stmt_preserves_semantics
#print axioms BlazeVerifiedBootstrap.QttErasure.eraseGhost_preserves_semantics
#print axioms BlazeVerifiedBootstrap.QttErasure.eraseGhost_zero_instructions
#print axioms BlazeVerifiedBootstrap.QttErasure.eraseGhost_compileToWords_preserves_semantics
#print axioms BlazeVerifiedBootstrap.QttErasure.qtt_linear_exact_once
#print axioms BlazeVerifiedBootstrap.QttErasure.qtt_linear_func_exact_once
#print axioms BlazeVerifiedBootstrap.QttErasure.qtt_ghost_zero_runtime_uses
#print axioms BlazeVerifiedBootstrap.QttErasure.qttLinearWithProofProg_wellTyped
#print axioms BlazeVerifiedBootstrap.QttErasure.qttLinearWithProofProg_sfi_verified
#print axioms BlazeVerifiedBootstrap.QttErasure.qttLinearWithProofProg_aarch64_e2e_then

-- Multi-function AAPCS64 calls, recursion & tagged algebraic structs/enums
#print axioms BlazeVerifiedBootstrap.MultiFunc.evalMStmt_deterministic
#print axioms BlazeVerifiedBootstrap.MultiFunc.evalMProg_deterministic
#print axioms BlazeVerifiedBootstrap.MultiFunc.compileMExpr_straightLine
#print axioms BlazeVerifiedBootstrap.MultiFunc.compileMExpr_correct
#print axioms BlazeVerifiedBootstrap.MultiFunc.compileMultiFunc_preserves_semantics
#print axioms BlazeVerifiedBootstrap.MultiFunc.progRecFact_compiles
#print axioms BlazeVerifiedBootstrap.MultiFunc.progRecFib_compiles
#print axioms BlazeVerifiedBootstrap.MultiFunc.progTaggedEnum_compiles
#print axioms BlazeVerifiedBootstrap.MultiFunc.progRecFact_aarch64_e2e_5
#print axioms BlazeVerifiedBootstrap.MultiFunc.progRecFib_aarch64_e2e_7
#print axioms BlazeVerifiedBootstrap.MultiFunc.progTaggedEnum_aarch64_e2e_6_7

-- Verified ELF64 / Mach-O AArch64 executable binary framing & full-chain composition
#print axioms BlazeVerifiedBootstrap.BinFormat.decodeWord32LE_encodeWord32LE
#print axioms BlazeVerifiedBootstrap.BinFormat.decodeWordsLE_encodeWordsLE
#print axioms BlazeVerifiedBootstrap.BinFormat.emitElf64_header_valid
#print axioms BlazeVerifiedBootstrap.BinFormat.emitElf64_decodes_exact_code
#print axioms BlazeVerifiedBootstrap.BinFormat.emitMacho64_header_valid
#print axioms BlazeVerifiedBootstrap.BinFormat.emitMacho64_decodes_exact_code
#print axioms BlazeVerifiedBootstrap.BinFormat.qtt_to_elf64_end_to_end
#print axioms BlazeVerifiedBootstrap.BinFormat.multiFunc_to_elf64_end_to_end
#print axioms BlazeVerifiedBootstrap.BinFormat.recFactElf64_decodes
#print axioms BlazeVerifiedBootstrap.BinFormat.recFibElf64_decodes
#print axioms BlazeVerifiedBootstrap.BinFormat.qttLinearElf64_decodes
#print axioms BlazeVerifiedBootstrap.BinFormat.recFactMacho64_decodes

-- Verified Bump-Arena (`using alloc`), Bounds-Checked Slices & `Qty.zero`-erased BCE
#print axioms BlazeVerifiedBootstrap.ArenaSlices.bump_alloc_preserves_wf
#print axioms BlazeVerifiedBootstrap.ArenaSlices.bump_alloc_within_bounds
#print axioms BlazeVerifiedBootstrap.ArenaSlices.bump_alloc_disjoint
#print axioms BlazeVerifiedBootstrap.ArenaSlices.bump_alloc_chain_disjoint
#print axioms BlazeVerifiedBootstrap.ArenaSlices.bump_alloc_aligned_within_bounds
#print axioms BlazeVerifiedBootstrap.ArenaSlices.bump_alloc_aligned_disjoint
#print axioms BlazeVerifiedBootstrap.ArenaSlices.bump_alloc_in_sfi_slice
#print axioms BlazeVerifiedBootstrap.ArenaSlices.slice_bounds_safe
#print axioms BlazeVerifiedBootstrap.ArenaSlices.slice_word64_bounds_safe
#print axioms BlazeVerifiedBootstrap.ArenaSlices.qtt_bce_preserves_semantics
#print axioms BlazeVerifiedBootstrap.ArenaSlices.qtt_bce_proof_zero_instructions
#print axioms BlazeVerifiedBootstrap.ArenaSlices.qttBceSliceProg_sfi_verified
#print axioms BlazeVerifiedBootstrap.ArenaSlices.progBumpAlloc_compiles
#print axioms BlazeVerifiedBootstrap.ArenaSlices.fnBumpAlloc_witness_ok
#print axioms BlazeVerifiedBootstrap.ArenaSlices.fnBumpAlloc_refines_alloc_bump
#print axioms BlazeVerifiedBootstrap.ArenaSlices.fnBumpAlloc_oom_preserves_mem

-- Verified Self-Hosting Byte-Tokenizer / Expression-Compiler Core (MiniBlaze → AArch64 + ELF64/Mach-O)
#print axioms BlazeVerifiedBootstrap.SelfHostCore.verifyMultiFuncSfiBlob_sound
#print axioms BlazeVerifiedBootstrap.SelfHostCore.arm_opwords_match_encoder
#print axioms BlazeVerifiedBootstrap.SelfHostCore.selfHostCore_compiles
#print axioms BlazeVerifiedBootstrap.SelfHostCore.selfHostCore_sfi_verified
#print axioms BlazeVerifiedBootstrap.SelfHostCore.selfHostCore_elf64_valid
#print axioms BlazeVerifiedBootstrap.SelfHostCore.selfHostCore_elf64_decodes
#print axioms BlazeVerifiedBootstrap.SelfHostCore.selfHostCore_macho64_decodes
#print axioms BlazeVerifiedBootstrap.SelfHostCore.selfHostCore_emitted_aarch64_decodes
#print axioms BlazeVerifiedBootstrap.SelfHostCore.sampleInitMem_valid
#print axioms BlazeVerifiedBootstrap.SelfHostCore.selfHostCore_source_witness
#print axioms BlazeVerifiedBootstrap.SelfHostCore.selfHostCore_end_to_end_verified
#print axioms BlazeVerifiedBootstrap.SelfHostCore.selfHostStrict_compiles
#print axioms BlazeVerifiedBootstrap.SelfHostCore.selfHostStrict_sfi_verified
#print axioms BlazeVerifiedBootstrap.SelfHostCore.selfHostStrict_source_witness
#print axioms BlazeVerifiedBootstrap.SelfHostCore.selfHostStrict_end_to_end_verified
