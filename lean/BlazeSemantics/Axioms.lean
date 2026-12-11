import BlazeSemantics.AArch64
import BlazeSemantics.Air
import BlazeSemantics.RewriteVerify
import BlazeSemantics.TransVal
import BlazeSemantics.X86_64
import BlazeSemantics.X86TransVal
import BlazeSemantics.WasmGpu
import BlazeSemantics.NllSoundness

/-!
# BlazeSemantics.Axioms — Kernel Axiom Audit

Prints the exact Lean 4 kernel axioms depended on by every master theorem in
`BlazeSemantics.{AArch64, Air, RewriteVerify, TransVal, X86_64, X86TransVal, WasmGpu, NllSoundness}`.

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

-- x86-64 operational semantics, machine-byte encoder/decoder & RFLAGS bridge
#print axioms BlazeSemantics.X86_64.Reg.ofParts_hi_lo
#print axioms BlazeSemantics.X86_64.Cond.ofBits_toBits
#print axioms BlazeSemantics.X86_64.x86_cmp_cond_matches_intCond
#print axioms BlazeSemantics.X86_64.ofLe32_le32
#print axioms BlazeSemantics.X86_64.ofLe64_le64
#print axioms BlazeSemantics.X86_64.encodeX86_length
#print axioms BlazeSemantics.X86_64.instByteLen_pos
#print axioms BlazeSemantics.X86_64.instByteLen_le_15
#print axioms BlazeSemantics.X86_64.decodeX86_encodeX86
#print axioms BlazeSemantics.X86_64.decodeX86_encodeX86_exact
#print axioms BlazeSemantics.X86_64.decodeX86Seq_encodeX86Seq
#print axioms BlazeSemantics.X86_64.step_deterministic
#print axioms BlazeSemantics.X86_64.stepArch_deterministic
#print axioms BlazeSemantics.X86_64.stepsArch_deterministic
#print axioms BlazeSemantics.X86_64.stepSeq_append
#print axioms BlazeSemantics.X86_64.step_call_ret_roundtrip
#print axioms BlazeSemantics.X86_64.stepSeq_matches_stepsArch
#print axioms BlazeSemantics.X86_64.stepSeq_mov_cmp_cmov

-- Certified AIR → x86-64 translation validator & Linux SysV / Windows x64 end-to-end proofs
#print axioms BlazeSemantics.X86TransVal.validateX86Lowering_sound
#print axioms BlazeSemantics.X86TransVal.validatePassAndX86Lowering_sound
#print axioms BlazeSemantics.X86TransVal.validatePassChainAndX86Lowering_sound
#print axioms BlazeSemantics.X86TransVal.validateX86Lowering_raw_bytes_sound
#print axioms BlazeSemantics.X86TransVal.exampleSysVAsm_byte_len
#print axioms BlazeSemantics.X86TransVal.example_x86_sysv_e2e_verified
#print axioms BlazeSemantics.X86TransVal.example_x86_sysv_raw_bytes_verified
#print axioms BlazeSemantics.X86TransVal.exampleWin64Asm_byte_len
#print axioms BlazeSemantics.X86TransVal.example_x86_win64_raw_bytes_verified
#print axioms BlazeSemantics.X86TransVal.verifiedX86IselRules_count
#print axioms BlazeSemantics.X86TransVal.verifiedX86IselRules_names_unique

-- WebAssembly (Wasm32/Wasm64) operational semantics, LEB128 codec & AIR → WASM validator
#print axioms BlazeSemantics.WasmGpu.store64_byte_outside
#print axioms BlazeSemantics.WasmGpu.store64_load64_disjoint
#print axioms BlazeSemantics.WasmGpu.store64_comm_disjoint
#print axioms BlazeSemantics.WasmGpu.applyWrites_load64_disjoint
#print axioms BlazeSemantics.WasmGpu.applyWrites_comm_disjoint
#print axioms BlazeSemantics.WasmGpu.wasmLoad64_wasmStore64_same
#print axioms BlazeSemantics.WasmGpu.wasmLoad64_oob_none
#print axioms BlazeSemantics.WasmGpu.wasmStore64_oob_none
#print axioms BlazeSemantics.WasmGpu.decodeUleb128_encodeUleb128
#print axioms BlazeSemantics.WasmGpu.decodeSleb64_encodeSleb64
#print axioms BlazeSemantics.WasmGpu.decodeWasm_encodeWasm
#print axioms BlazeSemantics.WasmGpu.decodeWasmSeq_encodeWasmSeq
#print axioms BlazeSemantics.WasmGpu.stepWasm_deterministic
#print axioms BlazeSemantics.WasmGpu.stepWasmSeq_deterministic
#print axioms BlazeSemantics.WasmGpu.stepWasmSeq_append
#print axioms BlazeSemantics.WasmGpu.wasm_block_br_zero
#print axioms BlazeSemantics.WasmGpu.wasm_block_brIf_sound
#print axioms BlazeSemantics.WasmGpu.wasm_cmp_matches_intCond
#print axioms BlazeSemantics.WasmGpu.validateWasmLowering_sound
#print axioms BlazeSemantics.WasmGpu.validatePassChainAndWasmLowering_sound
#print axioms BlazeSemantics.WasmGpu.validateWasmLowering_raw_bytes_sound

-- GPU data-parallel thread-group semantics, Separation-Logic ownership & race-free AIR → GPU validator
#print axioms BlazeSemantics.WasmGpu.laneWriteRange_disjoint
#print axioms BlazeSemantics.WasmGpu.execGpuInsts_log_faithful
#print axioms BlazeSemantics.WasmGpu.execGpuInsts_globalMem_eq_applyWrites
#print axioms BlazeSemantics.WasmGpu.execGpuGridSchedule_perm
#print axioms BlazeSemantics.WasmGpu.validateGpuLowering_sound
#print axioms BlazeSemantics.WasmGpu.validateGpuLowering_disjoint_writes
#print axioms BlazeSemantics.WasmGpu.validateGpuLowering_race_free
#print axioms BlazeSemantics.WasmGpu.execGpuMultiPhase_race_free

-- Concrete decide-verified end-to-end AIR → WASM bytecode & 4-lane AIR → GPU kernel proofs
#print axioms BlazeSemantics.WasmGpu.exampleWasmOptCode_byte_len
#print axioms BlazeSemantics.WasmGpu.exampleWasmOptCode_roundtrip
#print axioms BlazeSemantics.WasmGpu.example_wasm_e2e_opt_raw_bytes_verified
#print axioms BlazeSemantics.WasmGpu.exampleWasmMemCode_byte_len
#print axioms BlazeSemantics.WasmGpu.example_wasm_mem_raw_bytes_verified
#print axioms BlazeSemantics.WasmGpu.example_wasm_block_raw_bytes_roundtrip
#print axioms BlazeSemantics.WasmGpu.example_wasm_block_concrete_exec
#print axioms BlazeSemantics.WasmGpu.example_gpu_4lane_validated
#print axioms BlazeSemantics.WasmGpu.example_gpu_4lane_e2e_verified
#print axioms BlazeSemantics.WasmGpu.example_gpu_4lane_disjoint_writes
#print axioms BlazeSemantics.WasmGpu.example_gpu_4lane_race_free
#print axioms BlazeSemantics.WasmGpu.example_gpu_4lane_concrete_output

-- Rust NLL / Polonius CFG borrow checking soundness & hierarchical place-path disjointness
#print axioms BlazeSemantics.NllSoundness.placesDisjoint_sound
#print axioms BlazeSemantics.NllSoundness.struct_fields_disjoint
#print axioms BlazeSemantics.NllSoundness.struct_fields_0_1_disjoint
#print axioms BlazeSemantics.NllSoundness.canonicalLayout_exists
#print axioms BlazeSemantics.NllSoundness.isAncestorBool_sound
#print axioms BlazeSemantics.NllSoundness.IsAncestor.filter_preserved
#print axioms BlazeSemantics.NllSoundness.stmtSafe_preserves_consistent
#print axioms BlazeSemantics.NllSoundness.checkStmtAbs_sound
#print axioms BlazeSemantics.NllSoundness.checkAndStepBlock_sound
#print axioms BlazeSemantics.NllSoundness.checkTerminator_sound
#print axioms BlazeSemantics.NllSoundness.checkNll_sound
#print axioms BlazeSemantics.NllSoundness.checkNll_no_mut_aliasing
#print axioms BlazeSemantics.NllSoundness.checkNll_no_dangling_return
#print axioms BlazeSemantics.NllSoundness.checkNll_no_drop_while_borrowed
#print axioms BlazeSemantics.NllSoundness.disjoint_field_borrows_safe
#print axioms BlazeSemantics.NllSoundness.two_phase_borrow_sound
#print axioms BlazeSemantics.NllSoundness.polonius_conditional_return_safe
#print axioms BlazeSemantics.NllSoundness.valid_loop_safe
#print axioms BlazeSemantics.NllSoundness.disjoint_reborrow_stack_safe
#print axioms BlazeSemantics.NllSoundness.use_after_move_rejected
#print axioms BlazeSemantics.NllSoundness.write_while_shared_borrowed_rejected
#print axioms BlazeSemantics.NllSoundness.dangling_return_rejected
#print axioms BlazeSemantics.NllSoundness.drop_while_borrowed_rejected
#print axioms BlazeSemantics.NllSoundness.reborrow_parent_ended_early_rejected
#print axioms BlazeSemantics.NllSoundness.two_phase_write_while_reserved_rejected
#print axioms BlazeSemantics.NllSoundness.overlapping_sibling_reborrow_rejected
#print axioms BlazeSemantics.NllSoundness.use_after_drop_rejected
