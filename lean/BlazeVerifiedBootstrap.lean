import BlazeVerifiedBootstrap.MiniBlaze
import BlazeVerifiedBootstrap.RefCompiler
import BlazeVerifiedBootstrap.ProofKernel
import BlazeVerifiedBootstrap.QttErasure
import BlazeVerifiedBootstrap.MultiFunc
import BlazeVerifiedBootstrap.BinFormat

/-!
# BlazeVerifiedBootstrap — Pure-Math Verified Bootstrap Endgame Foundation

Umbrella module re-exporting Blaze's formally verified bootstrap foundation built directly
on top of `BlazeAarch64` and `BlazeSemantics` (zero duplicate ISA or memory models):

- `BlazeVerifiedBootstrap.MiniBlaze`: Executable Core-Blaze source language AST (`Expr`, `Stmt`,
  `Func`, `Program`), fuel-bounded deterministic operational semantics (`evalExpr`, `evalStmt`,
  `evalProg`), determinism & monotonicity theorems, and bounded-slice linear-memory safety.
- `BlazeVerifiedBootstrap.RefCompiler`: Formally verified reference compiler (`MiniBlaze → AArch64`
  raw 32-bit machine words) with machine-checked `compileExpr_correct`, `compileStmt_correct`,
  `compileToWords_preserves_semantics`, universal zero-TCB `compileToWords_sfi_safe`
  (`verifyAarch64Blob words .strict = true`), `compileToWords_sfi_memory_bounds`, and 3 concrete
  end-to-end verified AArch64 programs (`sum_to_n`, `gcd`, `mem_checksum`).
- `BlazeVerifiedBootstrap.ProofKernel`: Minimal self-contained ~250-line equational proof-certificate
  checker (`checkCert`) with proved soundness (`checkCert_sound`) and a `decide`-verified Blaze
  optimizer rewrite certificate instantiated on `BitVec 64`.
- `BlazeVerifiedBootstrap.QttErasure`: Formally verified `{0, 1, ω}` Quantitative Type Theory
  semiring (`Qty`), usage judgment (`HasQty`), ghost erasure (`eraseGhost_preserves_semantics`,
  `eraseGhost_zero_instructions`), and exact-once linear safety (`qtt_linear_exact_once`).
- `BlazeVerifiedBootstrap.MultiFunc`: Verified multi-function programs (`FuncTable`, recursion,
  AAPCS64 `STP`/`BL`/`LDP`/`RET` frames, tagged structs/enums `mkStruct`/`proj`/`switchTag`) with
  `compileMultiFunc_preserves_semantics` and concrete recursive `fact`, `fib`, and tagged-enum
  end-to-end witnesses.
- `BlazeVerifiedBootstrap.BinFormat`: Pure computable ELF64 (`emitElf64Aarch64`) and Mach-O
  (`emitMacho64Aarch64`) executable emitters with `emitElf64_header_valid`,
  `emitElf64_decodes_exact_code`, and full-chain `qtt_to_elf64_end_to_end` &
  `multiFunc_to_elf64_end_to_end` theorems.
- `BlazeVerifiedBootstrap.Axioms`: Kernel `#print axioms` audit over all master theorems
  verifying zero `sorry`, zero custom axioms, and zero `Lean.ofReduceBool`.
-/
