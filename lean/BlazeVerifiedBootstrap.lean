import BlazeVerifiedBootstrap.MiniBlaze
import BlazeVerifiedBootstrap.RefCompiler
import BlazeVerifiedBootstrap.ProofKernel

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
- `BlazeVerifiedBootstrap.Axioms`: Kernel `#print axioms` audit over all 33 master theorems
  verifying zero `sorry`, zero custom axioms, and zero `Lean.ofReduceBool`.
-/
