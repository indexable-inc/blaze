import BlazeAarch64.Armv8Isa
import BlazeAarch64.Encode
import BlazeAarch64.SotaRefinement
import BlazeAarch64.BareMetalSafety
import BlazeAarch64.BinaryVerifier
import BlazeAarch64.ExportConstants

/-!
# BlazeAarch64 — Bare-Metal AArch64 Backend & Zero-TCB Binary Verification

Umbrella module re-exporting all six bare-metal AArch64 verification modules:
- `BlazeAarch64.Armv8Isa`: Armv8-A 64-bit architectural state, `AddWithCarry`, 32-bit binary decoder, `stepArch`.
- `BlazeAarch64.Encode`: Bit-for-bit mirrors of `crates/blaze-emit/src/enc.rs`, round-trip `decode_encInst`, exact `NZCV` arithmetic theorems.
- `BlazeAarch64.SotaRefinement`: CompCert-style `LIR → BitVec 32` block simulation, 64-bit `MOVZ`/`MOVK` materialization, linear-scan register allocation (`mra.rs`), AAPCS64 callee-saved frame preservation.
- `BlazeAarch64.BareMetalSafety`: Bare-metal fuel termination, Spectre v1 SLH speculative slice isolation, power-of-two `TenantMemorySlice` bitmask containment, and concrete end-to-end witnesses.
- `BlazeAarch64.BinaryVerifier`: VeriWasm-style zero-TCB raw `BitVec 32` binary verifier (`verifyAarch64Blob`) + master soundness theorem (`verifyAarch64Blob_sound`) + planted-bug negative controls.
- `BlazeAarch64.ExportConstants`: Single-source Lean → Rust verified AArch64 constants exporter (`renderRustConstantsModule`) + universal mask consistency proof (`export_constants_match_verified_isa`).
-/
