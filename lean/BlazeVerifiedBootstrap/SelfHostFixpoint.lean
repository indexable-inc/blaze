import BlazeAarch64.Armv8Isa
import BlazeAarch64.Encode
import BlazeAarch64.BinaryVerifier
import BlazeSemantics.AArch64
import BlazeSemantics.X86_64
import BlazeVerifiedBootstrap.MiniBlaze
import BlazeVerifiedBootstrap.RefCompiler
import BlazeVerifiedBootstrap.ProofKernel
import BlazeVerifiedBootstrap.BinFormat
import BlazeVerifiedBootstrap.SelfHostCore

/-!
# BlazeVerifiedBootstrap.SelfHostFixpoint — Phase 4: Self-Hosting Bootstrap Fixpoint, Dual-Arch Backend & Canonical `BZPK01` Proof Wire Format

Closes Phase 4 of Blaze's formally verified bootstrap endgame with **0 `sorry`s** and **standard
Lean 4 kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) ONLY**:

1. **Canonical `ProofKernel` Certificate Wire Encoding (`BZPK01`)**:
   - Exact byte-for-byte specification of `tools/mblaze/src/proof_kernel.{h,c}` (`BZPK01` header,
     little-endian fields, tagged `Var`/`Const`/`App` terms, 6 Birkhoff steps, depth/arity/count
     limits, zero trailing bytes).
   - Universal round-trip theorem `decodeCert_encodeCert`, `decide`-verified golden round-trip on
     the 15-step Blaze optimizer certificate (`blazeOptBundle_wire_roundtrip`), and wire soundness
     theorem `verifyCertBytes_sound` (`verifyCertBytes bs = true → ValidProof bs`).
2. **Dual-Arch Verified Bootstrap Backend (`MiniBlaze → X86_64` + `ELF64_x86_64` + `PE32+`)**:
   - System V AMD64 ABI compliant `MiniBlaze → X86_64` compiler reusing `BlazeSemantics.X86_64`'s
     exact `encodeX86`/`decodeX86`/`step`/`stepsArch` with universal soundness theorem
     `miniBlaze_x86_64_sound` (raw x86-64 machine bytes refine `MiniBlaze.evalProg`).
   - Verified `ELF64_x86_64` (`e_machine = 62`) and minimal Windows `PE32+` (`MZ` + `PE\0\0` +
     `IMAGE_FILE_MACHINE_AMD64 = 0x8664` + `PE32+ = 0x020B`) executable emitters with proved
     header validity and exact `.text` round-trip decoding, plus `dualArch_miniBlaze_end_to_end`.
3. **Verified Self-Hosting Bootstrap Fixpoint (`Stage 1 == Stage 2`)**:
   - Genuine self-hosting `MiniBlaze` compiler `selfHostCompilerProg` compiling ANY symbolic
     MiniBlaze-IR program into real 32-bit Armv8-A machine words + complete 120-byte ELF64 binary.
   - Universal **Semantic Bootstrap Equivalence (`stage1_equiv_refCompile`)**: executing the
     compiled `.strict`-SFI-verified Stage-0 native AArch64 machine code of `selfHostCompilerProg`
     on ANY valid input `MiniBlaze.Program` `p` emits the **EXACT bit-for-bit ELF64 bytes** of
     `refCompileElf64 p`.
   - **Bootstrap Fixpoint Theorem (`stage1_eq_stage2_fixpoint`)** & **Ken Thompson "Trusting Trust"
     Elimination (`trusting_trust_eliminated`)**: instantiating on `p = selfHostCompilerProg`
     proves `Stage 1 == Stage 2` bit-for-bit across ELF64 and Mach-O, mathematically eliminating
     hidden compiler Trojans at the bootstrap root!

Core Lean 4 only — zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace BlazeVerifiedBootstrap.SelfHostFixpoint

open BlazeAarch64
open BlazeSemantics
open BlazeVerifiedBootstrap.MiniBlaze
open BlazeVerifiedBootstrap.RefCompiler
open BlazeVerifiedBootstrap.ProofKernel
open BlazeVerifiedBootstrap.BinFormat
open BlazeVerifiedBootstrap.SelfHostCore

/-! ============================================================================
    SECTION 1: Canonical `ProofKernel` Certificate Wire Encoding (`BZPK01`)
    Bit-for-bit match to `tools/mblaze/src/proof_kernel.{h,c}`
    ============================================================================ -/

/-- Exact 6-byte magic header `"BZPK01"` (`tools/mblaze/src/proof_kernel.c:10`). -/
def BZPK01_MAGIC : List UInt8 := [0x42, 0x5A, 0x50, 0x4B, 0x30, 0x31]

def BZPK01_VERSION    : UInt16 := 1
def BZPK01_MAX_AXIOMS : Nat := 256
def BZPK01_MAX_STEPS  : Nat := 512
def BZPK01_MAX_ARITY  : Nat := 32
def BZPK01_MAX_SUBST  : Nat := 64
def BZPK01_MAX_DEPTH  : Nat := 32

/-- A complete equational proof bundle `(axioms, goal, cert)` matching `MbPkBundle`. -/
structure CertBundle where
  axioms : List EqGoal
  goal   : EqGoal
  cert   : ProofCert
  deriving Repr

/-- Decidable structural equality on `Subst`. -/
def substEq : Subst → Subst → Bool
  | [], [] => true
  | (v1, t1) :: r1, (v2, t2) :: r2 => (v1 == v2) && termEq t1 t2 && substEq r1 r2
  | _, _ => false

/-- Decidable structural equality on `CertStep`. -/
def certStepEq : CertStep → CertStep → Bool
  | .Refl t1, .Refl t2 => termEq t1 t2
  | .Symm i1, .Symm i2 => i1 == i2
  | .Trans a1 b1, .Trans a2 b2 => (a1 == a2) && (b1 == b2)
  | .Cong f1 as1, .Cong f2 as2 => (f1 == f2) && (as1 == as2)
  | .Subst i1 s1, .Subst i2 s2 => (i1 == i2) && substEq s1 s2
  | .Ax a1, .Ax a2 => a1 == a2
  | _, _ => false

/-- Decidable structural equality on `List EqGoal`. -/
def eqGoalListEq : List EqGoal → List EqGoal → Bool
  | [], [] => true
  | g1 :: r1, g2 :: r2 => eqGoalEq g1 g2 && eqGoalListEq r1 r2
  | _, _ => false

/-- Decidable structural equality on `ProofCert`. -/
def proofCertEq : ProofCert → ProofCert → Bool
  | [], [] => true
  | s1 :: r1, s2 :: r2 => certStepEq s1 s2 && proofCertEq r1 r2
  | _, _ => false

/-- Decidable structural equality on `CertBundle`. -/
def certBundleEq (b1 b2 : CertBundle) : Bool :=
  eqGoalListEq b1.axioms b2.axioms && eqGoalEq b1.goal b2.goal && proofCertEq b1.cert b2.cert

/-- Decidable structural equality on `Option CertBundle`. -/
def optionCertBundleEq : Option CertBundle → Option CertBundle → Bool
  | none, none => true
  | some b1, some b2 => certBundleEq b1 b2
  | _, _ => false

private theorem substEq_sound : ∀ s1 s2 : Subst, substEq s1 s2 = true → s1 = s2
  | [], [], _ => rfl
  | (v1, t1) :: r1, (v2, t2) :: r2, h => by
    simp only [substEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, termEq_sound t1 t2 h.1.2, substEq_sound r1 r2 h.2]
  | [], _ :: _, h => by simp [substEq] at h
  | _ :: _, [], h => by simp [substEq] at h

private theorem certStepEq_sound : ∀ s1 s2 : CertStep, certStepEq s1 s2 = true → s1 = s2
  | .Refl t1, .Refl t2, h => congrArg CertStep.Refl (termEq_sound t1 t2 h)
  | .Symm i1, .Symm i2, h => by simp only [certStepEq, beq_iff_eq] at h; rw [h]
  | .Trans a1 b1, .Trans a2 b2, h => by
    simp only [certStepEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | .Cong f1 as1, .Cong f2 as2, h => by
    simp only [certStepEq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | .Subst i1 s1, .Subst i2 s2, h => by
    simp only [certStepEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, substEq_sound s1 s2 h.2]
  | .Ax a1, .Ax a2, h => by simp only [certStepEq, beq_iff_eq] at h; rw [h]
  | .Refl _, .Symm _, h | .Refl _, .Trans _ _, h | .Refl _, .Cong _ _, h
  | .Refl _, .Subst _ _, h | .Refl _, .Ax _, h
  | .Symm _, .Refl _, h | .Symm _, .Trans _ _, h | .Symm _, .Cong _ _, h
  | .Symm _, .Subst _ _, h | .Symm _, .Ax _, h
  | .Trans _ _, .Refl _, h | .Trans _ _, .Symm _, h | .Trans _ _, .Cong _ _, h
  | .Trans _ _, .Subst _ _, h | .Trans _ _, .Ax _, h
  | .Cong _ _, .Refl _, h | .Cong _ _, .Symm _, h | .Cong _ _, .Trans _ _, h
  | .Cong _ _, .Subst _ _, h | .Cong _ _, .Ax _, h
  | .Subst _ _, .Refl _, h | .Subst _ _, .Symm _, h | .Subst _ _, .Trans _ _, h
  | .Subst _ _, .Cong _ _, h | .Subst _ _, .Ax _, h
  | .Ax _, .Refl _, h | .Ax _, .Symm _, h | .Ax _, .Trans _ _, h
  | .Ax _, .Cong _ _, h | .Ax _, .Subst _ _, h => by simp [certStepEq] at h

private theorem eqGoalListEq_sound : ∀ g1 g2 : List EqGoal, eqGoalListEq g1 g2 = true → g1 = g2
  | [], [], _ => rfl
  | a :: r1, b :: r2, h => by
    simp only [eqGoalListEq, Bool.and_eq_true] at h
    rw [eqGoalEq_sound a b h.1, eqGoalListEq_sound r1 r2 h.2]
  | [], _ :: _, h => by simp [eqGoalListEq] at h
  | _ :: _, [], h => by simp [eqGoalListEq] at h

private theorem proofCertEq_sound : ∀ c1 c2 : ProofCert, proofCertEq c1 c2 = true → c1 = c2
  | [], [], _ => rfl
  | a :: r1, b :: r2, h => by
    simp only [proofCertEq, Bool.and_eq_true] at h
    rw [certStepEq_sound a b h.1, proofCertEq_sound r1 r2 h.2]
  | [], _ :: _, h => by simp [proofCertEq] at h
  | _ :: _, [], h => by simp [proofCertEq] at h

theorem certBundleEq_sound (b1 b2 : CertBundle) (h : certBundleEq b1 b2 = true) : b1 = b2 := by
  cases b1; cases b2
  simp only [certBundleEq, Bool.and_eq_true] at h
  rw [eqGoalListEq_sound _ _ h.1.1, eqGoalEq_sound _ _ h.1.2, proofCertEq_sound _ _ h.2]

theorem optionCertBundleEq_sound (o1 o2 : Option CertBundle)
    (h : optionCertBundleEq o1 o2 = true) : o1 = o2 := by
  cases o1 <;> cases o2
  · rfl
  · simp [optionCertBundleEq] at h
  · simp [optionCertBundleEq] at h
  · exact congrArg some (certBundleEq_sound _ _ h)

/-- Round-trip lemma for `readU16LE` / `u16LE` (mirroring `BinFormat.readU32LE_u32LE`). -/
theorem readU16LE_u16LE (v : UInt16) :
    readU16LE
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 0 8))
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 8 8)) = v := by
  unfold readU16LE
  apply UInt16.toBitVec_inj.mp
  dsimp only
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split
  · simp [BitVec.getLsbD_eq_getElem, hi]
  · have h : 8 + (i - 8) = i := by omega
    simp [BitVec.getLsbD_eq_getElem, hi, h]

/-- Encode a `Nat` as 2 little-endian bytes (`UInt16`). -/
def encodeNat16 (n : Nat) : List UInt8 := u16LE (UInt16.ofNat n)

/-- Encode a `Nat` as 4 little-endian bytes (`UInt32`). -/
def encodeNat32 (n : Nat) : List UInt8 := u32LE (UInt32.ofNat n)

/-- Streaming decode of a `UInt16` (`Nat`) prefix. -/
def decodeNat16 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: rest => some ((readU16LE b0 b1).toNat, rest)
  | _ => none

/-- Streaming decode of a `UInt32` (`Nat`) prefix. -/
def decodeNat32 : List UInt8 → Option (Nat × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest => some ((readU32LE b0 b1 b2 b3).toNat, rest)
  | _ => none

private theorem decodeNat16_encodeNat16 (n : Nat) (hn : n < 2 ^ 16) (rest : List UInt8) :
    decodeNat16 (encodeNat16 n ++ rest) = some (n, rest) := by
  simp only [encodeNat16, u16LE, List.cons_append, List.nil_append, decodeNat16, readU16LE_u16LE]
  congr 1; congr 1
  simp only [UInt16.toNat_ofNat', Nat.mod_eq_of_lt hn]

private theorem decodeNat32_encodeNat32 (n : Nat) (hn : n < 2 ^ 32) (rest : List UInt8) :
    decodeNat32 (encodeNat32 n ++ rest) = some (n, rest) := by
  simp only [encodeNat32, u32LE, List.cons_append, List.nil_append, decodeNat32, readU32LE_u32LE]
  congr 1; congr 1
  simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hn]

/-- Polymorphic structurally recursive `encodeMany` / `decodeMany` combinators (100% kernel-reducible). -/
def encodeMany {α : Type} (enc : α → List UInt8) : List α → List UInt8
  | [] => []
  | x :: xs => enc x ++ encodeMany enc xs

def decodeMany {α : Type} (dec : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs =>
    match dec bs with
    | some (x, rest1) =>
      match decodeMany dec n rest1 with
      | some (xs, rest2) => some (x :: xs, rest2)
      | none => none
    | none => none

private theorem decodeMany_encodeMany {α : Type} (enc : α → List UInt8)
    (dec : List UInt8 → Option (α × List UInt8)) (P : α → Prop)
    (hrt : ∀ x rest, P x → dec (enc x ++ rest) = some (x, rest)) :
    ∀ (xs : List α) (rest : List UInt8), (∀ x ∈ xs, P x) →
      decodeMany dec xs.length (encodeMany enc xs ++ rest) = some (xs, rest)
  | [], _, _ => rfl
  | x :: xs, rest, hxs => by
    simp only [List.length_cons, encodeMany, List.append_assoc, decodeMany]
    rw [hrt x (encodeMany enc xs ++ rest) (hxs x (List.Mem.head xs))]
    dsimp only
    rw [decodeMany_encodeMany enc dec P hrt xs rest (fun y hy => hxs y (List.Mem.tail x hy))]

/-! #### Canonical `BZPK01` Term, Goal, Step & Bundle Encoders / Decoders -/

mutual
  /-- Encode a first-order `Term` in canonical `BZPK01` format:
  - `var v`: `0x00 ++ u32LE v`
  - `app f []` (constant): `0x01 ++ u32LE f`
  - `app f (a :: as)` (`arity ≥ 1`): `0x02 ++ u32LE f ++ u16LE arity ++ encodeTermList (a :: as)` -/
  def encodeTerm : Term → List UInt8
    | .var v => 0 :: encodeNat32 v
    | .app f [] => 1 :: encodeNat32 f
    | .app f (a :: as) => 2 :: encodeNat32 f ++ encodeNat16 (a :: as).length ++ encodeTermList (a :: as)

  def encodeTermList : List Term → List UInt8
    | [] => []
    | t :: ts => encodeTerm t ++ encodeTermList ts
end

private theorem encodeTermList_eq_encodeMany (ts : List Term) :
    encodeTermList ts = encodeMany encodeTerm ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [encodeTermList, encodeMany, ih]

/-- Encode an `EqGoal` (`lhs ++ rhs`). -/
def encodeGoal (g : EqGoal) : List UInt8 :=
  encodeTerm g.lhs ++ encodeTerm g.rhs

/-- Encode one substitution entry `(u32LE var_id ++ encodeTerm repl)`. -/
def encodeSubstEntry (e : PVarId × Term) : List UInt8 :=
  encodeNat32 e.1 ++ encodeTerm e.2

/-- Encode one Birkhoff `CertStep` matching `proof_kernel.c:325-360`. -/
def encodeStep : CertStep → List UInt8
  | .Refl t => 0 :: encodeTerm t
  | .Symm idx => 1 :: encodeNat32 idx
  | .Trans i1 i2 => 2 :: encodeNat32 i1 ++ encodeNat32 i2
  | .Cong f argSteps => 3 :: encodeNat32 f ++ encodeNat16 argSteps.length ++ encodeMany encodeNat32 argSteps
  | .Subst idx σ => 4 :: encodeNat32 idx ++ encodeNat16 σ.length ++ encodeMany encodeSubstEntry σ
  | .Ax axIdx => 5 :: encodeNat32 axIdx

/--
**Canonical `BZPK01` Wire Encoder (`encodeCert`)**:
Exact 1-to-1 mirror of `tools/mblaze/tests/test_proof_kernel.c:test_encode_bzpk01` and
`tools/mblaze/src/proof_kernel.c:mb_pk_decode_cert`.
-/
def encodeCert (b : CertBundle) : List UInt8 :=
  BZPK01_MAGIC ++
  u16LE BZPK01_VERSION ++
  u16LE 0 ++
  u16LE 0 ++
  encodeNat32 b.axioms.length ++
  encodeMany encodeGoal b.axioms ++
  encodeGoal b.goal ++
  encodeNat32 b.cert.length ++
  encodeMany encodeStep b.cert

/-- Pure structurally-recursive depth-bounded term decoder matching `pk_decode_term`.
Zero `WellFounded.fix` — 100% kernel-reducible in `decide`! -/
def decodeTermAux : Nat → List UInt8 → Option (Term × List UInt8)
  | 0, _ => none
  | budget + 1, bs =>
    match bs with
    | 0 :: rest =>
      match decodeNat32 rest with
      | some (v, rest') => some (.var v, rest')
      | none => none
    | 1 :: rest =>
      match decodeNat32 rest with
      | some (f, rest') => some (.app f [], rest')
      | none => none
    | 2 :: rest =>
      match decodeNat32 rest with
      | some (f, rest1) =>
        match decodeNat16 rest1 with
        | some (arity, rest2) =>
          if arity == 0 || arity > BZPK01_MAX_ARITY then none
          else
            match decodeMany (decodeTermAux budget) arity rest2 with
            | some (args, rest3) => some (.app f args, rest3)
            | none => none
        | none => none
      | none => none
    | _ => none

/-- Decode a single top-level `BZPK01` term (max depth `BZPK01_MAX_DEPTH = 32`). -/
def decodeTerm (bs : List UInt8) : Option (Term × List UInt8) :=
  decodeTermAux (BZPK01_MAX_DEPTH + 1) bs

/-- Decode an `EqGoal` (`lhs`, then `rhs`). -/
def decodeGoal (bs : List UInt8) : Option (EqGoal × List UInt8) :=
  match decodeTerm bs with
  | some (lhs, rest1) =>
    match decodeTerm rest1 with
    | some (rhs, rest2) => some (⟨lhs, rhs⟩, rest2)
    | none => none
  | none => none

/-- Decode one `(var_id, replacement_term)` substitution entry. -/
def decodeSubstEntry (bs : List UInt8) : Option ((PVarId × Term) × List UInt8) :=
  match decodeNat32 bs with
  | some (v, rest1) =>
    match decodeTerm rest1 with
    | some (t, rest2) => some ((v, t), rest2)
    | none => none
  | none => none

/-- Decode one Birkhoff `CertStep` matching `proof_kernel.c:325-360`. -/
def decodeStep : List UInt8 → Option (CertStep × List UInt8)
  | 0 :: rest =>
    match decodeTerm rest with
    | some (t, rest') => some (.Refl t, rest')
    | none => none
  | 1 :: rest =>
    match decodeNat32 rest with
    | some (idx, rest') => some (.Symm idx, rest')
    | none => none
  | 2 :: rest =>
    match decodeNat32 rest with
    | some (i1, rest1) =>
      match decodeNat32 rest1 with
      | some (i2, rest2) => some (.Trans i1 i2, rest2)
      | none => none
    | none => none
  | 3 :: rest =>
    match decodeNat32 rest with
    | some (f, rest1) =>
      match decodeNat16 rest1 with
      | some (cnt, rest2) =>
        if cnt > BZPK01_MAX_ARITY then none
        else
          match decodeMany decodeNat32 cnt rest2 with
          | some (idxs, rest3) => some (.Cong f idxs, rest3)
          | none => none
      | none => none
    | none => none
  | 4 :: rest =>
    match decodeNat32 rest with
    | some (idx, rest1) =>
      match decodeNat16 rest1 with
      | some (cnt, rest2) =>
        if cnt > BZPK01_MAX_SUBST then none
        else
          match decodeMany decodeSubstEntry cnt rest2 with
          | some (σ, rest3) => some (.Subst idx σ, rest3)
          | none => none
      | none => none
    | none => none
  | 5 :: rest =>
    match decodeNat32 rest with
    | some (axIdx, rest') => some (.Ax axIdx, rest')
    | none => none
  | _ => none

/--
**Canonical `BZPK01` Wire Decoder (`decodeCert`)**:
Validates magic `"BZPK01"`, `version = 1`, `reserved = 0`, `flags = 0`, count/arity/depth bounds,
and rejects any trailing bytes (`rest == []`).
-/
def decodeCert (bs : List UInt8) : Option CertBundle :=
  if bs.take 6 != BZPK01_MAGIC then none
  else
    match decodeNat16 (bs.drop 6) with
    | some (ver, rest1) =>
      if ver != BZPK01_VERSION.toNat then none
      else
        match decodeNat16 rest1 with
        | some (rsv, rest2) =>
          match decodeNat16 rest2 with
          | some (flags, rest3) =>
            if rsv != 0 || flags != 0 then none
            else
              match decodeNat32 rest3 with
              | some (axCnt, rest4) =>
                if axCnt > BZPK01_MAX_AXIOMS then none
                else
                  match decodeMany decodeGoal axCnt rest4 with
                  | some (axioms, rest5) =>
                    match decodeGoal rest5 with
                    | some (goal, rest6) =>
                      match decodeNat32 rest6 with
                      | some (stepCnt, rest7) =>
                        if stepCnt > BZPK01_MAX_STEPS then none
                        else
                          match decodeMany decodeStep stepCnt rest7 with
                          | some (cert, []) => some ⟨axioms, goal, cert⟩
                          | _ => none
                      | none => none
                    | none => none
                  | none => none
              | none => none
          | none => none
        | none => none
    | none => none

/-! #### Universal Canonical Wire Round-Trip & Soundness Proofs -/

/-- Well-formed term predicate matching `BZPK01` wire bounds (`id < 2^32`, `arity ≤ 32`, `depth < budget`). -/
def WfTerm : Nat → Term → Prop
  | 0, _ => False
  | _, .var v => v < 2 ^ 32
  | _, .app f [] => f < 2 ^ 32
  | budget + 1, .app f (a :: as) =>
    f < 2 ^ 32 ∧ (a :: as).length ≤ BZPK01_MAX_ARITY ∧
    (∀ t ∈ a :: as, WfTerm budget t)

def WfGoal (g : EqGoal) : Prop :=
  WfTerm (BZPK01_MAX_DEPTH + 1) g.lhs ∧ WfTerm (BZPK01_MAX_DEPTH + 1) g.rhs

def WfSubstEntry (e : PVarId × Term) : Prop :=
  e.1 < 2 ^ 32 ∧ WfTerm (BZPK01_MAX_DEPTH + 1) e.2

def WfStep : CertStep → Prop
  | .Refl t => WfTerm (BZPK01_MAX_DEPTH + 1) t
  | .Symm idx => idx < 2 ^ 32
  | .Trans i1 i2 => i1 < 2 ^ 32 ∧ i2 < 2 ^ 32
  | .Cong f args => f < 2 ^ 32 ∧ args.length ≤ BZPK01_MAX_ARITY ∧ (∀ x ∈ args, x < 2 ^ 32)
  | .Subst idx σ => idx < 2 ^ 32 ∧ σ.length ≤ BZPK01_MAX_SUBST ∧ (∀ e ∈ σ, WfSubstEntry e)
  | .Ax axIdx => axIdx < 2 ^ 32

def WfCertBundle (b : CertBundle) : Prop :=
  b.axioms.length ≤ BZPK01_MAX_AXIOMS ∧
  (∀ g ∈ b.axioms, WfGoal g) ∧
  WfGoal b.goal ∧
  b.cert.length ≤ BZPK01_MAX_STEPS ∧
  (∀ s ∈ b.cert, WfStep s)

theorem decodeTermAux_encodeTerm (budget : Nat) :
    ∀ (t : Term) (rest : List UInt8),
      WfTerm budget t →
      decodeTermAux budget (encodeTerm t ++ rest) = some (t, rest) := by
  induction budget with
  | zero => intro t _ ht; exact False.elim ht
  | succ b ih =>
    intro t rest ht
    cases t with
    | var v =>
      simp only [encodeTerm, List.cons_append, decodeTermAux, decodeNat32_encodeNat32 v ht rest]
    | app f args =>
      cases args with
      | nil =>
        simp only [encodeTerm, List.cons_append, decodeTermAux, decodeNat32_encodeNat32 f ht rest]
      | cons a as =>
        rcases ht with ⟨hf, har, hargs⟩
        have har16 : (a :: as).length < 2 ^ 16 := by unfold BZPK01_MAX_ARITY at har; omega
        have hcond : ((a :: as).length == 0 || decide ((a :: as).length > BZPK01_MAX_ARITY)) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
          exact ⟨Nat.succ_ne_zero _, Nat.not_lt.mpr har⟩
        simp only [encodeTerm, List.cons_append, List.append_assoc, decodeTermAux,
          encodeTermList_eq_encodeMany]
        rw [decodeNat32_encodeNat32 f hf]
        dsimp only
        rw [decodeNat16_encodeNat16 (a :: as).length har16]
        dsimp only
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        rw [decodeMany_encodeMany encodeTerm (decodeTermAux b) (WfTerm b) ih (a :: as) rest hargs]

private theorem decodeGoal_encodeGoal (g : EqGoal) (rest : List UInt8) (hg : WfGoal g) :
    decodeGoal (encodeGoal g ++ rest) = some (g, rest) := by
  rcases g with ⟨lhs, rhs⟩
  rcases hg with ⟨hl, hr⟩
  simp only [encodeGoal, List.append_assoc, decodeGoal, decodeTerm]
  rw [decodeTermAux_encodeTerm _ lhs _ hl]
  dsimp only
  rw [decodeTermAux_encodeTerm _ rhs rest hr]

private theorem decodeSubstEntry_encodeSubstEntry (e : PVarId × Term) (rest : List UInt8)
    (he : WfSubstEntry e) :
    decodeSubstEntry (encodeSubstEntry e ++ rest) = some (e, rest) := by
  rcases e with ⟨v, t⟩
  rcases he with ⟨hv, ht⟩
  simp only [encodeSubstEntry, List.append_assoc, decodeSubstEntry, decodeTerm]
  rw [decodeNat32_encodeNat32 v hv]
  dsimp only
  rw [decodeTermAux_encodeTerm _ t rest ht]

theorem decodeStep_encodeStep (s : CertStep) (rest : List UInt8) (hs : WfStep s) :
    decodeStep (encodeStep s ++ rest) = some (s, rest) := by
  cases s with
  | Refl t =>
    simp only [encodeStep, List.cons_append, decodeStep, decodeTerm]
    rw [decodeTermAux_encodeTerm _ t rest hs]
  | Symm idx =>
    simp only [encodeStep, List.cons_append, decodeStep, decodeNat32_encodeNat32 idx hs rest]
  | Trans i1 i2 =>
    rcases hs with ⟨h1, h2⟩
    simp only [encodeStep, List.cons_append, List.append_assoc, decodeStep]
    rw [decodeNat32_encodeNat32 i1 h1]
    dsimp only
    rw [decodeNat32_encodeNat32 i2 h2 rest]
  | Cong f args =>
    rcases hs with ⟨hf, hlen, hargs⟩
    have hlen16 : args.length < 2 ^ 16 := by unfold BZPK01_MAX_ARITY at hlen; omega
    have hgt : ¬(args.length > BZPK01_MAX_ARITY) := Nat.not_lt.mpr hlen
    simp only [encodeStep, List.cons_append, List.append_assoc, decodeStep]
    rw [decodeNat32_encodeNat32 f hf]
    dsimp only
    rw [decodeNat16_encodeNat16 args.length hlen16]
    dsimp only
    simp only [hgt, ↓reduceIte]
    rw [decodeMany_encodeMany encodeNat32 decodeNat32 (· < 2 ^ 32)
          (fun x rest hx => decodeNat32_encodeNat32 x hx rest) args rest hargs]
  | Subst idx σ =>
    rcases hs with ⟨hidx, hlen, hσ⟩
    have hlen16 : σ.length < 2 ^ 16 := by unfold BZPK01_MAX_SUBST at hlen; omega
    have hgt : ¬(σ.length > BZPK01_MAX_SUBST) := Nat.not_lt.mpr hlen
    simp only [encodeStep, List.cons_append, List.append_assoc, decodeStep]
    rw [decodeNat32_encodeNat32 idx hidx]
    dsimp only
    rw [decodeNat16_encodeNat16 σ.length hlen16]
    dsimp only
    simp only [hgt, ↓reduceIte]
    rw [decodeMany_encodeMany encodeSubstEntry decodeSubstEntry WfSubstEntry
          decodeSubstEntry_encodeSubstEntry σ rest hσ]
  | Ax axIdx =>
    simp only [encodeStep, List.cons_append, decodeStep, decodeNat32_encodeNat32 axIdx hs rest]

/--
**Universal `BZPK01` Wire Round-Trip Theorem (`decodeCert_encodeCert`)**:
For EVERY well-formed `CertBundle` `b` within `BZPK01` limits, decoding `encodeCert b` recovers
`some b` with ZERO data loss and ZERO trailing bytes!
-/
theorem decodeCert_encodeCert (b : CertBundle) (hb : WfCertBundle b) :
    decodeCert (encodeCert b) = some b := by
  rcases b with ⟨axioms, goal, cert⟩
  rcases hb with ⟨haxLen, haxWf, hgoalWf, hcertLen, hcertWf⟩
  dsimp only at haxLen haxWf hgoalWf hcertLen hcertWf
  have hax32 : axioms.length < 2 ^ 32 := by unfold BZPK01_MAX_AXIOMS at haxLen; omega
  have hcert32 : cert.length < 2 ^ 32 := by unfold BZPK01_MAX_STEPS at hcertLen; omega
  have haxGt : ¬(axioms.length > BZPK01_MAX_AXIOMS) := Nat.not_lt.mpr haxLen
  have hcertGt : ¬(cert.length > BZPK01_MAX_STEPS) := Nat.not_lt.mpr hcertLen
  unfold decodeCert encodeCert
  dsimp only
  let body := encodeNat32 axioms.length ++ encodeMany encodeGoal axioms ++ encodeGoal goal ++
      encodeNat32 cert.length ++ encodeMany encodeStep cert
  have henc : BZPK01_MAGIC ++ u16LE BZPK01_VERSION ++ u16LE 0 ++ u16LE 0 ++
      encodeNat32 axioms.length ++ encodeMany encodeGoal axioms ++ encodeGoal goal ++
      encodeNat32 cert.length ++ encodeMany encodeStep cert =
      BZPK01_MAGIC ++ u16LE BZPK01_VERSION ++ u16LE 0 ++ u16LE 0 ++ body := by
    simp only [body, List.append_assoc]
  rw [henc]
  have htake : (BZPK01_MAGIC ++ u16LE BZPK01_VERSION ++ u16LE 0 ++ u16LE 0 ++ body).take 6 =
      BZPK01_MAGIC := by
    simp only [BZPK01_MAGIC, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero]
  have hdrop : (BZPK01_MAGIC ++ u16LE BZPK01_VERSION ++ u16LE 0 ++ u16LE 0 ++ body).drop 6 =
      u16LE BZPK01_VERSION ++ u16LE 0 ++ u16LE 0 ++ body := by
    simp only [BZPK01_MAGIC, List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero]
  rw [htake, hdrop]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
  have hhdr : decodeNat16 (u16LE BZPK01_VERSION ++ (u16LE 0 ++ (u16LE 0 ++ body))) =
      some (1, u16LE 0 ++ (u16LE 0 ++ body)) := rfl
  have hrsv : decodeNat16 (u16LE 0 ++ (u16LE 0 ++ body)) = some (0, u16LE 0 ++ body) := rfl
  have hflg : decodeNat16 (u16LE 0 ++ body) = some (0, body) := rfl
  have hverEq : (1 != BZPK01_VERSION.toNat) = false := by decide
  rw [hhdr]; dsimp only
  rw [hverEq]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hrsv]; dsimp only
  rw [hflg]; dsimp only
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  simp only [body, List.append_assoc]
  rw [decodeNat32_encodeNat32 axioms.length hax32]; dsimp only
  simp only [haxGt, ↓reduceIte]
  rw [decodeMany_encodeMany encodeGoal decodeGoal WfGoal decodeGoal_encodeGoal axioms _ haxWf]; dsimp only
  rw [decodeGoal_encodeGoal goal _ hgoalWf]; dsimp only
  rw [decodeNat32_encodeNat32 cert.length hcert32]; dsimp only
  simp only [hcertGt, ↓reduceIte]
  have hsteps := decodeMany_encodeMany encodeStep decodeStep WfStep decodeStep_encodeStep cert [] hcertWf
  rw [List.append_nil] at hsteps
  rw [hsteps]

/-- Canonical single-entry wire verifier matching `tools/mblaze/src/proof_kernel.c:mb_pk_verify_wire`. -/
def verifyCertBytes (bs : List UInt8) : Bool :=
  match decodeCert bs with
  | none => false
  | some b => checkCert b.axioms b.goal b.cert

/-- Semantic validity predicate: `bs` decodes to a bundle whose axioms semantically entail its goal
in EVERY algebraic model `M`. -/
def ValidProof (bs : List UInt8) : Prop :=
  ∃ b : CertBundle, decodeCert bs = some b ∧ Entails b.axioms b.goal

/--
**Master Wire Proof-Kernel Soundness Theorem (`verifyCertBytes_sound`)**:
If `verifyCertBytes bs = true`, then `bs` decodes to a canonical `CertBundle` `b` whose `axioms`
semantically entail `b.goal` in EVERY algebraic model `M`!
-/
theorem verifyCertBytes_sound (bs : List UInt8) (h : verifyCertBytes bs = true) :
    ValidProof bs := by
  unfold verifyCertBytes at h
  cases hd : decodeCert bs with
  | none => simp [hd] at h
  | some b =>
    rw [hd] at h
    exact ⟨b, hd, checkCert_sound b.axioms b.goal b.cert h⟩

/-! #### `decide`-Verified Golden `BZPK01` Witness (`blazeOptBundle`) & Forgery Rejections -/

/-- Exact Blaze 64-bit optimizer proof bundle (`add(0, mul(v0, 4)) = shl(v0, 2)`), matching
`ProofKernel.lean` and `tools/mblaze/tests/test_proof_kernel.c:build_lean_blaze_opt_bundle`. -/
def blazeOptBundle : CertBundle :=
  ⟨blazeOptAxioms, blazeOptGoal, blazeOptCert⟩

/-- Canonical `BZPK01` wire bytes for `blazeOptBundle`. -/
def blazeOptWireBytes : List UInt8 :=
  encodeCert blazeOptBundle

private theorem blazeOptBundle_wire_roundtrip_bool :
    optionCertBundleEq (decodeCert blazeOptWireBytes) (some blazeOptBundle) = true := by
  decide

/-- **`decide`-Verified Golden `BZPK01` Round-Trip Theorem**:
Encoding and decoding the 15-step Blaze optimizer proof certificate recovers `blazeOptBundle`! -/
theorem blazeOptBundle_wire_roundtrip :
    decodeCert (encodeCert blazeOptBundle) = some blazeOptBundle :=
  optionCertBundleEq_sound _ _ blazeOptBundle_wire_roundtrip_bool

/-- **`decide`-Verified Golden `BZPK01` Wire Verification**:
`verifyCertBytes (encodeCert blazeOptBundle) = true` (and `ValidProof` by `verifyCertBytes_sound`)! -/
theorem blazeOptBundle_wire_verified :
    verifyCertBytes (encodeCert blazeOptBundle) = true := by
  decide

theorem blazeOptBundle_wire_valid_proof :
    ValidProof (encodeCert blazeOptBundle) :=
  verifyCertBytes_sound _ blazeOptBundle_wire_verified

/-- Adversarial rejection witnesses: bad magic, truncated payload, and trailing bytes are refused. -/
theorem bzpk01_rejects_bad_magic_and_trailing :
    verifyCertBytes (0x00 :: blazeOptWireBytes.drop 1) = false ∧
    verifyCertBytes (blazeOptWireBytes.take 12) = false ∧
    verifyCertBytes (blazeOptWireBytes ++ [0x00]) = false := by
  decide

/-! ============================================================================
    SECTION 2: Dual-Arch Verified Bootstrap Backend
    (`MiniBlaze → X86_64` + `ELF64_x86_64` (`e_machine = 62`) + `PE32+`)
    Reuses `BlazeSemantics.X86_64` directly with zero ISA duplication.
    ============================================================================ -/

/-- Number of x86-64 expression temporary registers (`RAX, RDX, RSI, RDI, R12, R13`). -/
def x86NumTemps : Nat := 6

/-- Number of x86-64 local variable registers (`RBX, RBP, R10, R11, R8, R9`). -/
def x86NumLocals : Nat := 6

/-- Number of System V AMD64 entry argument registers (`RDI, RSI, RDX, RCX, R8, R9`). -/
def x86NumArgs : Nat := 6

/-- Expression temporary register allocation (disjoint from `RCX`, `RSP`, locals, and `R14`/`R15`). -/
def x86Temp : Nat → X86_64.Reg
  | 0 => X86_64.RAX
  | 1 => X86_64.RDX
  | 2 => X86_64.RSI
  | 3 => X86_64.RDI
  | 4 => X86_64.R12
  | _ => X86_64.R13

/-- Dedicated scratch register (`RCX`) used for `SHL/SHR CL` shifts and `CMOV` materialization. -/
def x86Scratch : X86_64.Reg := X86_64.RCX

/-- Local variable register allocation (`l0..l5`, aligned so `l4 = R8`, `l5 = R9` for zero-clobber SysV init). -/
def x86Local : Nat → X86_64.Reg
  | 0 => X86_64.RBX
  | 1 => X86_64.RBP
  | 2 => X86_64.R10
  | 3 => X86_64.R11
  | 4 => X86_64.R8
  | _ => X86_64.R9

/-- System V AMD64 integer argument register (`RDI, RSI, RDX, RCX, R8, R9`). -/
def x86ArgReg : Nat → X86_64.Reg
  | 0 => X86_64.RDI
  | 1 => X86_64.RSI
  | 2 => X86_64.RDX
  | 3 => X86_64.RCX
  | 4 => X86_64.R8
  | _ => X86_64.R9

/-- Pinned x86-64 SFI linear-memory slice base (`R14`) and power-of-two mask (`R15`). -/
def X86_SLICE_BASE : X86_64.Reg := X86_64.R14
def X86_SLICE_MASK : X86_64.Reg := X86_64.R15

private theorem x86Temp_ne_temp {i j : Nat} (hi : i < x86NumTemps) (hj : j < x86NumTemps)
    (hne : i ≠ j) : x86Temp i ≠ x86Temp j := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by unfold x86NumTemps at hi; omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by unfold x86NumTemps at hj; omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hne | decide

private theorem x86Temp_ne_local {i j : Nat} (hi : i < x86NumTemps) (hj : j < x86NumLocals) :
    x86Temp i ≠ x86Local j := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by unfold x86NumTemps at hi; omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by unfold x86NumLocals at hj; omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem x86Temp_ne_scratch {i : Nat} (hi : i < x86NumTemps) :
    x86Temp i ≠ x86Scratch := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by unfold x86NumTemps at hi; omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem x86Temp_ne_rsp {i : Nat} (hi : i < x86NumTemps) :
    x86Temp i ≠ X86_64.RSP := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by unfold x86NumTemps at hi; omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem x86Temp_ne_base {i : Nat} (hi : i < x86NumTemps) :
    x86Temp i ≠ X86_SLICE_BASE := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by unfold x86NumTemps at hi; omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem x86Temp_ne_mask {i : Nat} (hi : i < x86NumTemps) :
    x86Temp i ≠ X86_SLICE_MASK := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by unfold x86NumTemps at hi; omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem x86Local_ne_local {i j : Nat} (hi : i < x86NumLocals) (hj : j < x86NumLocals)
    (hne : i ≠ j) : x86Local i ≠ x86Local j := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by unfold x86NumLocals at hi; omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by unfold x86NumLocals at hj; omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hne | decide

private theorem x86Local_ne_rsp {i : Nat} (hi : i < x86NumLocals) :
    x86Local i ≠ X86_64.RSP := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by unfold x86NumLocals at hi; omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem x86Local_ne_base {i : Nat} (hi : i < x86NumLocals) :
    x86Local i ≠ X86_SLICE_BASE := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by unfold x86NumLocals at hi; omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem x86Local_ne_mask {i : Nat} (hi : i < x86NumLocals) :
    x86Local i ≠ X86_SLICE_MASK := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by unfold x86NumLocals at hi; omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem x86Scratch_ne_local {i : Nat} (hi : i < x86NumLocals) :
    x86Scratch ≠ x86Local i := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by unfold x86NumLocals at hi; omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Exact encoded byte length of an x86-64 instruction list (fast O(N) sum without encoding). -/
def x86SeqByteLen : List X86_64.Inst → Nat
  | [] => 0
  | i :: rest => X86_64.instByteLen i + x86SeqByteLen rest

private theorem x86SeqByteLen_append (xs ys : List X86_64.Inst) :
    x86SeqByteLen (xs ++ ys) = x86SeqByteLen xs + x86SeqByteLen ys := by
  induction xs with
  | nil => simp [x86SeqByteLen]
  | cons i rest ih => simp [x86SeqByteLen, ih, Nat.add_assoc]

private theorem x86SeqByteLen_cons (i : X86_64.Inst) (rest : List X86_64.Inst) :
    x86SeqByteLen (i :: rest) = X86_64.instByteLen i + x86SeqByteLen rest := rfl

private theorem encodeX86Seq_length (insts : List X86_64.Inst) :
    (X86_64.encodeX86Seq insts).length = x86SeqByteLen insts := by
  induction insts with
  | nil => rfl
  | cons i rest ih =>
    simp only [X86_64.encodeX86Seq, List.flatMap_cons, List.length_append, X86_64.encodeX86_length,
      x86SeqByteLen]
    exact congrArg (X86_64.instByteLen i + ·) ih

/-- Strict signed 32-bit branch displacement bound (`2^31`). -/
def maxRel32Mag : Nat := 2147483648

/-- Compile a `MiniBlaze.Expr` to straight-line `X86_64.Inst` targeting `x86Temp dst`. -/
def compileExprX86 (dst : Nat) : Expr → Option (List X86_64.Inst)
  | .const imm =>
    if dst < x86NumTemps then some [.movImm64 (x86Temp dst) imm] else none
  | .var id =>
    if dst < x86NumTemps && id < x86NumLocals then
      some [.movReg (x86Temp dst) (x86Local id)]
    else none
  | .unary op e =>
    if dst < x86NumTemps then
      match compileExprX86 dst e with
      | none => none
      | some ce =>
        let r := x86Temp dst
        let tail : List X86_64.Inst :=
          match op with
          | .neg  => [.negReg r]
          | .bnot => [.notReg r]
          | .lnot => [.movImm64 x86Scratch 0#64, .cmpReg r x86Scratch,
                      .movImm64 r 0#64, .movImm64 x86Scratch 1#64, .cmov .e r x86Scratch]
        some (ce ++ tail)
    else none
  | .binary op lhs rhs =>
    if dst + 1 < x86NumTemps then
      match compileExprX86 dst lhs, compileExprX86 (dst + 1) rhs with
      | some cL, some cR =>
        let r := x86Temp dst
        let t := x86Temp (dst + 1)
        let tail : List X86_64.Inst :=
          match op with
          | .add => [.addReg r t]
          | .sub => [.subReg r t]
          | .mul => [.imulReg r t]
          | .and => [.andReg r t]
          | .or  => [.orReg r t]
          | .xor => [.xorReg r t]
          | .shl => [.movReg x86Scratch t, .shlCl r]
          | .lsr => [.movReg x86Scratch t, .shrCl r]
          | .eq  => [.cmpReg r t, .movImm64 r 0#64, .movImm64 x86Scratch 1#64, .cmov .e r x86Scratch]
          | .ult => [.cmpReg r t, .movImm64 r 0#64, .movImm64 x86Scratch 1#64, .cmov .b r x86Scratch]
          | .slt => [.cmpReg r t, .movImm64 r 0#64, .movImm64 x86Scratch 1#64, .cmov .l r x86Scratch]
        some (cL ++ cR ++ tail)
      | _, _ => none
    else none
  | .load64 off =>
    if dst < x86NumTemps then
      match compileExprX86 dst off with
      | none => none
      | some cOff =>
        let r := x86Temp dst
        some (cOff ++ [.andReg r X86_SLICE_MASK, .addReg r X86_SLICE_BASE, .load64 r r 0#32])
    else none

/-- Compile a `MiniBlaze.Stmt` into position-independent `X86_64.Inst` with exact byte-offset jumps. -/
def compileStmtX86 : Stmt → Option (List X86_64.Inst)
  | .skip => some []
  | .seq s1 s2 =>
    match compileStmtX86 s1, compileStmtX86 s2 with
    | some c1, some c2 => some (c1 ++ c2)
    | _, _ => none
  | .letBind id rhs =>
    if id < x86NumLocals then
      match compileExprX86 0 rhs with
      | some ce => some (ce ++ [.movReg (x86Local id) (x86Temp 0)])
      | none => none
    else none
  | .assign id rhs =>
    if id < x86NumLocals then
      match compileExprX86 0 rhs with
      | some ce => some (ce ++ [.movReg (x86Local id) (x86Temp 0)])
      | none => none
    else none
  | .ifElse cond t f =>
    match compileExprX86 0 cond, compileStmtX86 t, compileStmtX86 f with
    | some cCond, some cT, some cF =>
      let lenT := x86SeqByteLen cT
      let lenF := x86SeqByteLen cF
      if lenT + 5 < maxRel32Mag && lenF < maxRel32Mag then
        some (cCond ++
              [.movImm64 x86Scratch 0#64,
               .cmpReg (x86Temp 0) x86Scratch,
               .jcc .e (BitVec.ofNat 32 (lenT + 5))] ++
              cT ++
              [.jmp (BitVec.ofNat 32 lenF)] ++
              cF)
      else none
    | _, _, _ => none
  | .whileLoop cond body =>
    match compileExprX86 0 cond, compileStmtX86 body with
    | some cCond, some cBody =>
      let lenC := x86SeqByteLen cCond
      let lenB := x86SeqByteLen cBody
      let backDist := lenC + 10 + 3 + 6 + lenB + 5
      if lenB + 5 < maxRel32Mag && backDist < maxRel32Mag then
        some (cCond ++
              [.movImm64 x86Scratch 0#64,
               .cmpReg (x86Temp 0) x86Scratch,
               .jcc .e (BitVec.ofNat 32 (lenB + 5))] ++
              cBody ++
              [.jmp (0#32 - BitVec.ofNat 32 backDist)])
      else none
    | _, _ => none
  | .store64 off val =>
    match compileExprX86 0 off, compileExprX86 1 val with
    | some cOff, some cVal =>
      let r0 := x86Temp 0
      let r1 := x86Temp 1
      some (cOff ++ cVal ++ [.andReg r0 X86_SLICE_MASK, .addReg r0 X86_SLICE_BASE, .store64 r0 0#32 r1])
    | _, _ => none

/-- System V AMD64 entry prologue moving `numParams` args (`RDI, RSI, RDX, RCX, R8, R9`)
into `x86Local 0..` and zeroing remaining locals, with ZERO clobbering of unread args. -/
def compileLocalInitX86 (numParams : Nat) : List X86_64.Inst :=
  [ if 0 < numParams then .movReg (x86Local 0) (x86ArgReg 0) else .movImm64 (x86Local 0) 0#64
  , if 1 < numParams then .movReg (x86Local 1) (x86ArgReg 1) else .movImm64 (x86Local 1) 0#64
  , if 2 < numParams then .movReg (x86Local 2) (x86ArgReg 2) else .movImm64 (x86Local 2) 0#64
  , if 3 < numParams then .movReg (x86Local 3) (x86ArgReg 3) else .movImm64 (x86Local 3) 0#64
  , if 4 < numParams then .movReg (x86Local 4) (x86ArgReg 4) else .movImm64 (x86Local 4) 0#64
  , if 5 < numParams then .movReg (x86Local 5) (x86ArgReg 5) else .movImm64 (x86Local 5) 0#64 ]

/-- Compile a `MiniBlaze.Program` into a complete System V AMD64 instruction list ending in `RET`. -/
def compileProgX86 (p : Program) : Option (List X86_64.Inst) :=
  if p.entry.numParams ≤ x86NumArgs && p.entry.numLocals ≤ x86NumLocals then
    match compileStmtX86 p.entry.body, compileExprX86 0 p.entry.retExpr with
    | some cBody, some cRet =>
      some (compileLocalInitX86 p.entry.numParams ++ cBody ++ cRet ++ [.ret])
    | _, _ => none
  else none

/-- Compile a `MiniBlaze.Program` all the way to raw x86-64 machine bytes (`List (BitVec 8)`). -/
def compileToX86Bytes (p : Program) : Option (List (BitVec 8)) :=
  (compileProgX86 p).map X86_64.encodeX86Seq

/-! #### x86-64 Lowering Correctness Proofs (`miniBlaze_x86_64_sound`) -/

/-- State agreement between `MiniBlaze` `(cfg, st)` and an `X86_64.State`. -/
structure X86StateMatches (cfg : SliceConfig) (st : ExecState) (s : X86_64.State) : Prop where
  locals : ∀ id : VarId, id < x86NumLocals → X86_64.readReg s (x86Local id) = st.env id
  base   : X86_64.readReg s X86_SLICE_BASE = cfg.base
  mask   : X86_64.readReg s X86_SLICE_MASK = cfg.mask
  mem    : s.mem = st.mem

/-- Helper predicate: preserves lower temps `< dst`, all locals, `RSP`, `R14/R15`, `mem`, `code`. -/
def X86PreservesOutside (dst : Nat) (s s' : X86_64.State) : Prop :=
  (∀ k, k < dst → k < x86NumTemps → X86_64.readReg s' (x86Temp k) = X86_64.readReg s (x86Temp k)) ∧
  (∀ id, id < x86NumLocals → X86_64.readReg s' (x86Local id) = X86_64.readReg s (x86Local id)) ∧
  X86_64.readReg s' X86_64.RSP = X86_64.readReg s X86_64.RSP ∧
  X86_64.readReg s' X86_SLICE_BASE = X86_64.readReg s X86_SLICE_BASE ∧
  X86_64.readReg s' X86_SLICE_MASK = X86_64.readReg s X86_SLICE_MASK ∧
  s'.mem = s.mem ∧
  s'.code = s.code

private theorem x86Preserves_trans {dst : Nat} {s1 s2 s3 : X86_64.State}
    (h1 : X86PreservesOutside dst s1 s2) (h2 : X86PreservesOutside dst s2 s3) :
    X86PreservesOutside dst s1 s3 :=
  ⟨fun k hk1 hk2 => (h2.1 k hk1 hk2).trans (h1.1 k hk1 hk2),
   fun id hid => (h2.2.1 id hid).trans (h1.2.1 id hid),
   h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1,
   h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

private theorem x86Preserves_mono {d1 d2 : Nat} {s s' : X86_64.State} (hle : d1 ≤ d2)
    (h : X86PreservesOutside d2 s s') : X86PreservesOutside d1 s s' :=
  ⟨fun k hk1 hk2 => h.1 k (Nat.lt_of_lt_of_le hk1 hle) hk2,
   h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

private theorem x86Preserves_writeTemp {dst : Nat} (hdst : dst < x86NumTemps) (s : X86_64.State)
    (v : BitVec 64) (rip' : BitVec 64) (fl' : X86_64.RFlags) :
    X86PreservesOutside dst s { X86_64.writeReg s (x86Temp dst) v with rip := rip', flags := fl' } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro k hk1 hk2
    exact X86_64.readReg_writeReg_other s (x86Temp dst) (x86Temp k) v
      (x86Temp_ne_temp hk2 hdst (by omega))
  · intro id hid
    exact X86_64.readReg_writeReg_other s (x86Temp dst) (x86Local id) v
      (x86Temp_ne_local hdst hid).symm
  · exact X86_64.readReg_writeReg_other s (x86Temp dst) X86_64.RSP v (x86Temp_ne_rsp hdst).symm
  · exact X86_64.readReg_writeReg_other s (x86Temp dst) X86_SLICE_BASE v (x86Temp_ne_base hdst).symm
  · exact X86_64.readReg_writeReg_other s (x86Temp dst) X86_SLICE_MASK v (x86Temp_ne_mask hdst).symm

private theorem x86Preserves_writeScratch {dst : Nat} (s : X86_64.State)
    (v : BitVec 64) (rip' : BitVec 64) (fl' : X86_64.RFlags) :
    X86PreservesOutside dst s { X86_64.writeReg s x86Scratch v with rip := rip', flags := fl' } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro k _ hk2
    exact X86_64.readReg_writeReg_other s x86Scratch (x86Temp k) v (x86Temp_ne_scratch hk2)
  · intro id hid
    exact X86_64.readReg_writeReg_other s x86Scratch (x86Local id) v (x86Scratch_ne_local hid).symm
  · exact X86_64.readReg_writeReg_other s x86Scratch X86_64.RSP v (by decide)
  · exact X86_64.readReg_writeReg_other s x86Scratch X86_SLICE_BASE v (by decide)
  · exact X86_64.readReg_writeReg_other s x86Scratch X86_SLICE_MASK v (by decide)

private theorem x86StateMatches_of_preserves {cfg : SliceConfig} {st : ExecState} {dst : Nat}
    {s s' : X86_64.State} (hm : X86StateMatches cfg st s) (hp : X86PreservesOutside dst s s') :
    X86StateMatches cfg st s' where
  locals := fun id hid => (hp.2.1 id hid).trans (hm.locals id hid)
  base := hp.2.2.2.1.trans hm.base
  mask := hp.2.2.2.2.1.trans hm.mask
  mem := hp.2.2.2.2.2.1.trans hm.mem

private theorem x86StateMatches_with_rip {cfg : SliceConfig} {st : ExecState}
    {s : X86_64.State} (hm : X86StateMatches cfg st s) (rip' : BitVec 64) :
    X86StateMatches cfg st { s with rip := rip' } :=
  ⟨hm.locals, hm.base, hm.mask, hm.mem⟩

theorem compileExprX86_straightLine (dst : Nat) (e : Expr) (insts : List X86_64.Inst)
    (hc : compileExprX86 dst e = some insts) :
    ∀ i ∈ insts, X86_64.isStraightLine i = true := by
  induction e generalizing dst insts with
  | const _ =>
    simp only [compileExprX86] at hc
    split at hc
    · cases hc; intro i hi; simp only [List.mem_singleton] at hi; rw [hi]; rfl
    · cases hc
  | var _ =>
    simp only [compileExprX86] at hc
    split at hc
    · cases hc; intro i hi; simp only [List.mem_singleton] at hi; rw [hi]; rfl
    · cases hc
  | unary op e ih =>
    simp only [compileExprX86] at hc
    split at hc
    · cases hce : compileExprX86 dst e with
      | none => simp [hce] at hc
      | some ce =>
        simp only [hce, Option.some.injEq] at hc
        rw [← hc]
        intro i hi
        rcases List.mem_append.mp hi with hi1 | hi2
        · exact ih dst ce hce i hi1
        · cases op <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi2 <;>
            (rcases hi2 with rfl | rfl | rfl | rfl | rfl <;> rfl)
    · cases hc
  | binary op l r ihl ihr =>
    simp only [compileExprX86] at hc
    split at hc
    · cases hl : compileExprX86 dst l with
      | none => simp [hl] at hc
      | some cL =>
        cases hr : compileExprX86 (dst + 1) r with
        | none => simp [hl, hr] at hc
        | some cR =>
          simp only [hl, hr, Option.some.injEq] at hc
          rw [← hc]
          intro i hi
          rcases List.mem_append.mp hi with hi12 | hi3
          · rcases List.mem_append.mp hi12 with hi1 | hi2
            · exact ihl dst cL hl i hi1
            · exact ihr (dst + 1) cR hr i hi2
          · cases op <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi3 <;>
              (rcases hi3 with rfl | rfl | rfl | rfl <;> rfl)
    · cases hc
  | load64 off ih =>
    simp only [compileExprX86] at hc
    split at hc
    · cases hoff : compileExprX86 dst off with
      | none => simp [hoff] at hc
      | some cOff =>
        simp only [hoff, Option.some.injEq] at hc
        rw [← hc]
        intro i hi
        rcases List.mem_append.mp hi with hi1 | hi2
        · exact ih dst cOff hoff i hi1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi2
          rcases hi2 with rfl | rfl | rfl <;> rfl
    · cases hc

private theorem stepsArch_add (m n : Nat) (s : X86_64.State) :
    X86_64.stepsArch (m + n) s = (X86_64.stepsArch m s).bind (X86_64.stepsArch n) := by
  induction m generalizing s with
  | zero => simp [X86_64.stepsArch]
  | succ k ih =>
    rw [Nat.succ_add, X86_64.stepsArch_succ, X86_64.stepsArch_succ]
    cases h : X86_64.stepArch s with
    | none => rfl
    | some s' => simpa using ih s'

private theorem codeBytesMatch_append' (code : X86_64.CodeMem) (addr : BitVec 64)
    (xs ys : List (BitVec 8)) (h : X86_64.CodeBytesMatch code addr (xs ++ ys)) :
    X86_64.CodeBytesMatch code addr xs ∧
    X86_64.CodeBytesMatch code (addr + BitVec.ofNat 64 xs.length) ys := by
  induction xs generalizing addr with
  | nil =>
    simp only [List.nil_append, List.length_nil] at h ⊢
    exact ⟨trivial, by simpa using h⟩
  | cons b rest ih =>
    simp only [List.cons_append, X86_64.CodeBytesMatch, List.length_cons] at h ⊢
    rcases ih (addr + 1#64) h.2 with ⟨hxs, hys⟩
    refine ⟨⟨h.1, hxs⟩, ?_⟩
    have haddr : addr + BitVec.ofNat 64 (rest.length + 1) =
        (addr + 1#64) + BitVec.ofNat 64 rest.length := by
      have h1 : BitVec.ofNat 64 (rest.length + 1) = 1#64 + BitVec.ofNat 64 rest.length := by
        rw [Nat.add_comm, BitVec.ofNat_add]
      rw [h1, ← BitVec.add_assoc]
    rw [haddr]
    exact hys

private theorem fetchBytes_of_codeBytesMatch' (code : X86_64.CodeMem) (addr : BitVec 64)
    (xs : List (BitVec 8)) (n : Nat) (hlen : xs.length ≤ n)
    (hmatch : X86_64.CodeBytesMatch code addr xs) :
    ∃ tail, X86_64.fetchBytes code addr n = xs ++ tail := by
  induction xs generalizing addr n with
  | nil => exact ⟨X86_64.fetchBytes code addr n, rfl⟩
  | cons b rest ih =>
    cases n with
    | zero => simp at hlen
    | succ m =>
      simp only [X86_64.CodeBytesMatch] at hmatch
      rcases ih (addr + 1#64) m (by simp at hlen; omega) hmatch.2 with ⟨tail, htail⟩
      exact ⟨tail, by simp [X86_64.fetchBytes, hmatch.1, htail]⟩

private theorem stepArch_of_codeBytesMatch (s : X86_64.State) (inst : X86_64.Inst)
    (hmatch : X86_64.CodeBytesMatch s.code s.rip (X86_64.encodeX86 inst)) :
    X86_64.stepArch s = X86_64.step s inst := by
  have hle15 : (X86_64.encodeX86 inst).length ≤ 15 := by
    rw [X86_64.encodeX86_length]; exact X86_64.instByteLen_le_15 inst
  rcases fetchBytes_of_codeBytesMatch' s.code s.rip (X86_64.encodeX86 inst) 15 hle15 hmatch with
    ⟨tail, hfetch⟩
  simp only [X86_64.stepArch, hfetch, X86_64.decodeX86_encodeX86]

private theorem stepSeq_rip_of_straightLine (insts : List X86_64.Inst) (s s' : X86_64.State)
    (hsl : ∀ i ∈ insts, X86_64.isStraightLine i = true)
    (hrun : X86_64.stepSeq s insts = some s') :
    s'.rip = s.rip + BitVec.ofNat 64 (x86SeqByteLen insts) := by
  induction insts generalizing s with
  | nil =>
    simp only [X86_64.stepSeq_nil, Option.some.injEq] at hrun
    rw [← hrun]; simp [x86SeqByteLen]
  | cons inst rest ih =>
    simp only [X86_64.stepSeq_cons] at hrun
    rcases X86_64.step_straightLine s inst (hsl inst (List.Mem.head rest)) with ⟨s1, hstep, hrip1, _⟩
    rw [hstep, Option.bind_some] at hrun
    have hrest := ih s1 (fun i hi => hsl i (List.Mem.tail inst hi)) hrun
    rw [hrest, hrip1, x86SeqByteLen_cons, BitVec.ofNat_add, BitVec.add_assoc]

private theorem x86_sub_zero_zf (a : BitVec 64) : (X86_64.subFlags a 0#64).zf = (a == 0#64) := by
  simp [X86_64.subFlags]

private theorem signExtend_ofNat_lt_2p31 (n : Nat) (hn : n < maxRel32Mag) :
    (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
  unfold maxRel32Mag at hn
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega : 32 ≤ 64)]
  simp only [BitVec.toInt_eq_msb_cond, BitVec.toNat_ofNat]
  have hlt32 : n < 2 ^ 32 := by omega
  have hlt64 : n < 2 ^ 64 := by omega
  have hmsb32 : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32, decide_eq_false_iff_not]
    omega
  have hmsb64 : (BitVec.ofNat 64 n).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, decide_eq_false_iff_not]
    omega
  simp [hmsb32, hmsb64, Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hlt64]

private theorem bv64_add_sub_self (a d : BitVec 64) : a + d + (0#64 - d) = a := by
  bv_omega

private theorem signExtend_neg_ofNat_lt_2p31 (n : Nat) (hn : n < maxRel32Mag) :
    (0#32 - BitVec.ofNat 32 n).signExtend 64 = 0#64 - BitVec.ofNat 64 n := by
  unfold maxRel32Mag at hn
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega : 32 ≤ 64)]
  by_cases h0 : n = 0
  · subst h0; decide
  · have h1 : (0#32 - BitVec.ofNat 32 n).toInt = -(n : Int) := by
      have hsub : (0#32 - BitVec.ofNat 32 n).toNat = 2 ^ 32 - n := by
        simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
        omega
      rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, hsub]
      have hge : 2 ^ 31 ≤ 2 ^ 32 - n := by omega
      simp [hge]; omega
    have h2 : (0#64 - BitVec.ofNat 64 n).toInt = -(n : Int) := by
      have hsub : (0#64 - BitVec.ofNat 64 n).toNat = 2 ^ 64 - n := by
        simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
        omega
      rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, hsub]
      have hge : 2 ^ 63 ≤ 2 ^ 64 - n := by omega
      simp [hge]; omega
    rw [h1, h2]

@[simp] private theorem readReg_mk (regs : X86_64.Reg → BitVec 64) (rip : BitVec 64)
    (fl : X86_64.RFlags) (mem : X86_64.Mem) (code : X86_64.CodeMem) (r : X86_64.Reg) :
    X86_64.readReg ⟨regs, rip, fl, mem, code⟩ r = regs r := rfl

@[simp] private theorem writeReg_regs_same (s : X86_64.State) (r : X86_64.Reg) (v : BitVec 64) :
    (X86_64.writeReg s r v).regs r = v := by
  simp [X86_64.writeReg]

private theorem writeReg_regs_other (s : X86_64.State) (r r' : X86_64.Reg) (v : BitVec 64)
    (h : r' ≠ r) : (X86_64.writeReg s r v).regs r' = X86_64.readReg s r' := by
  simp [X86_64.writeReg, X86_64.readReg, h]

private theorem stepSeq_cmp_to_bool (s : X86_64.State) (dst : Nat) (hdst : dst < x86NumTemps)
    (ra rb : X86_64.Reg) (c : BlazeLir.IntCond) :
    ∃ s', X86_64.stepSeq s
        [.cmpReg ra rb, .movImm64 (x86Temp dst) 0#64, .movImm64 x86Scratch 1#64,
         .cmov (X86_64.intCondToX86 c) (x86Temp dst) x86Scratch] = some s' ∧
      X86_64.readReg s' (x86Temp dst) =
        (if BlazeLir.evalIntCond c (X86_64.readReg s ra) (X86_64.readReg s rb) then 1#64 else 0#64) ∧
      X86PreservesOutside dst s s' := by
  have hne : x86Temp dst ≠ x86Scratch := x86Temp_ne_scratch hdst
  let s1 : X86_64.State := { s with rip := s.rip + 3#64, flags := X86_64.subFlags (X86_64.readReg s ra) (X86_64.readReg s rb) }
  let s2 : X86_64.State := { X86_64.writeReg s1 (x86Temp dst) 0#64 with rip := s1.rip + 10#64 }
  let s3 : X86_64.State := { X86_64.writeReg s2 x86Scratch 1#64 with rip := s2.rip + 10#64 }
  let condVal := (X86_64.intCondToX86 c).eval s3.flags
  let s4 : X86_64.State := { X86_64.writeReg s3 (x86Temp dst) (if condVal then X86_64.readReg s3 x86Scratch else X86_64.readReg s3 (x86Temp dst)) with rip := s3.rip + 4#64 }
  have hrun : X86_64.stepSeq s
      [.cmpReg ra rb, .movImm64 (x86Temp dst) 0#64, .movImm64 x86Scratch 1#64,
       .cmov (X86_64.intCondToX86 c) (x86Temp dst) x86Scratch] = some s4 := rfl
  have hfl : condVal = BlazeLir.evalIntCond c (X86_64.readReg s ra) (X86_64.readReg s rb) :=
    X86_64.x86_cmp_cond_matches_intCond c (X86_64.readReg s ra) (X86_64.readReg s rb)
  have hsc3 : X86_64.readReg s3 x86Scratch = 1#64 := by simp [s3]
  have hdst3 : X86_64.readReg s3 (x86Temp dst) = 0#64 := by
    simp only [s3, readReg_mk, writeReg_regs_other _ _ _ _ hne]
    simp [s2]
  refine ⟨s4, hrun, ?_, ?_⟩
  · simp [s4, hfl, hsc3, hdst3]
  · exact x86Preserves_trans ⟨fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩
      (x86Preserves_trans (x86Preserves_writeTemp hdst s1 _ _ _)
      (x86Preserves_trans (x86Preserves_writeScratch s2 _ _ _)
        (x86Preserves_writeTemp hdst s3 _ _ _)))

/-- **Expression Lowering Correctness (`compileExprX86_correct`)**:
Executing `compileExprX86 dst e` via `X86_64.stepSeq` writes exact `evalExpr cfg st e` into
`x86Temp dst`, advances `RIP` by `x86SeqByteLen insts`, and preserves everything outside temps `≥ dst`. -/
theorem compileExprX86_correct (cfg : SliceConfig) (st : ExecState) (dst : Nat) (e : Expr)
    (insts : List X86_64.Inst) (hc : compileExprX86 dst e = some insts)
    (s : X86_64.State) (hm : X86StateMatches cfg st s) :
    ∃ s', X86_64.stepSeq s insts = some s' ∧
      X86_64.readReg s' (x86Temp dst) = evalExpr cfg st e ∧
      s'.rip = s.rip + BitVec.ofNat 64 (x86SeqByteLen insts) ∧
      X86PreservesOutside dst s s' := by
  induction e generalizing dst insts s with
  | const imm =>
    simp only [compileExprX86] at hc
    split at hc
    · rename_i hdst
      cases hc
      let s1 : X86_64.State := { X86_64.writeReg s (x86Temp dst) imm with rip := s.rip + 10#64 }
      have hrun : X86_64.stepSeq s [.movImm64 (x86Temp dst) imm] = some s1 := rfl
      refine ⟨s1, hrun, by simp [s1, evalExpr],
              stepSeq_rip_of_straightLine _ s s1 (by intro i hi; simp at hi; rw [hi]; rfl) hrun,
              x86Preserves_writeTemp hdst s imm _ _⟩
    · cases hc
  | var id =>
    simp only [compileExprX86] at hc
    split at hc
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      cases hc
      let s1 : X86_64.State := { X86_64.writeReg s (x86Temp dst) (X86_64.readReg s (x86Local id)) with rip := s.rip + 3#64 }
      have hrun : X86_64.stepSeq s [.movReg (x86Temp dst) (x86Local id)] = some s1 := rfl
      refine ⟨s1, hrun, by simp [s1, evalExpr, hm.locals id hcond.2],
              stepSeq_rip_of_straightLine _ s s1 (by intro i hi; simp at hi; rw [hi]; rfl) hrun,
              x86Preserves_writeTemp hcond.1 s _ _ _⟩
    · cases hc
  | unary op e ih =>
    simp only [compileExprX86] at hc
    split at hc
    · rename_i hdst
      cases hce : compileExprX86 dst e with
      | none => simp [hce] at hc
      | some ce =>
        simp only [hce, Option.some.injEq] at hc
        rw [← hc]
        rcases ih dst ce hce s hm with ⟨s1, hrun1, hval1, _, hpres1⟩
        have hsl_all := compileExprX86_straightLine dst (.unary op e) _ (by
          simp only [compileExprX86, hdst, ↓reduceIte, hce]; rfl)
        cases op with
        | neg =>
          let s2 : X86_64.State := { X86_64.writeReg s1 (x86Temp dst) (-(X86_64.readReg s1 (x86Temp dst))) with
            rip := s1.rip + 3#64, flags := X86_64.subFlags 0#64 (X86_64.readReg s1 (x86Temp dst)) }
          have hrun : X86_64.stepSeq s (ce ++ [.negReg (x86Temp dst)]) = some s2 := by
            rw [X86_64.stepSeq_append, hrun1, Option.bind_some]; rfl
          refine ⟨s2, hrun, by simp [s2, hval1, evalExpr, evalUnOp, BitVec.zero_sub],
                  stepSeq_rip_of_straightLine _ s s2 hsl_all hrun,
                  x86Preserves_trans hpres1 (x86Preserves_writeTemp hdst s1 _ _ _)⟩
        | bnot =>
          let s2 : X86_64.State := { X86_64.writeReg s1 (x86Temp dst) (~~~(X86_64.readReg s1 (x86Temp dst))) with
            rip := s1.rip + 3#64 }
          have hrun : X86_64.stepSeq s (ce ++ [.notReg (x86Temp dst)]) = some s2 := by
            rw [X86_64.stepSeq_append, hrun1, Option.bind_some]; rfl
          refine ⟨s2, hrun, by simp [s2, hval1, evalExpr, evalUnOp],
                  stepSeq_rip_of_straightLine _ s s2 hsl_all hrun,
                  x86Preserves_trans hpres1 (x86Preserves_writeTemp hdst s1 _ _ _)⟩
        | lnot =>
          have hne_sr : x86Temp dst ≠ x86Scratch := x86Temp_ne_scratch hdst
          let s2 : X86_64.State := { X86_64.writeReg s1 x86Scratch 0#64 with rip := s1.rip + 10#64 }
          rcases stepSeq_cmp_to_bool s2 dst hdst (x86Temp dst) x86Scratch .eq with ⟨s3, hrun3, hval3, hpres3⟩
          have hrun : X86_64.stepSeq s (ce ++ [.movImm64 x86Scratch 0#64, .cmpReg (x86Temp dst) x86Scratch,
              .movImm64 (x86Temp dst) 0#64, .movImm64 x86Scratch 1#64, .cmov .e (x86Temp dst) x86Scratch]) = some s3 := by
            rw [X86_64.stepSeq_append, hrun1, Option.bind_some, X86_64.stepSeq_cons,
                X86_64.step_movImm64, Option.bind_some]
            exact hrun3
          have hr2 : X86_64.readReg s2 (x86Temp dst) = evalExpr cfg st e := by
            simp only [s2, readReg_mk, writeReg_regs_other _ _ _ _ hne_sr, hval1]
          have hsc2 : X86_64.readReg s2 x86Scratch = 0#64 := by simp [s2]
          refine ⟨s3, hrun, ?_, stepSeq_rip_of_straightLine _ s s3 hsl_all hrun,
                  x86Preserves_trans hpres1 (x86Preserves_trans (x86Preserves_writeScratch s1 _ _ _) hpres3)⟩
          rw [hval3, hr2, hsc2]; rfl
    · cases hc
  | binary op lhs rhs ihl ihr =>
    simp only [compileExprX86] at hc
    split at hc
    · rename_i hdst1
      have hdst : dst < x86NumTemps := by omega
      cases hl : compileExprX86 dst lhs with
      | none => simp [hl] at hc
      | some cL =>
        cases hr : compileExprX86 (dst + 1) rhs with
        | none => simp [hl, hr] at hc
        | some cR =>
          simp only [hl, hr, Option.some.injEq] at hc
          rw [← hc]
          rcases ihl dst cL hl s hm with ⟨s1, hrunL, hvalL, _, hpresL⟩
          have hm1 : X86StateMatches cfg st s1 := x86StateMatches_of_preserves hm hpresL
          rcases ihr (dst + 1) cR hr s1 hm1 with ⟨s2, hrunR, hvalR, _, hpresR⟩
          have hvalL2 : X86_64.readReg s2 (x86Temp dst) = evalExpr cfg st lhs := by
            rw [hpresR.1 dst (by omega) hdst, hvalL]
          have hpres12 : X86PreservesOutside dst s s2 :=
            x86Preserves_trans hpresL (x86Preserves_mono (by omega) hpresR)
          have hsl_all := compileExprX86_straightLine dst (.binary op lhs rhs) _ (by
            simp only [compileExprX86, hdst1, ↓reduceIte, hl, hr]; rfl)
          have hne_sr : x86Temp dst ≠ x86Scratch := x86Temp_ne_scratch hdst
          have hrunLR : X86_64.stepSeq s (cL ++ cR) = some s2 := by
            rw [X86_64.stepSeq_append, hrunL, Option.bind_some, hrunR]
          cases op with
          | add =>
            let s3 : X86_64.State := { X86_64.writeReg s2 (x86Temp dst) (X86_64.readReg s2 (x86Temp dst) + X86_64.readReg s2 (x86Temp (dst + 1))) with
              rip := s2.rip + 3#64, flags := X86_64.addFlags (X86_64.readReg s2 (x86Temp dst)) (X86_64.readReg s2 (x86Temp (dst + 1))) }
            have hrun : X86_64.stepSeq s (cL ++ cR ++ [.addReg (x86Temp dst) (x86Temp (dst + 1))]) = some s3 := by
              rw [X86_64.stepSeq_append, hrunLR, Option.bind_some]; rfl
            refine ⟨s3, hrun, by simp [s3, hvalL2, hvalR, evalExpr, evalBinOp],
                    stepSeq_rip_of_straightLine _ s s3 hsl_all hrun,
                    x86Preserves_trans hpres12 (x86Preserves_writeTemp hdst s2 _ _ _)⟩
          | sub =>
            let s3 : X86_64.State := { X86_64.writeReg s2 (x86Temp dst) (X86_64.readReg s2 (x86Temp dst) - X86_64.readReg s2 (x86Temp (dst + 1))) with
              rip := s2.rip + 3#64, flags := X86_64.subFlags (X86_64.readReg s2 (x86Temp dst)) (X86_64.readReg s2 (x86Temp (dst + 1))) }
            have hrun : X86_64.stepSeq s (cL ++ cR ++ [.subReg (x86Temp dst) (x86Temp (dst + 1))]) = some s3 := by
              rw [X86_64.stepSeq_append, hrunLR, Option.bind_some]; rfl
            refine ⟨s3, hrun, by simp [s3, hvalL2, hvalR, evalExpr, evalBinOp],
                    stepSeq_rip_of_straightLine _ s s3 hsl_all hrun,
                    x86Preserves_trans hpres12 (x86Preserves_writeTemp hdst s2 _ _ _)⟩
          | mul =>
            let a := X86_64.readReg s2 (x86Temp dst)
            let b := X86_64.readReg s2 (x86Temp (dst + 1))
            let s3 : X86_64.State := { X86_64.writeReg s2 (x86Temp dst) (a * b) with
              rip := s2.rip + 4#64, flags := ⟨s2.flags.zf, (a * b).toInt != a.toInt * b.toInt, s2.flags.sf, (a * b).toInt != a.toInt * b.toInt⟩ }
            have hrun : X86_64.stepSeq s (cL ++ cR ++ [.imulReg (x86Temp dst) (x86Temp (dst + 1))]) = some s3 := by
              rw [X86_64.stepSeq_append, hrunLR, Option.bind_some]; rfl
            refine ⟨s3, hrun, by simp [s3, a, b, hvalL2, hvalR, evalExpr, evalBinOp],
                    stepSeq_rip_of_straightLine _ s s3 hsl_all hrun,
                    x86Preserves_trans hpres12 (x86Preserves_writeTemp hdst s2 _ _ _)⟩
          | and =>
            let s3 : X86_64.State := { X86_64.writeReg s2 (x86Temp dst) (X86_64.readReg s2 (x86Temp dst) &&& X86_64.readReg s2 (x86Temp (dst + 1))) with
              rip := s2.rip + 3#64, flags := X86_64.logicFlags (X86_64.readReg s2 (x86Temp dst) &&& X86_64.readReg s2 (x86Temp (dst + 1))) }
            have hrun : X86_64.stepSeq s (cL ++ cR ++ [.andReg (x86Temp dst) (x86Temp (dst + 1))]) = some s3 := by
              rw [X86_64.stepSeq_append, hrunLR, Option.bind_some]; rfl
            refine ⟨s3, hrun, by simp [s3, hvalL2, hvalR, evalExpr, evalBinOp],
                    stepSeq_rip_of_straightLine _ s s3 hsl_all hrun,
                    x86Preserves_trans hpres12 (x86Preserves_writeTemp hdst s2 _ _ _)⟩
          | or =>
            let s3 : X86_64.State := { X86_64.writeReg s2 (x86Temp dst) (X86_64.readReg s2 (x86Temp dst) ||| X86_64.readReg s2 (x86Temp (dst + 1))) with
              rip := s2.rip + 3#64, flags := X86_64.logicFlags (X86_64.readReg s2 (x86Temp dst) ||| X86_64.readReg s2 (x86Temp (dst + 1))) }
            have hrun : X86_64.stepSeq s (cL ++ cR ++ [.orReg (x86Temp dst) (x86Temp (dst + 1))]) = some s3 := by
              rw [X86_64.stepSeq_append, hrunLR, Option.bind_some]; rfl
            refine ⟨s3, hrun, by simp [s3, hvalL2, hvalR, evalExpr, evalBinOp],
                    stepSeq_rip_of_straightLine _ s s3 hsl_all hrun,
                    x86Preserves_trans hpres12 (x86Preserves_writeTemp hdst s2 _ _ _)⟩
          | xor =>
            let s3 : X86_64.State := { X86_64.writeReg s2 (x86Temp dst) (X86_64.readReg s2 (x86Temp dst) ^^^ X86_64.readReg s2 (x86Temp (dst + 1))) with
              rip := s2.rip + 3#64, flags := X86_64.logicFlags (X86_64.readReg s2 (x86Temp dst) ^^^ X86_64.readReg s2 (x86Temp (dst + 1))) }
            have hrun : X86_64.stepSeq s (cL ++ cR ++ [.xorReg (x86Temp dst) (x86Temp (dst + 1))]) = some s3 := by
              rw [X86_64.stepSeq_append, hrunLR, Option.bind_some]; rfl
            refine ⟨s3, hrun, by simp [s3, hvalL2, hvalR, evalExpr, evalBinOp],
                    stepSeq_rip_of_straightLine _ s s3 hsl_all hrun,
                    x86Preserves_trans hpres12 (x86Preserves_writeTemp hdst s2 _ _ _)⟩
          | shl =>
            let s3 : X86_64.State := { X86_64.writeReg s2 x86Scratch (X86_64.readReg s2 (x86Temp (dst + 1))) with rip := s2.rip + 3#64 }
            let s4 : X86_64.State := { X86_64.writeReg s3 (x86Temp dst) (X86_64.readReg s3 (x86Temp dst) <<< ((X86_64.readReg s3 X86_64.RCX).toNat % 64)) with rip := s3.rip + 3#64 }
            have hrun : X86_64.stepSeq s (cL ++ cR ++ [.movReg x86Scratch (x86Temp (dst + 1)), .shlCl (x86Temp dst)]) = some s4 := by
              rw [X86_64.stepSeq_append, hrunLR, Option.bind_some]; rfl
            have hrcx : X86_64.readReg s3 X86_64.RCX = evalExpr cfg st rhs := by
              change X86_64.readReg s3 x86Scratch = _; simp [s3, hvalR]
            have hr : X86_64.readReg s3 (x86Temp dst) = evalExpr cfg st lhs := by
              simp only [s3, readReg_mk, writeReg_regs_other _ _ _ _ hne_sr, hvalL2]
            refine ⟨s4, hrun, by simp [s4, hrcx, hr, evalExpr, evalBinOp],
                    stepSeq_rip_of_straightLine _ s s4 hsl_all hrun,
                    x86Preserves_trans hpres12 (x86Preserves_trans (x86Preserves_writeScratch s2 _ _ _) (x86Preserves_writeTemp hdst s3 _ _ _))⟩
          | lsr =>
            let s3 : X86_64.State := { X86_64.writeReg s2 x86Scratch (X86_64.readReg s2 (x86Temp (dst + 1))) with rip := s2.rip + 3#64 }
            let s4 : X86_64.State := { X86_64.writeReg s3 (x86Temp dst) (X86_64.readReg s3 (x86Temp dst) >>> ((X86_64.readReg s3 X86_64.RCX).toNat % 64)) with rip := s3.rip + 3#64 }
            have hrun : X86_64.stepSeq s (cL ++ cR ++ [.movReg x86Scratch (x86Temp (dst + 1)), .shrCl (x86Temp dst)]) = some s4 := by
              rw [X86_64.stepSeq_append, hrunLR, Option.bind_some]; rfl
            have hrcx : X86_64.readReg s3 X86_64.RCX = evalExpr cfg st rhs := by
              change X86_64.readReg s3 x86Scratch = _; simp [s3, hvalR]
            have hr : X86_64.readReg s3 (x86Temp dst) = evalExpr cfg st lhs := by
              simp only [s3, readReg_mk, writeReg_regs_other _ _ _ _ hne_sr, hvalL2]
            refine ⟨s4, hrun, by simp [s4, hrcx, hr, evalExpr, evalBinOp],
                    stepSeq_rip_of_straightLine _ s s4 hsl_all hrun,
                    x86Preserves_trans hpres12 (x86Preserves_trans (x86Preserves_writeScratch s2 _ _ _) (x86Preserves_writeTemp hdst s3 _ _ _))⟩
          | eq =>
            rcases stepSeq_cmp_to_bool s2 dst hdst (x86Temp dst) (x86Temp (dst + 1)) .eq with ⟨s3, hrun3, hval3, hpres3⟩
            have hrun : X86_64.stepSeq s (cL ++ cR ++ [.cmpReg (x86Temp dst) (x86Temp (dst + 1)),
                .movImm64 (x86Temp dst) 0#64, .movImm64 x86Scratch 1#64, .cmov .e (x86Temp dst) x86Scratch]) = some s3 := by
              rw [X86_64.stepSeq_append, hrunLR, Option.bind_some]; exact hrun3
            refine ⟨s3, hrun, ?_, stepSeq_rip_of_straightLine _ s s3 hsl_all hrun, x86Preserves_trans hpres12 hpres3⟩
            rw [hval3, hvalL2, hvalR]; rfl
          | ult =>
            rcases stepSeq_cmp_to_bool s2 dst hdst (x86Temp dst) (x86Temp (dst + 1)) .ult with ⟨s3, hrun3, hval3, hpres3⟩
            have hrun : X86_64.stepSeq s (cL ++ cR ++ [.cmpReg (x86Temp dst) (x86Temp (dst + 1)),
                .movImm64 (x86Temp dst) 0#64, .movImm64 x86Scratch 1#64, .cmov .b (x86Temp dst) x86Scratch]) = some s3 := by
              rw [X86_64.stepSeq_append, hrunLR, Option.bind_some]; exact hrun3
            refine ⟨s3, hrun, ?_, stepSeq_rip_of_straightLine _ s s3 hsl_all hrun, x86Preserves_trans hpres12 hpres3⟩
            rw [hval3, hvalL2, hvalR]; rfl
          | slt =>
            rcases stepSeq_cmp_to_bool s2 dst hdst (x86Temp dst) (x86Temp (dst + 1)) .slt with ⟨s3, hrun3, hval3, hpres3⟩
            have hrun : X86_64.stepSeq s (cL ++ cR ++ [.cmpReg (x86Temp dst) (x86Temp (dst + 1)),
                .movImm64 (x86Temp dst) 0#64, .movImm64 x86Scratch 1#64, .cmov .l (x86Temp dst) x86Scratch]) = some s3 := by
              rw [X86_64.stepSeq_append, hrunLR, Option.bind_some]; exact hrun3
            refine ⟨s3, hrun, ?_, stepSeq_rip_of_straightLine _ s s3 hsl_all hrun, x86Preserves_trans hpres12 hpres3⟩
            rw [hval3, hvalL2, hvalR]; rfl
    · cases hc
  | load64 off ih =>
    simp only [compileExprX86] at hc
    split at hc
    · rename_i hdst
      cases hoff : compileExprX86 dst off with
      | none => simp [hoff] at hc
      | some cOff =>
        simp only [hoff, Option.some.injEq] at hc
        rw [← hc]
        rcases ih dst cOff hoff s hm with ⟨s1, hrun1, hval1, _, hpres1⟩
        have hm1 : X86StateMatches cfg st s1 := x86StateMatches_of_preserves hm hpres1
        have hne_base : X86_SLICE_BASE ≠ x86Temp dst := (x86Temp_ne_base hdst).symm
        have hsl_all := compileExprX86_straightLine dst (.load64 off) _ (by
          simp only [compileExprX86, hdst, ↓reduceIte, hoff]; rfl)
        let r := x86Temp dst
        let s2 : X86_64.State := { X86_64.writeReg s1 r (X86_64.readReg s1 r &&& X86_64.readReg s1 X86_SLICE_MASK) with
          rip := s1.rip + 3#64, flags := X86_64.logicFlags (X86_64.readReg s1 r &&& X86_64.readReg s1 X86_SLICE_MASK) }
        let s3 : X86_64.State := { X86_64.writeReg s2 r (X86_64.readReg s2 r + X86_64.readReg s2 X86_SLICE_BASE) with
          rip := s2.rip + 3#64, flags := X86_64.addFlags (X86_64.readReg s2 r) (X86_64.readReg s2 X86_SLICE_BASE) }
        let s4 : X86_64.State := { X86_64.writeReg s3 r (BlazeAarch64.load64 s3.mem (X86_64.readReg s3 r + (0#32 : BitVec 32).signExtend 64)) with
          rip := s3.rip + BitVec.ofNat 64 (X86_64.instByteLen (.load64 r r 0#32)) }
        have hrun : X86_64.stepSeq s (cOff ++ [.andReg r X86_SLICE_MASK, .addReg r X86_SLICE_BASE, .load64 r r 0#32]) = some s4 := by
          rw [X86_64.stepSeq_append, hrun1, Option.bind_some]; rfl
        have hr2 : X86_64.readReg s2 r = evalExpr cfg st off &&& cfg.mask := by
          simp [s2, r, hval1, hm1.mask]
        have hb2 : X86_64.readReg s2 X86_SLICE_BASE = cfg.base := by
          change (X86_64.writeReg s1 (x86Temp dst) _).regs X86_SLICE_BASE = cfg.base
          rw [writeReg_regs_other _ _ _ _ hne_base, hm1.base]
        have hr3 : X86_64.readReg s3 r = sliceAddr cfg (evalExpr cfg st off) := by
          simp only [s3, readReg_mk, writeReg_regs_same, hr2, hb2, sliceAddr]
          exact BitVec.add_comm _ _
        refine ⟨s4, hrun, ?_, stepSeq_rip_of_straightLine _ s s4 hsl_all hrun,
                x86Preserves_trans hpres1
                  (x86Preserves_trans (x86Preserves_writeTemp hdst s1 _ _ _)
                  (x86Preserves_trans (x86Preserves_writeTemp hdst s2 _ _ _)
                    (x86Preserves_writeTemp hdst s3 _ _ _)))⟩
        have hse : (0#32 : BitVec 32).signExtend 64 = 0#64 := rfl
        simp only [s4, r, readReg_mk, writeReg_regs_same, hr3, hse, BitVec.add_zero, evalExpr]
        exact congrArg (fun m => BlazeAarch64.load64 m _) hm1.mem
    · cases hc

/-- **Statement Lowering Correctness (`compileStmtX86_correct`)**:
Executing raw x86-64 machine bytes of `compileStmtX86 stmt` via `X86_64.stepsArch` preserves full
`MiniBlaze.evalStmt` semantics (including `ifElse`, `whileLoop`, `load64`, `store64`) bit-for-bit! -/
theorem compileStmtX86_correct (cfg : SliceConfig) (fuel : Nat) (st st' : ExecState) (stmt : Stmt)
    (insts : List X86_64.Inst)
    (hc : compileStmtX86 stmt = some insts)
    (heval : evalStmt cfg fuel st stmt = some st')
    (s : X86_64.State)
    (hm : X86StateMatches cfg st s)
    (hcode : X86_64.CodeBytesMatch s.code s.rip (X86_64.encodeX86Seq insts)) :
    ∃ steps s',
      X86_64.stepsArch steps s = some s' ∧
      X86StateMatches cfg st' s' ∧
      s'.rip = s.rip + BitVec.ofNat 64 (x86SeqByteLen insts) ∧
      X86_64.readReg s' X86_64.RSP = X86_64.readReg s X86_64.RSP ∧
      s'.code = s.code := by
  induction fuel generalizing st st' stmt insts s with
  | zero => simp [evalStmt] at heval
  | succ k ih =>
    cases stmt with
    | skip =>
      simp only [evalStmt, Option.some.injEq] at heval
      simp only [compileStmtX86, Option.some.injEq] at hc
      subst heval; subst hc
      exact ⟨0, s, rfl, hm, by simp [x86SeqByteLen], rfl, rfl⟩
    | seq s1 s2 =>
      simp only [evalStmt] at heval
      cases h1 : evalStmt cfg k st s1 with
      | none => simp [h1] at heval
      | some st1 =>
        rw [h1] at heval
        simp only [compileStmtX86] at hc
        cases hc1 : compileStmtX86 s1 with
        | none => simp [hc1] at hc
        | some c1 =>
          cases hc2 : compileStmtX86 s2 with
          | none => simp [hc1, hc2] at hc
          | some c2 =>
            simp only [hc1, hc2, Option.some.injEq] at hc
            rw [← hc] at hcode ⊢
            rw [X86_64.encodeX86Seq, List.flatMap_append] at hcode
            rcases codeBytesMatch_append' s.code s.rip (X86_64.encodeX86Seq c1) (X86_64.encodeX86Seq c2) hcode with
              ⟨hcode1, hcode2⟩
            rcases ih st st1 s1 c1 hc1 h1 s hm hcode1 with ⟨n1, s1', hrun1, hm1, hrip1, hsp1, hcd1⟩
            have hcode2' : X86_64.CodeBytesMatch s1'.code s1'.rip (X86_64.encodeX86Seq c2) := by
              rw [hcd1, hrip1, ← encodeX86Seq_length]; exact hcode2
            rcases ih st1 st' s2 c2 hc2 heval s1' hm1 hcode2' with ⟨n2, s2', hrun2, hm2, hrip2, hsp2, hcd2⟩
            refine ⟨n1 + n2, s2', ?_, hm2, ?_, hsp2.trans hsp1, hcd2.trans hcd1⟩
            · rw [stepsArch_add, hrun1, Option.bind_some, hrun2]
            · rw [hrip2, hrip1, x86SeqByteLen_append, BitVec.ofNat_add, BitVec.add_assoc]
    | letBind id rhs =>
      simp only [evalStmt, Option.some.injEq] at heval
      simp only [compileStmtX86] at hc
      split at hc
      · rename_i hid
        cases hce : compileExprX86 0 rhs with
        | none => simp [hce] at hc
        | some ce =>
          simp only [hce, Option.some.injEq] at hc
          rw [← hc] at hcode ⊢
          have hsl : ∀ i ∈ ce ++ [.movReg (x86Local id) (x86Temp 0)], X86_64.isStraightLine i = true := by
            intro i hi
            rcases List.mem_append.mp hi with hi1 | hi2
            · exact compileExprX86_straightLine 0 rhs ce hce i hi1
            · simp only [List.mem_singleton] at hi2; rw [hi2]; rfl
          rcases compileExprX86_correct cfg st 0 rhs ce hce s hm with ⟨s1, hrun1, hval1, _, hpres1⟩
          have hm1 := x86StateMatches_of_preserves hm hpres1
          have hseq : X86_64.stepSeq s (ce ++ [X86_64.Inst.movReg (x86Local id) (x86Temp 0)]) =
              some { X86_64.writeReg s1 (x86Local id) (evalExpr cfg st rhs) with rip := s1.rip + 3#64 } := by
            simp [X86_64.stepSeq_append, hrun1, X86_64.step_movReg, hval1]
          have harch := (X86_64.stepSeq_matches_stepsArch _ s hsl hcode).trans hseq
          refine ⟨(ce ++ [X86_64.Inst.movReg (x86Local id) (x86Temp 0)]).length, _, harch, ?_, ?_, ?_, hpres1.2.2.2.2.2.2⟩
          · rw [← heval]
            refine ⟨?_, ?_, ?_, hm1.mem⟩
            · intro j hj
              by_cases hje : j = id
              · subst hje; simp [Env.update]
              · simp only [readReg_mk, writeReg_regs_other _ _ _ _ (x86Local_ne_local hj hid hje), hm1.locals j hj]
                simp [Env.update, hje]
            · simp only [readReg_mk, writeReg_regs_other _ _ _ _ (x86Local_ne_base hid).symm, hm1.base]
            · simp only [readReg_mk, writeReg_regs_other _ _ _ _ (x86Local_ne_mask hid).symm, hm1.mask]
          · exact stepSeq_rip_of_straightLine _ s _ hsl hseq
          · simp only [readReg_mk, writeReg_regs_other _ _ _ _ (x86Local_ne_rsp hid).symm, hpres1.2.2.1]
      · cases hc
    | assign id rhs =>
      simp only [evalStmt, Option.some.injEq] at heval
      simp only [compileStmtX86] at hc
      split at hc
      · rename_i hid
        cases hce : compileExprX86 0 rhs with
        | none => simp [hce] at hc
        | some ce =>
          simp only [hce, Option.some.injEq] at hc
          rw [← hc] at hcode ⊢
          have hsl : ∀ i ∈ ce ++ [.movReg (x86Local id) (x86Temp 0)], X86_64.isStraightLine i = true := by
            intro i hi
            rcases List.mem_append.mp hi with hi1 | hi2
            · exact compileExprX86_straightLine 0 rhs ce hce i hi1
            · simp only [List.mem_singleton] at hi2; rw [hi2]; rfl
          rcases compileExprX86_correct cfg st 0 rhs ce hce s hm with ⟨s1, hrun1, hval1, _, hpres1⟩
          have hm1 := x86StateMatches_of_preserves hm hpres1
          have hseq : X86_64.stepSeq s (ce ++ [X86_64.Inst.movReg (x86Local id) (x86Temp 0)]) =
              some { X86_64.writeReg s1 (x86Local id) (evalExpr cfg st rhs) with rip := s1.rip + 3#64 } := by
            simp [X86_64.stepSeq_append, hrun1, X86_64.step_movReg, hval1]
          have harch := (X86_64.stepSeq_matches_stepsArch _ s hsl hcode).trans hseq
          refine ⟨(ce ++ [X86_64.Inst.movReg (x86Local id) (x86Temp 0)]).length, _, harch, ?_, ?_, ?_, hpres1.2.2.2.2.2.2⟩
          · rw [← heval]
            refine ⟨?_, ?_, ?_, hm1.mem⟩
            · intro j hj
              by_cases hje : j = id
              · subst hje; simp [Env.update]
              · simp only [readReg_mk, writeReg_regs_other _ _ _ _ (x86Local_ne_local hj hid hje), hm1.locals j hj]
                simp [Env.update, hje]
            · simp only [readReg_mk, writeReg_regs_other _ _ _ _ (x86Local_ne_base hid).symm, hm1.base]
            · simp only [readReg_mk, writeReg_regs_other _ _ _ _ (x86Local_ne_mask hid).symm, hm1.mask]
          · exact stepSeq_rip_of_straightLine _ s _ hsl hseq
          · simp only [readReg_mk, writeReg_regs_other _ _ _ _ (x86Local_ne_rsp hid).symm, hpres1.2.2.1]
      · cases hc
    | store64 off val =>
      simp only [evalStmt, Option.some.injEq] at heval
      simp only [compileStmtX86] at hc
      cases hoff : compileExprX86 0 off with
      | none => simp [hoff] at hc
      | some cOff =>
        cases hval : compileExprX86 1 val with
        | none => simp [hoff, hval] at hc
        | some cVal =>
          simp only [hoff, hval, Option.some.injEq] at hc
          rw [← hc] at hcode ⊢
          let tail : List X86_64.Inst :=
            [.andReg (x86Temp 0) X86_SLICE_MASK,
             .addReg (x86Temp 0) X86_SLICE_BASE,
             .store64 (x86Temp 0) 0#32 (x86Temp 1)]
          have hsl : ∀ i ∈ cOff ++ cVal ++ tail, X86_64.isStraightLine i = true := by
            intro i hi
            rcases List.mem_append.mp hi with hi12 | hi3
            · rcases List.mem_append.mp hi12 with hi1 | hi2
              · exact compileExprX86_straightLine 0 off cOff hoff i hi1
              · exact compileExprX86_straightLine 1 val cVal hval i hi2
            · simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hi3
              rcases hi3 with rfl | rfl | rfl <;> rfl
          rcases compileExprX86_correct cfg st 0 off cOff hoff s hm with ⟨s1, hrun1, hvOff, _, hp1⟩
          have hm1 := x86StateMatches_of_preserves hm hp1
          rcases compileExprX86_correct cfg st 1 val cVal hval s1 hm1 with ⟨s2, hrun2, hvVal, _, hp2⟩
          have hm2 := x86StateMatches_of_preserves hm1 hp2
          have hvOff2 : X86_64.readReg s2 (x86Temp 0) = evalExpr cfg st off :=
            (hp2.1 0 (by omega) (by decide)).trans hvOff
          have hp12 : X86PreservesOutside 0 s s2 := x86Preserves_trans hp1 (x86Preserves_mono (by omega) hp2)
          have hrun12 : X86_64.stepSeq s (cOff ++ cVal) = some s2 := by
            rw [X86_64.stepSeq_append, hrun1, Option.bind_some, hrun2]
          let s3 : X86_64.State :=
            { X86_64.writeReg s2 (x86Temp 0) (X86_64.readReg s2 (x86Temp 0) &&& X86_64.readReg s2 X86_SLICE_MASK) with
              rip := s2.rip + 3#64, flags := X86_64.logicFlags (X86_64.readReg s2 (x86Temp 0) &&& X86_64.readReg s2 X86_SLICE_MASK) }
          let s4 : X86_64.State :=
            { X86_64.writeReg s3 (x86Temp 0) (X86_64.readReg s3 (x86Temp 0) + X86_64.readReg s3 X86_SLICE_BASE) with
              rip := s3.rip + 3#64, flags := X86_64.addFlags (X86_64.readReg s3 (x86Temp 0)) (X86_64.readReg s3 X86_SLICE_BASE) }
          let sEnd : X86_64.State :=
            { s4 with mem := BlazeAarch64.store64 s4.mem (X86_64.readReg s4 (x86Temp 0) + (0#32 : BitVec 32).signExtend 64) (X86_64.readReg s4 (x86Temp 1)),
                      rip := s4.rip + BitVec.ofNat 64 (X86_64.instByteLen (.store64 (x86Temp 0) 0#32 (x86Temp 1))) }
          have hseqRun : X86_64.stepSeq s (cOff ++ cVal ++ tail) = some sEnd := by
            rw [X86_64.stepSeq_append, hrun12, Option.bind_some]; rfl
          have hne01 : x86Temp 1 ≠ x86Temp 0 := x86Temp_ne_temp (by decide) (by decide) (by omega)
          have hne0B : X86_SLICE_BASE ≠ x86Temp 0 := (x86Temp_ne_base (by decide)).symm
          have hne0M : X86_SLICE_MASK ≠ x86Temp 0 := (x86Temp_ne_mask (by decide)).symm
          have hne0R : X86_64.RSP ≠ x86Temp 0 := (x86Temp_ne_rsp (by decide)).symm
          have hr3 : X86_64.readReg s3 (x86Temp 0) = evalExpr cfg st off &&& cfg.mask := by
            simp [s3, hvOff2, hm2.mask]
          have hb3 : X86_64.readReg s3 X86_SLICE_BASE = cfg.base := by
            simp only [s3, readReg_mk, writeReg_regs_other _ _ _ _ hne0B, hm2.base]
          have hr4 : X86_64.readReg s4 (x86Temp 0) = sliceAddr cfg (evalExpr cfg st off) := by
            simp only [s4, readReg_mk, writeReg_regs_same, hr3, hb3, sliceAddr]
            exact BitVec.add_comm _ _
          have hv4 : X86_64.readReg s4 (x86Temp 1) = evalExpr cfg st val := by
            simp only [s4, readReg_mk, writeReg_regs_other _ _ _ _ hne01,
              s3, hvVal]
          have hmEnd : X86StateMatches cfg st' sEnd := by
            rw [← heval]
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro id hid
              have hne : x86Local id ≠ x86Temp 0 := (x86Temp_ne_local (i := 0) (by decide) hid).symm
              simp only [sEnd, s4, s3, readReg_mk, writeReg_regs_other _ _ _ _ hne, hm2.locals id hid]
            · simp only [sEnd, s4, s3, readReg_mk, writeReg_regs_other _ _ _ _ hne0B, hm2.base]
            · simp only [sEnd, s4, s3, readReg_mk, writeReg_regs_other _ _ _ _ hne0M, hm2.mask]
            · have hse : (0#32 : BitVec 32).signExtend 64 = 0#64 := rfl
              simp only [sEnd, hr4, hv4, hse, BitVec.add_zero]
              exact congrArg (fun m => BlazeAarch64.store64 m _ _) hm2.mem
          have hspEnd : X86_64.readReg sEnd X86_64.RSP = X86_64.readReg s X86_64.RSP := by
            simp only [sEnd, s4, s3, readReg_mk, writeReg_regs_other _ _ _ _ hne0R, hp12.2.2.1]
          have harch := (X86_64.stepSeq_matches_stepsArch _ s hsl hcode).trans hseqRun
          exact ⟨(cOff ++ cVal ++ tail).length, sEnd, harch, hmEnd,
                 stepSeq_rip_of_straightLine _ s sEnd hsl hseqRun, hspEnd, hp12.2.2.2.2.2.2⟩
    | ifElse cond t f =>
      simp only [evalStmt] at heval
      simp only [compileStmtX86] at hc
      cases hcc : compileExprX86 0 cond with
      | none => simp [hcc] at hc
      | some cCond =>
        cases hct : compileStmtX86 t with
        | none => simp [hcc, hct] at hc
        | some cT =>
          cases hcf : compileStmtX86 f with
          | none => simp [hcc, hct, hcf] at hc
          | some cF =>
            simp only [hcc, hct, hcf] at hc
            split at hc
            · rename_i hbounds
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
              rcases hbounds with ⟨hbt, hbf⟩
              cases hc
              let lenT := x86SeqByteLen cT
              let lenF := x86SeqByteLen cF
              let pre : List X86_64.Inst := cCond ++ [.movImm64 x86Scratch 0#64, .cmpReg (x86Temp 0) x86Scratch]
              let jccInst : X86_64.Inst := .jcc .e (BitVec.ofNat 32 (lenT + 5))
              let jmpInst : X86_64.Inst := .jmp (BitVec.ofNat 32 lenF)
              have hlistEq :
                  cCond ++ [.movImm64 x86Scratch 0#64, .cmpReg (x86Temp 0) x86Scratch, jccInst] ++
                    cT ++ [jmpInst] ++ cF =
                  pre ++ [jccInst] ++ cT ++ [jmpInst] ++ cF := by
                simp [pre, List.append_assoc]
              rw [hlistEq] at hcode ⊢
              have hslPre : ∀ i ∈ pre, X86_64.isStraightLine i = true := by
                intro i hi
                rcases List.mem_append.mp hi with hi1 | hi2
                · exact compileExprX86_straightLine 0 cond cCond hcc i hi1
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi2
                  rcases hi2 with rfl | rfl <;> rfl
              -- Split CodeBytesMatch across the 5 pieces
              have hflat : X86_64.encodeX86Seq (pre ++ [jccInst] ++ cT ++ [jmpInst] ++ cF) =
                  X86_64.encodeX86Seq pre ++ (X86_64.encodeX86 jccInst ++
                    (X86_64.encodeX86Seq cT ++ (X86_64.encodeX86 jmpInst ++ X86_64.encodeX86Seq cF))) := by
                simp [X86_64.encodeX86Seq, List.flatMap_append, List.append_assoc]
              rw [hflat] at hcode
              rcases codeBytesMatch_append' _ _ _ _ hcode with ⟨hcmPre, hcode1⟩
              rcases codeBytesMatch_append' _ _ _ _ hcode1 with ⟨hcmJcc, hcode2⟩
              rcases codeBytesMatch_append' _ _ _ _ hcode2 with ⟨hcmT, hcode3⟩
              rcases codeBytesMatch_append' _ _ _ _ hcode3 with ⟨hcmJmp, hcmF⟩
              -- Execute `pre`
              rcases compileExprX86_correct cfg st 0 cond cCond hcc s hm with ⟨s1, hrunC, hvalC, _, hpresC⟩
              have hne_sr : x86Temp 0 ≠ x86Scratch := x86Temp_ne_scratch (by decide)
              let s1a : X86_64.State := { X86_64.writeReg s1 x86Scratch 0#64 with rip := s1.rip + 10#64 }
              let sPre : X86_64.State :=
                { s1a with rip := s1a.rip + 3#64, flags := X86_64.subFlags (evalExpr cfg st cond) 0#64 }
              have hr0 : X86_64.readReg s1a (x86Temp 0) = evalExpr cfg st cond := by
                simp only [s1a, readReg_mk, writeReg_regs_other _ _ _ _ hne_sr, hvalC]
              have hsc : X86_64.readReg s1a x86Scratch = 0#64 := by simp [s1a]
              have hseqPre : X86_64.stepSeq s pre = some sPre := by
                rw [show pre = cCond ++ [.movImm64 x86Scratch 0#64, .cmpReg (x86Temp 0) x86Scratch] from rfl,
                    X86_64.stepSeq_append, hrunC, Option.bind_some, X86_64.stepSeq_cons,
                    X86_64.step_movImm64, Option.bind_some]
                change X86_64.stepSeq s1a [.cmpReg (x86Temp 0) x86Scratch] = some sPre
                rw [X86_64.stepSeq_cons, X86_64.step_cmpReg, hr0, hsc, Option.bind_some, X86_64.stepSeq_nil]
              have harchPre : X86_64.stepsArch pre.length s = some sPre :=
                (X86_64.stepSeq_matches_stepsArch pre s hslPre hcmPre).trans hseqPre
              have hripPre : sPre.rip = s.rip + BitVec.ofNat 64 (x86SeqByteLen pre) :=
                stepSeq_rip_of_straightLine pre s sPre hslPre hseqPre
              have hpresPre : X86PreservesOutside 0 s sPre :=
                x86Preserves_trans hpresC (x86Preserves_writeScratch s1 0#64 _ _)
              have hcodePre : sPre.code = s.code := hpresPre.2.2.2.2.2.2
              have hstepJcc : X86_64.stepArch sPre = X86_64.step sPre jccInst := by
                apply stepArch_of_codeBytesMatch
                rw [hcodePre, hripPre, ← encodeX86Seq_length]
                exact hcmJcc
              have hlenJcc : (X86_64.encodeX86 jccInst).length = 6 := rfl
              have hlenJmp : (X86_64.encodeX86 jmpInst).length = 5 := rfl
              have htotLen : x86SeqByteLen (pre ++ [jccInst] ++ cT ++ [jmpInst] ++ cF) =
                  x86SeqByteLen pre + 6 + lenT + 5 + lenF := by
                have h1 : x86SeqByteLen [jccInst] = 6 := rfl
                have h2 : x86SeqByteLen [jmpInst] = 5 := rfl
                rw [x86SeqByteLen_append, x86SeqByteLen_append, x86SeqByteLen_append,
                    x86SeqByteLen_append, h1, h2]
              have hmPre : X86StateMatches cfg st sPre := x86StateMatches_of_preserves hm hpresPre
              split at heval
              · -- Then branch (`cond != 0`, so `ZF = false`, `jcc .e` falls through!)
                rename_i hcondT
                have hzf : sPre.flags.zf = false := by
                  simp only [sPre, x86_sub_zero_zf]
                  simp only [bne_iff_ne, ne_eq] at hcondT
                  exact beq_false_of_ne hcondT
                let sThen0 : X86_64.State := { sPre with rip := sPre.rip + 6#64 }
                have hJccRun : X86_64.stepArch sPre = some sThen0 := by
                  rw [hstepJcc]; simp [jccInst, X86_64.step, X86_64.instByteLen, X86_64.Cond.eval, hzf, sThen0]
                have hripThen0 : sThen0.rip = s.rip + BitVec.ofNat 64 (x86SeqByteLen pre) + 6#64 := by
                  simp [sThen0, hripPre]
                have hcmT' : X86_64.CodeBytesMatch sThen0.code sThen0.rip (X86_64.encodeX86Seq cT) := by
                  rw [show sThen0.code = s.code from hcodePre, hripThen0, ← encodeX86Seq_length]
                  rw [hlenJcc] at hcmT; exact hcmT
                rcases ih st st' t cT hct heval sThen0 (x86StateMatches_with_rip hmPre _) hcmT' with ⟨nT, sT, hrunT, hmT, hripT, hspT, hcdT⟩
                have hstepJmp : X86_64.stepArch sT = X86_64.step sT jmpInst := by
                  apply stepArch_of_codeBytesMatch
                  rw [hcdT, show sThen0.code = s.code from hcodePre, hripT, hripThen0,
                      ← encodeX86Seq_length pre, ← encodeX86Seq_length cT]
                  rw [hlenJcc] at hcmJmp; exact hcmJmp
                let sEnd : X86_64.State := { sT with rip := sT.rip + 5#64 + (BitVec.ofNat 32 lenF).signExtend 64 }
                have hJmpRun : X86_64.stepArch sT = some sEnd := by
                  rw [hstepJmp]; rfl
                refine ⟨pre.length + 1 + nT + 1, sEnd, ?_, x86StateMatches_with_rip hmT _, ?_, hspT.trans hpresPre.2.2.1,
                        hcdT.trans hcodePre⟩
                · rw [stepsArch_add, stepsArch_add, stepsArch_add, harchPre, Option.bind_some,
                      X86_64.stepsArch_succ, hJccRun, Option.bind_some, X86_64.stepsArch_zero,
                      Option.bind_some, hrunT, Option.bind_some,
                      X86_64.stepsArch_succ, hJmpRun, Option.bind_some, X86_64.stepsArch_zero]
                · rw [htotLen]
                  simp only [sEnd, hripT, hripThen0]
                  rw [signExtend_ofNat_lt_2p31 lenF hbf]
                  simp only [BitVec.ofNat_add, BitVec.add_assoc]
                  rfl
              · -- Else branch (`cond == 0`, so `ZF = true`, `jcc .e` jumps over `cT ++ [jmp]`!)
                rename_i hcondF
                have hzf : sPre.flags.zf = true := by
                  simp only [sPre, x86_sub_zero_zf]
                  cases hbe : (evalExpr cfg st cond == 0#64) with
                  | true => rfl
                  | false => exfalso; exact hcondF (by simp [bne, hbe])
                let sElse0 : X86_64.State :=
                  { sPre with rip := sPre.rip + 6#64 + (BitVec.ofNat 32 (lenT + 5)).signExtend 64 }
                have hJccRun : X86_64.stepArch sPre = some sElse0 := by
                  rw [hstepJcc]; simp [jccInst, X86_64.step, X86_64.instByteLen, X86_64.Cond.eval, hzf, sElse0]
                have hripElse0 : sElse0.rip =
                    s.rip + BitVec.ofNat 64 (x86SeqByteLen pre) + 6#64 +
                      BitVec.ofNat 64 lenT + 5#64 := by
                  simp only [sElse0, hripPre]
                  rw [signExtend_ofNat_lt_2p31 (lenT + 5) hbt]
                  simp only [BitVec.ofNat_add, BitVec.add_assoc]
                have hcmF' : X86_64.CodeBytesMatch sElse0.code sElse0.rip (X86_64.encodeX86Seq cF) := by
                  rw [show sElse0.code = s.code from hcodePre, hripElse0,
                      ← encodeX86Seq_length pre, show lenT = (X86_64.encodeX86Seq cT).length from (encodeX86Seq_length cT).symm]
                  rw [hlenJcc, hlenJmp] at hcmF; exact hcmF
                rcases ih st st' f cF hcf heval sElse0 (x86StateMatches_with_rip hmPre _) hcmF' with ⟨nF, sF, hrunF, hmF, hripF, hspF, hcdF⟩
                refine ⟨pre.length + 1 + nF, sF, ?_, hmF, ?_, hspF.trans hpresPre.2.2.1,
                        hcdF.trans hcodePre⟩
                · rw [stepsArch_add, stepsArch_add, harchPre, Option.bind_some,
                      X86_64.stepsArch_succ, hJccRun, Option.bind_some, X86_64.stepsArch_zero,
                      Option.bind_some, hrunF]
                · rw [htotLen]
                  simp only [hripF, hripElse0, BitVec.ofNat_add, BitVec.add_assoc]
                  rfl
            · cases hc
    | whileLoop cond body =>
      simp only [evalStmt] at heval
      simp only [compileStmtX86] at hc
      cases hcc : compileExprX86 0 cond with
      | none => simp [hcc] at hc
      | some cCond =>
        cases hcb : compileStmtX86 body with
        | none => simp [hcc, hcb] at hc
        | some cBody =>
          simp only [hcc, hcb] at hc
          split at hc
          · rename_i hbounds
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
            rcases hbounds with ⟨hbb, hbback⟩
            cases hc
            let lenC := x86SeqByteLen cCond
            let lenB := x86SeqByteLen cBody
            let backDist := lenC + 10 + 3 + 6 + lenB + 5
            let pre : List X86_64.Inst := cCond ++ [.movImm64 x86Scratch 0#64, .cmpReg (x86Temp 0) x86Scratch]
            let jccInst : X86_64.Inst := .jcc .e (BitVec.ofNat 32 (lenB + 5))
            let jmpInst : X86_64.Inst := .jmp (0#32 - BitVec.ofNat 32 backDist)
            have hwhileEq :
                cCond ++ [.movImm64 x86Scratch 0#64, .cmpReg (x86Temp 0) x86Scratch, jccInst] ++
                  cBody ++ [jmpInst] =
                pre ++ [jccInst] ++ cBody ++ [jmpInst] := by
              simp [pre, List.append_assoc]
            have hcWhile : compileStmtX86 (.whileLoop cond body) = some (pre ++ [jccInst] ++ cBody ++ [jmpInst]) := by
              rw [← hwhileEq]
              simp only [compileStmtX86, hcc, hcb, hbb, hbback, decide_true, Bool.and_self, ↓reduceIte]
              rfl
            rw [hwhileEq] at hcode ⊢
            have hslPre : ∀ i ∈ pre, X86_64.isStraightLine i = true := by
              intro i hi
              rcases List.mem_append.mp hi with hi1 | hi2
              · exact compileExprX86_straightLine 0 cond cCond hcc i hi1
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi2
                rcases hi2 with rfl | rfl <;> rfl
            have hflat : X86_64.encodeX86Seq (pre ++ [jccInst] ++ cBody ++ [jmpInst]) =
                X86_64.encodeX86Seq pre ++ (X86_64.encodeX86 jccInst ++
                  (X86_64.encodeX86Seq cBody ++ X86_64.encodeX86 jmpInst)) := by
              simp [X86_64.encodeX86Seq, List.flatMap_append, List.append_assoc]
            have hcodeSplit := hcode
            rw [hflat] at hcodeSplit
            rcases codeBytesMatch_append' _ _ _ _ hcodeSplit with ⟨hcmPre, hcode1⟩
            rcases codeBytesMatch_append' _ _ _ _ hcode1 with ⟨hcmJcc, hcode2⟩
            rcases codeBytesMatch_append' _ _ _ _ hcode2 with ⟨hcmBody, hcmJmp⟩
            have hlenPre : x86SeqByteLen pre = lenC + 10 + 3 := by
              have h2 : x86SeqByteLen [.movImm64 x86Scratch 0#64, .cmpReg (x86Temp 0) x86Scratch] = 13 := rfl
              rw [show pre = cCond ++ [.movImm64 x86Scratch 0#64, .cmpReg (x86Temp 0) x86Scratch] from rfl,
                  x86SeqByteLen_append, h2]
            have hlenJcc : (X86_64.encodeX86 jccInst).length = 6 := rfl
            have htotLen : x86SeqByteLen (pre ++ [jccInst] ++ cBody ++ [jmpInst]) = backDist := by
              have h1 : x86SeqByteLen [jccInst] = 6 := rfl
              have h2 : x86SeqByteLen [jmpInst] = 5 := rfl
              rw [x86SeqByteLen_append, x86SeqByteLen_append, x86SeqByteLen_append, hlenPre, h1, h2]
            -- Evaluate condition
            rcases compileExprX86_correct cfg st 0 cond cCond hcc s hm with ⟨s1, hrunC, hvalC, _, hpresC⟩
            have hne_sr : x86Temp 0 ≠ x86Scratch := x86Temp_ne_scratch (by decide)
            let s1a : X86_64.State := { X86_64.writeReg s1 x86Scratch 0#64 with rip := s1.rip + 10#64 }
            let sPre : X86_64.State :=
              { s1a with rip := s1a.rip + 3#64, flags := X86_64.subFlags (evalExpr cfg st cond) 0#64 }
            have hr0 : X86_64.readReg s1a (x86Temp 0) = evalExpr cfg st cond := by
              simp only [s1a, readReg_mk, writeReg_regs_other _ _ _ _ hne_sr, hvalC]
            have hsc : X86_64.readReg s1a x86Scratch = 0#64 := by simp [s1a]
            have hseqPre : X86_64.stepSeq s pre = some sPre := by
              rw [show pre = cCond ++ [.movImm64 x86Scratch 0#64, .cmpReg (x86Temp 0) x86Scratch] from rfl,
                  X86_64.stepSeq_append, hrunC, Option.bind_some, X86_64.stepSeq_cons,
                  X86_64.step_movImm64, Option.bind_some]
              change X86_64.stepSeq s1a [.cmpReg (x86Temp 0) x86Scratch] = some sPre
              rw [X86_64.stepSeq_cons, X86_64.step_cmpReg, hr0, hsc, Option.bind_some, X86_64.stepSeq_nil]
            have harchPre : X86_64.stepsArch pre.length s = some sPre :=
              (X86_64.stepSeq_matches_stepsArch pre s hslPre hcmPre).trans hseqPre
            have hripPre : sPre.rip = s.rip + BitVec.ofNat 64 (x86SeqByteLen pre) :=
              stepSeq_rip_of_straightLine pre s sPre hslPre hseqPre
            have hpresPre : X86PreservesOutside 0 s sPre :=
              x86Preserves_trans hpresC (x86Preserves_writeScratch s1 0#64 _ _)
            have hcodePre : sPre.code = s.code := hpresPre.2.2.2.2.2.2
            have hmPre : X86StateMatches cfg st sPre := x86StateMatches_of_preserves hm hpresPre
            have hstepJcc : X86_64.stepArch sPre = X86_64.step sPre jccInst := by
              apply stepArch_of_codeBytesMatch
              rw [hcodePre, hripPre, ← encodeX86Seq_length]
              exact hcmJcc
            split at heval
            · -- Loop continues (`cond != 0`)
              rename_i hcondT
              cases hbEval : evalStmt cfg k st body with
              | none => simp [hbEval] at heval
              | some st1 =>
                rw [hbEval] at heval
                have hzf : sPre.flags.zf = false := by
                  simp only [sPre, x86_sub_zero_zf]
                  simp only [bne_iff_ne, ne_eq] at hcondT
                  exact beq_false_of_ne hcondT
                let sBody0 : X86_64.State := { sPre with rip := sPre.rip + 6#64 }
                have hJccRun : X86_64.stepArch sPre = some sBody0 := by
                  rw [hstepJcc]; simp [jccInst, X86_64.step, X86_64.instByteLen, X86_64.Cond.eval, hzf, sBody0]
                have hripBody0 : sBody0.rip = s.rip + BitVec.ofNat 64 (x86SeqByteLen pre) + 6#64 := by
                  simp [sBody0, hripPre]
                have hcmBody' : X86_64.CodeBytesMatch sBody0.code sBody0.rip (X86_64.encodeX86Seq cBody) := by
                  rw [show sBody0.code = s.code from hcodePre, hripBody0, ← encodeX86Seq_length pre]
                  rw [hlenJcc] at hcmBody; exact hcmBody
                rcases ih st st1 body cBody hcb hbEval sBody0 (x86StateMatches_with_rip hmPre _) hcmBody' with
                  ⟨nB, sB, hrunB, hmB, hripB, hspB, hcdB⟩
                have hstepJmp : X86_64.stepArch sB = X86_64.step sB jmpInst := by
                  apply stepArch_of_codeBytesMatch
                  rw [hcdB, show sBody0.code = s.code from hcodePre, hripB, hripBody0,
                      ← encodeX86Seq_length pre, ← encodeX86Seq_length cBody]
                  rw [hlenJcc] at hcmJmp; exact hcmJmp
                let sBack : X86_64.State :=
                  { sB with rip := sB.rip + 5#64 + (0#32 - BitVec.ofNat 32 backDist).signExtend 64 }
                have hJmpRun : X86_64.stepArch sB = some sBack := by
                  rw [hstepJmp]; rfl
                have hripBack : sBack.rip = s.rip := by
                  have hsum : sB.rip + 5#64 = s.rip + BitVec.ofNat 64 backDist := by
                    rw [hripB, hripBody0, hlenPre]
                    simp only [backDist, BitVec.ofNat_add, BitVec.add_assoc]
                    rfl
                  simp only [sBack, hsum]
                  rw [signExtend_neg_ofNat_lt_2p31 backDist hbback]
                  exact bv64_add_sub_self s.rip (BitVec.ofNat 64 backDist)
                have hcmBack : X86_64.CodeBytesMatch sBack.code sBack.rip
                    (X86_64.encodeX86Seq (pre ++ [jccInst] ++ cBody ++ [jmpInst])) := by
                  rw [show sBack.code = s.code from hcdB.trans hcodePre, hripBack]
                  exact hcode
                rcases ih st1 st' (.whileLoop cond body) _ hcWhile heval sBack (x86StateMatches_with_rip hmB _) hcmBack with
                  ⟨nRest, sEnd, hrunRest, hmEnd, hripEnd, hspEnd, hcdEnd⟩
                refine ⟨pre.length + 1 + nB + 1 + nRest, sEnd, ?_, hmEnd, ?_,
                        hspEnd.trans (hspB.trans hpresPre.2.2.1),
                        hcdEnd.trans (hcdB.trans hcodePre)⟩
                · rw [stepsArch_add, stepsArch_add, stepsArch_add, stepsArch_add, harchPre, Option.bind_some,
                      X86_64.stepsArch_succ, hJccRun, Option.bind_some, X86_64.stepsArch_zero,
                      Option.bind_some, hrunB, Option.bind_some,
                      X86_64.stepsArch_succ, hJmpRun, Option.bind_some, X86_64.stepsArch_zero,
                      Option.bind_some, hrunRest]
                · rw [hripEnd, hripBack]
            · -- Loop exits (`cond == 0`)
              rename_i hcondF
              simp only [Option.some.injEq] at heval
              subst heval
              have hzf : sPre.flags.zf = true := by
                simp only [sPre, x86_sub_zero_zf]
                cases hbe : (evalExpr cfg st cond == 0#64) with
                | true => rfl
                | false => exfalso; exact hcondF (by simp [bne, hbe])
              let sExit : X86_64.State :=
                { sPre with rip := sPre.rip + 6#64 + (BitVec.ofNat 32 (lenB + 5)).signExtend 64 }
              have hJccRun : X86_64.stepArch sPre = some sExit := by
                rw [hstepJcc]; simp [jccInst, X86_64.step, X86_64.instByteLen, X86_64.Cond.eval, hzf, sExit]
              refine ⟨pre.length + 1, sExit, ?_, x86StateMatches_with_rip hmPre _, ?_, hpresPre.2.2.1, hcodePre⟩
              · rw [stepsArch_add, harchPre, Option.bind_some,
                    X86_64.stepsArch_succ, hJccRun, Option.bind_some, X86_64.stepsArch_zero]
              · rw [htotLen]
                simp only [sExit, hripPre, hlenPre]
                rw [signExtend_ofNat_lt_2p31 (lenB + 5) hbb]
                simp only [backDist, BitVec.ofNat_add, BitVec.add_assoc]
          · cases hc

private theorem compileLocalInitX86_straightLine (numParams : Nat) :
    ∀ i ∈ compileLocalInitX86 numParams, X86_64.isStraightLine i = true := by
  intro i hi
  simp only [compileLocalInitX86, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> (split <;> rfl)

private theorem step_initOneLocal (s : X86_64.State) (numParams k : Nat) :
    ∃ s', X86_64.step s
      (if k < numParams then .movReg (x86Local k) (x86ArgReg k) else .movImm64 (x86Local k) 0#64) = some s' ∧
      (∀ r : X86_64.Reg, X86_64.readReg s' r =
        if r == x86Local k then (if k < numParams then X86_64.readReg s (x86ArgReg k) else 0#64)
        else X86_64.readReg s r) ∧
      s'.mem = s.mem ∧ s'.code = s.code := by
  by_cases h : k < numParams
  · simp only [h, ↓reduceIte, X86_64.step_movReg]
    exact ⟨_, rfl, fun r => by simp [X86_64.readReg, X86_64.writeReg], rfl, rfl⟩
  · simp only [h, ↓reduceIte, X86_64.step_movImm64]
    exact ⟨_, rfl, fun r => by simp [X86_64.readReg, X86_64.writeReg], rfl, rfl⟩

private theorem compileLocalInitX86_correct (cfg : SliceConfig) (numParams : Nat)
    (args : List (BitVec 64)) (hargsLen : args.length ≤ numParams) (s0 : X86_64.State)
    (hargs0 : ∀ i, i < numParams → i < x86NumArgs → X86_64.readReg s0 (x86ArgReg i) = args.getD i 0#64)
    (hbase0 : X86_64.readReg s0 X86_SLICE_BASE = cfg.base)
    (hmask0 : X86_64.readReg s0 X86_SLICE_MASK = cfg.mask) :
    ∃ s1, X86_64.stepSeq s0 (compileLocalInitX86 numParams) = some s1 ∧
      X86StateMatches cfg ⟨initialEnv args, s0.mem⟩ s1 ∧
      s1.rip = s0.rip + BitVec.ofNat 64 (x86SeqByteLen (compileLocalInitX86 numParams)) ∧
      X86_64.readReg s1 X86_64.RSP = X86_64.readReg s0 X86_64.RSP ∧
      s1.code = s0.code := by
  have hval : ∀ i, i < x86NumLocals →
      (if i < numParams then X86_64.readReg s0 (x86ArgReg i) else 0#64) = initialEnv args i := by
    intro i hi
    unfold initialEnv
    by_cases hlt : i < numParams
    · simp only [hlt, ↓reduceIte]; exact hargs0 i hlt hi
    · simp only [hlt, ↓reduceIte]
      have hge : args.length ≤ i := by omega
      simp [List.getD, List.getElem?_eq_none hge]
  rcases step_initOneLocal s0 numParams 0 with ⟨s1, hs1, hr1, hm1, hc1⟩
  rcases step_initOneLocal s1 numParams 1 with ⟨s2, hs2, hr2, hm2, hc2⟩
  rcases step_initOneLocal s2 numParams 2 with ⟨s3, hs3, hr3, hm3, hc3⟩
  rcases step_initOneLocal s3 numParams 3 with ⟨s4, hs4, hr4, hm4, hc4⟩
  rcases step_initOneLocal s4 numParams 4 with ⟨s5, hs5, hr5, hm5, hc5⟩
  rcases step_initOneLocal s5 numParams 5 with ⟨s6, hs6, hr6, hm6, hc6⟩
  have hrun : X86_64.stepSeq s0 (compileLocalInitX86 numParams) = some s6 := by
    simp [compileLocalInitX86, hs1, hs2, hs3, hs4, hs5, hs6]
  have harg1 : X86_64.readReg s1 (x86ArgReg 1) = X86_64.readReg s0 (x86ArgReg 1) := by
    simp only [hr1, show (x86ArgReg 1 == x86Local 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have harg2 : X86_64.readReg s2 (x86ArgReg 2) = X86_64.readReg s0 (x86ArgReg 2) := by
    simp only [hr2, show (x86ArgReg 2 == x86Local 1) = false by decide,
               hr1, show (x86ArgReg 2 == x86Local 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have harg3 : X86_64.readReg s3 (x86ArgReg 3) = X86_64.readReg s0 (x86ArgReg 3) := by
    simp only [hr3, show (x86ArgReg 3 == x86Local 2) = false by decide,
               hr2, show (x86ArgReg 3 == x86Local 1) = false by decide,
               hr1, show (x86ArgReg 3 == x86Local 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have harg4 : X86_64.readReg s4 (x86ArgReg 4) = X86_64.readReg s0 (x86ArgReg 4) := by
    simp only [hr4, show (x86ArgReg 4 == x86Local 3) = false by decide,
               hr3, show (x86ArgReg 4 == x86Local 2) = false by decide,
               hr2, show (x86ArgReg 4 == x86Local 1) = false by decide,
               hr1, show (x86ArgReg 4 == x86Local 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have harg5 : X86_64.readReg s5 (x86ArgReg 5) = X86_64.readReg s0 (x86ArgReg 5) := by
    simp only [hr5, show (x86ArgReg 5 == x86Local 4) = false by decide,
               hr4, show (x86ArgReg 5 == x86Local 3) = false by decide,
               hr3, show (x86ArgReg 5 == x86Local 2) = false by decide,
               hr2, show (x86ArgReg 5 == x86Local 1) = false by decide,
               hr1, show (x86ArgReg 5 == x86Local 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  have hpresNonLoc : ∀ r : X86_64.Reg,
      (∀ k, k < x86NumLocals → r ≠ x86Local k) → X86_64.readReg s6 r = X86_64.readReg s0 r := by
    intro r hne
    simp only [hr6, beq_false_of_ne (hne 5 (by decide)),
               hr5, beq_false_of_ne (hne 4 (by decide)),
               hr4, beq_false_of_ne (hne 3 (by decide)),
               hr3, beq_false_of_ne (hne 2 (by decide)),
               hr2, beq_false_of_ne (hne 1 (by decide)),
               hr1, beq_false_of_ne (hne 0 (by decide)), Bool.false_eq_true, ↓reduceIte]
  refine ⟨s6, hrun, ⟨?_, ?_, ?_, hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))⟩,
          stepSeq_rip_of_straightLine _ s0 s6 (compileLocalInitX86_straightLine numParams) hrun,
          hpresNonLoc X86_64.RSP (fun k hk => (x86Local_ne_rsp hk).symm),
          hc6.trans (hc5.trans (hc4.trans (hc3.trans (hc2.trans hc1))))⟩
  · intro id hid
    have h6 : (id : Nat) < 6 := hid
    have hic : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 ∨ id = 4 ∨ id = 5 := by
      unfold VarId at *; omega
    rcases hic with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [hr6, show (x86Local 0 == x86Local 5) = false by decide,
                 hr5, show (x86Local 0 == x86Local 4) = false by decide,
                 hr4, show (x86Local 0 == x86Local 3) = false by decide,
                 hr3, show (x86Local 0 == x86Local 2) = false by decide,
                 hr2, show (x86Local 0 == x86Local 1) = false by decide,
                 hr1, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact hval 0 (by decide)
    · simp only [hr6, show (x86Local 1 == x86Local 5) = false by decide,
                 hr5, show (x86Local 1 == x86Local 4) = false by decide,
                 hr4, show (x86Local 1 == x86Local 3) = false by decide,
                 hr3, show (x86Local 1 == x86Local 2) = false by decide,
                 hr2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, harg1]
      exact hval 1 (by decide)
    · simp only [hr6, show (x86Local 2 == x86Local 5) = false by decide,
                 hr5, show (x86Local 2 == x86Local 4) = false by decide,
                 hr4, show (x86Local 2 == x86Local 3) = false by decide,
                 hr3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, harg2]
      exact hval 2 (by decide)
    · simp only [hr6, show (x86Local 3 == x86Local 5) = false by decide,
                 hr5, show (x86Local 3 == x86Local 4) = false by decide,
                 hr4, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, harg3]
      exact hval 3 (by decide)
    · simp only [hr6, show (x86Local 4 == x86Local 5) = false by decide,
                 hr5, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, harg4]
      exact hval 4 (by decide)
    · simp only [hr6, beq_self_eq_true, ↓reduceIte, harg5]
      exact hval 5 (by decide)
  · rw [hpresNonLoc X86_SLICE_BASE (fun k hk => (x86Local_ne_base hk).symm), hbase0]
  · rw [hpresNonLoc X86_SLICE_MASK (fun k hk => (x86Local_ne_mask hk).symm), hmask0]

/--
**Master x86-64 Backend Soundness Theorem (`miniBlaze_x86_64_sound`)**:
For EVERY `MiniBlaze.Program` `p`, if `compileToX86Bytes p = some codeBytes` and
`evalProg cfg fuel mem0 args p = some (retVal, memEnd)`, then executing the raw x86-64 machine
bytes `codeBytes` via architectural fetch-decode-execute (`X86_64.stepsArch`) from System V AMD64
entry state `s0` computes the **EXACT** return value `retVal` in `RAX` and the **EXACT** final
memory `memEnd`, and cleanly executes `RET` (`RSP += 8`, `RIP = load64 memEnd RSP`)!
-/
theorem miniBlaze_x86_64_sound
    (cfg : SliceConfig) (fuel : Nat) (mem0 : BlazeAarch64.Mem)
    (args : List (BitVec 64)) (p : Program) (codeBytes : List (BitVec 8))
    (retVal : BitVec 64) (memEnd : BlazeAarch64.Mem)
    (hc : compileToX86Bytes p = some codeBytes)
    (heval : evalProg cfg fuel mem0 args p = some (retVal, memEnd))
    (hargsLen : args.length ≤ p.entry.numParams)
    (s0 : X86_64.State)
    (hcode0 : X86_64.CodeBytesMatch s0.code s0.rip codeBytes)
    (hargs0 : ∀ i, i < p.entry.numParams → i < x86NumArgs →
      X86_64.readReg s0 (x86ArgReg i) = args.getD i 0#64)
    (hbase0 : X86_64.readReg s0 X86_SLICE_BASE = cfg.base)
    (hmask0 : X86_64.readReg s0 X86_SLICE_MASK = cfg.mask)
    (hmem0 : s0.mem = mem0) :
    ∃ steps sEnd,
      X86_64.stepsArch steps s0 = some sEnd ∧
      X86_64.readReg sEnd X86_64.RAX = retVal ∧
      sEnd.mem = memEnd ∧
      sEnd.rip = BlazeAarch64.load64 memEnd (X86_64.readReg s0 X86_64.RSP) ∧
      X86_64.readReg sEnd X86_64.RSP = X86_64.readReg s0 X86_64.RSP + 8#64 := by
  simp only [compileToX86Bytes, Option.map_eq_some_iff] at hc
  rcases hc with ⟨insts, hprog, rfl⟩
  simp only [compileProgX86] at hprog
  split at hprog
  · cases hcb : compileStmtX86 p.entry.body with
    | none => simp [hcb] at hprog
    | some cBody =>
      cases hcr : compileExprX86 0 p.entry.retExpr with
      | none => simp [hcb, hcr] at hprog
      | some cRet =>
        simp only [hcb, hcr, Option.some.injEq] at hprog
        rw [← hprog] at hcode0
        simp only [evalProg, evalFunc] at heval
        cases hbodyEval : evalStmt cfg fuel ⟨initialEnv args, mem0⟩ p.entry.body with
        | none => simp [hbodyEval] at heval
        | some st1 =>
          rw [hbodyEval] at heval
          simp only [Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨hretEq, hmemEq⟩
          let cInit := compileLocalInitX86 p.entry.numParams
          have hflat : X86_64.encodeX86Seq (cInit ++ cBody ++ cRet ++ [.ret]) =
              X86_64.encodeX86Seq cInit ++ (X86_64.encodeX86Seq cBody ++
                (X86_64.encodeX86Seq cRet ++ X86_64.encodeX86 .ret)) := by
            simp [X86_64.encodeX86Seq, List.flatMap_append, List.append_assoc]
          rw [hflat] at hcode0
          rcases codeBytesMatch_append' _ _ _ _ hcode0 with ⟨hcmInit, hcode1⟩
          rcases codeBytesMatch_append' _ _ _ _ hcode1 with ⟨hcmBody, hcode2⟩
          rcases codeBytesMatch_append' _ _ _ _ hcode2 with ⟨hcmRet, hcmEpi⟩
          -- 1. Prologue
          rcases compileLocalInitX86_correct cfg p.entry.numParams args hargsLen s0 hargs0 hbase0 hmask0 with
            ⟨s1, hseqInit, hm1, hrip1, hsp1, hcd1⟩
          have harchInit : X86_64.stepsArch cInit.length s0 = some s1 :=
            (X86_64.stepSeq_matches_stepsArch cInit s0 (compileLocalInitX86_straightLine _) hcmInit).trans hseqInit
          have hm1' : X86StateMatches cfg ⟨initialEnv args, mem0⟩ s1 := by
            rw [← hmem0]; exact hm1
          -- 2. Body
          have hcmBody' : X86_64.CodeBytesMatch s1.code s1.rip (X86_64.encodeX86Seq cBody) := by
            rw [hcd1, hrip1, ← encodeX86Seq_length]; exact hcmBody
          rcases compileStmtX86_correct cfg fuel ⟨initialEnv args, mem0⟩ st1 p.entry.body cBody hcb hbodyEval
            s1 hm1' hcmBody' with ⟨nBody, s2, harchBody, hm2, hrip2, hsp2, hcd2⟩
          -- 3. Return expr into RAX (`x86Temp 0`)
          have hcmRet' : X86_64.CodeBytesMatch s2.code s2.rip (X86_64.encodeX86Seq cRet) := by
            rw [hcd2, hcd1, hrip2, hrip1, ← encodeX86Seq_length cInit, ← encodeX86Seq_length cBody]
            exact hcmRet
          rcases compileExprX86_correct cfg st1 0 p.entry.retExpr cRet hcr s2 hm2 with
            ⟨s3, hseqRet, hvalRet, hrip3, hpres3⟩
          have harchRet : X86_64.stepsArch cRet.length s2 = some s3 :=
            (X86_64.stepSeq_matches_stepsArch cRet s2
              (compileExprX86_straightLine 0 p.entry.retExpr cRet hcr) hcmRet').trans hseqRet
          -- 4. Epilogue `RET`
          have hstepRet : X86_64.stepArch s3 = X86_64.step s3 .ret := by
            apply stepArch_of_codeBytesMatch
            rw [hpres3.2.2.2.2.2.2, hcd2, hcd1, hrip3, hrip2, hrip1,
                ← encodeX86Seq_length cInit, ← encodeX86Seq_length cBody, ← encodeX86Seq_length cRet]
            exact hcmEpi
          let sEnd : X86_64.State :=
            { X86_64.writeReg s3 X86_64.RSP (X86_64.readReg s3 X86_64.RSP + 8#64) with
              rip := BlazeAarch64.load64 s3.mem (X86_64.readReg s3 X86_64.RSP) }
          have hEpiRun : X86_64.stepArch s3 = some sEnd := by
            rw [hstepRet]; rfl
          have hsp3 : X86_64.readReg s3 X86_64.RSP = X86_64.readReg s0 X86_64.RSP :=
            hpres3.2.2.1.trans (hsp2.trans hsp1)
          have hmem3 : s3.mem = memEnd := hpres3.2.2.2.2.2.1.trans (hm2.mem.trans hmemEq)
          refine ⟨cInit.length + nBody + cRet.length + 1, sEnd, ?_, ?_, hmem3, ?_, ?_⟩
          · rw [stepsArch_add, stepsArch_add, stepsArch_add, harchInit, Option.bind_some,
                harchBody, Option.bind_some, harchRet, Option.bind_some,
                X86_64.stepsArch_succ, hEpiRun, Option.bind_some, X86_64.stepsArch_zero]
          · simp only [sEnd, readReg_mk]
            rw [writeReg_regs_other s3 X86_64.RSP X86_64.RAX _ (by decide)]
            exact hvalRet.trans hretEq
          · simp only [sEnd, hmem3, hsp3]
          · simp only [sEnd, readReg_mk, writeReg_regs_same, hsp3]
  · cases hprog

/-! #### Verified `ELF64_x86_64` (`e_machine = 62`) & Minimal Windows `PE32+` Executable Emitters -/

/-- Convert `List (BitVec 8)` (from `X86_64.encodeX86Seq`) to `List UInt8` (for `BinFormat`). -/
def bv8ToU8 (bs : List (BitVec 8)) : List UInt8 := bs.map UInt8.ofBitVec

/-- Convert `List UInt8` back to `List (BitVec 8)`. -/
def u8ToBv8 (bs : List UInt8) : List (BitVec 8) := bs.map UInt8.toBitVec

theorem u8ToBv8_bv8ToU8 (bs : List (BitVec 8)) : u8ToBv8 (bv8ToU8 bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [u8ToBv8, bv8ToU8, List.map_cons]
    exact congrArg (b :: ·) ih

/-- System V ABI ELF64 machine constant for AMD64 / x86-64 (`EM_X86_64 = 62`). -/
def EM_X86_64 : UInt16 := 62

/-- Emit the 64-byte `Elf64_Ehdr` for an x86-64 (`EM_X86_64 = 62`) static executable. -/
def emitElf64X86_64Ehdr (entryVaddr : UInt64) : List UInt8 :=
  [ 0x7F, 0x45, 0x4C, 0x46, ELFCLASS64, ELFDATA2LSB, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0 ] ++
  u16LE ET_EXEC ++
  u16LE EM_X86_64 ++
  u32LE 1 ++
  u64LE entryVaddr ++
  u64LE 64 ++
  u64LE 0 ++
  u32LE 0 ++
  u16LE 64 ++
  u16LE 56 ++
  u16LE 1 ++
  u16LE 0 ++
  u16LE 0 ++
  u16LE 0

/-- Pure computable x86-64 Linux ELF64 executable emitter (`Ehdr` + `Phdr` + raw `.text` bytes). -/
def emitElf64X86_64 (entryOffset : UInt32) (codeBytes : List UInt8) : List UInt8 :=
  let totalBytes : UInt64 := UInt64.ofNat (elf64TextOffset + codeBytes.length)
  let entryVaddr : UInt64 := elf64LoadVaddr + UInt64.ofNat elf64TextOffset + entryOffset.toUInt64
  emitElf64X86_64Ehdr entryVaddr ++ emitElf64Phdr totalBytes ++ codeBytes

/-- Validated `ELF64_x86_64` header predicate (`\x7fELF`, 64-bit LSB, `ET_EXEC`, `EM_X86_64 = 62`,
exact `e_entry`, `PT_LOAD` RX, exact `p_filesz`, exact total size). -/
def Elf64X86_64HeaderValid (bytes : List UInt8) (entryOffset : UInt32) (codeLen : Nat) : Prop :=
  bytes.take 4 = [0x7F, 0x45, 0x4C, 0x46] ∧
  bytes[4]? = some ELFCLASS64 ∧
  bytes[5]? = some ELFDATA2LSB ∧
  readU16At bytes 16 = some ET_EXEC ∧
  readU16At bytes 18 = some EM_X86_64 ∧
  readU64At bytes 24 = some (elf64LoadVaddr + UInt64.ofNat elf64TextOffset + entryOffset.toUInt64) ∧
  readU32At bytes 64 = some PT_LOAD ∧
  readU32At bytes 68 = some PF_RX ∧
  readU64At bytes 96 = some (UInt64.ofNat (elf64TextOffset + codeLen)) ∧
  bytes.length = elf64TextOffset + codeLen

/-- Validate an `ELF64_x86_64` executable header and extract raw `.text` machine bytes. -/
def decodeElf64X86_64Text (bytes : List UInt8) : Option (List UInt8) :=
  if bytes.take 4 == [0x7F, 0x45, 0x4C, 0x46] &&
     bytes[4]? == some ELFCLASS64 &&
     bytes[5]? == some ELFDATA2LSB &&
     readU16At bytes 16 == some ET_EXEC &&
     readU16At bytes 18 == some EM_X86_64 &&
     readU32At bytes 64 == some PT_LOAD &&
     readU32At bytes 68 == some PF_RX &&
     elf64TextOffset ≤ bytes.length then
    some (bytes.drop elf64TextOffset)
  else none

private theorem emitElf64X86_64Ehdr_length (e : UInt64) : (emitElf64X86_64Ehdr e).length = 64 := rfl
private theorem emitElf64Phdr_length' (t : UInt64) : (emitElf64Phdr t).length = 56 := rfl

theorem emitElf64X86_64_header_valid (entryOffset : UInt32) (codeBytes : List UInt8) :
    Elf64X86_64HeaderValid (emitElf64X86_64 entryOffset codeBytes) entryOffset codeBytes.length := by
  unfold Elf64X86_64HeaderValid emitElf64X86_64
  dsimp only
  generalize elf64LoadVaddr + UInt64.ofNat elf64TextOffset + entryOffset.toUInt64 = entryVaddr
  generalize UInt64.ofNat (elf64TextOffset + codeBytes.length) = totalBytes
  have hhdrLen : (emitElf64X86_64Ehdr entryVaddr ++ emitElf64Phdr totalBytes).length = elf64TextOffset := by
    simp [emitElf64X86_64Ehdr_length, emitElf64Phdr_length', elf64TextOffset, elf64EhdrSize, elf64PhdrSize]
  have hget_ehdr : ∀ i, i < 64 →
      (emitElf64X86_64Ehdr entryVaddr ++ emitElf64Phdr totalBytes ++ codeBytes)[i]? =
      (emitElf64X86_64Ehdr entryVaddr)[i]? := by
    intro i hi
    rw [List.append_assoc, List.getElem?_append_left (by rw [emitElf64X86_64Ehdr_length]; exact hi)]
  have hget_phdr : ∀ j, j < 56 →
      (emitElf64X86_64Ehdr entryVaddr ++ emitElf64Phdr totalBytes ++ codeBytes)[64 + j]? =
      (emitElf64Phdr totalBytes)[j]? := by
    intro j hj
    rw [List.append_assoc,
        List.getElem?_append_right (by rw [emitElf64X86_64Ehdr_length]; omega),
        emitElf64X86_64Ehdr_length, show 64 + j - 64 = j by omega,
        List.getElem?_append_left (by rw [emitElf64Phdr_length']; exact hj)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [List.length_append, hhdrLen]⟩
  · rw [List.append_assoc, List.take_append_of_le_length (by rw [emitElf64X86_64Ehdr_length]; omega)]; rfl
  · rw [hget_ehdr 4 (by omega)]; rfl
  · rw [hget_ehdr 5 (by omega)]; rfl
  · simp only [readU16At, hget_ehdr 16 (by omega), hget_ehdr 17 (by omega)]; rfl
  · simp only [readU16At, hget_ehdr 18 (by omega), hget_ehdr 19 (by omega)]; rfl
  · simp only [readU64At,
      hget_ehdr 24 (by omega), hget_ehdr 25 (by omega), hget_ehdr 26 (by omega), hget_ehdr 27 (by omega),
      hget_ehdr 28 (by omega), hget_ehdr 29 (by omega), hget_ehdr 30 (by omega), hget_ehdr 31 (by omega)]
    simp only [emitElf64X86_64Ehdr, u16LE, u32LE, u64LE,
      List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
    exact congrArg some (readU64LE_u64LE entryVaddr)
  · simp only [readU32At,
      hget_phdr 0 (by omega), hget_phdr 1 (by omega), hget_phdr 2 (by omega), hget_phdr 3 (by omega)]; rfl
  · simp only [readU32At,
      hget_phdr 4 (by omega), hget_phdr 5 (by omega), hget_phdr 6 (by omega), hget_phdr 7 (by omega)]; rfl
  · simp only [readU64At,
      hget_phdr 32 (by omega), hget_phdr 33 (by omega), hget_phdr 34 (by omega), hget_phdr 35 (by omega),
      hget_phdr 36 (by omega), hget_phdr 37 (by omega), hget_phdr 38 (by omega), hget_phdr 39 (by omega)]
    simp only [emitElf64Phdr, u32LE, u64LE,
      List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
    exact congrArg some (readU64LE_u64LE totalBytes)

theorem emitElf64X86_64_decodes_exact_code (entryOffset : UInt32) (codeBytes : List UInt8) :
    decodeElf64X86_64Text (emitElf64X86_64 entryOffset codeBytes) = some codeBytes := by
  rcases emitElf64X86_64_header_valid entryOffset codeBytes with
    ⟨hmag, hcls, hdata, htype, hmach, _, hpt, hpf, _, hlen⟩
  unfold decodeElf64X86_64Text
  have hcond :
      ((emitElf64X86_64 entryOffset codeBytes).take 4 == [0x7F, 0x45, 0x4C, 0x46] &&
       (emitElf64X86_64 entryOffset codeBytes)[4]? == some ELFCLASS64 &&
       (emitElf64X86_64 entryOffset codeBytes)[5]? == some ELFDATA2LSB &&
       readU16At (emitElf64X86_64 entryOffset codeBytes) 16 == some ET_EXEC &&
       readU16At (emitElf64X86_64 entryOffset codeBytes) 18 == some EM_X86_64 &&
       readU32At (emitElf64X86_64 entryOffset codeBytes) 64 == some PT_LOAD &&
       readU32At (emitElf64X86_64 entryOffset codeBytes) 68 == some PF_RX &&
       decide (elf64TextOffset ≤ (emitElf64X86_64 entryOffset codeBytes).length)) = true := by
    simp only [hmag, hcls, hdata, htype, hmach, hpt, hpf, hlen, beq_self_eq_true, Bool.true_and,
      decide_eq_true_eq]
    omega
  simp only [hcond, ↓reduceIte]
  unfold emitElf64X86_64; dsimp only
  have hhdrLen : (emitElf64X86_64Ehdr (elf64LoadVaddr + UInt64.ofNat elf64TextOffset + entryOffset.toUInt64) ++
      emitElf64Phdr (UInt64.ofNat (elf64TextOffset + codeBytes.length))).length = elf64TextOffset := by
    simp [emitElf64X86_64Ehdr_length, emitElf64Phdr_length', elf64TextOffset, elf64EhdrSize, elf64PhdrSize]
  rw [List.drop_append, hhdrLen, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by rw [hhdrLen]; exact Nat.le_refl _), List.nil_append]

/-! #### Minimal Windows x64 `PE32+` Executable Header Emitter (`emitPe32PlusX86_64`) -/

def IMAGE_FILE_MACHINE_AMD64 : UInt16 := 0x8664
def PE32PLUS_OPT_MAGIC       : UInt16 := 0x020B
def PE32PLUS_OPT_SIZE        : UInt16 := 240
def PE32PLUS_TEXT_OFFSET     : Nat    := 64 + 4 + 20 + 240 + 40  -- 368 bytes

/-- Emit the minimal 368-byte Windows x64 `PE32+` executable header:
64-byte DOS stub (`"MZ"`, `e_lfanew = 64`) + 4-byte `"PE\0\0"` + 20-byte COFF header (`0x8664`) +
240-byte `PE32+` Optional Header (`0x020B`) + 40-byte `.text` Section Header (`PointerToRawData = 368`). -/
def emitPe32PlusHeader (codeLen : Nat) : List UInt8 :=
  let codeSz32 : UInt32 := UInt32.ofNat codeLen
  let imgSz32  : UInt32 := UInt32.ofNat (0x1000 + codeLen)
  -- 64-byte DOS Header: "MZ" + 58 zero bytes + e_lfanew = 0x40 (64)
  let dosHdr : List UInt8 := [0x4D, 0x5A] ++ List.replicate 58 0 ++ u32LE 64
  -- 4-byte PE signature: "PE\0\0"
  let peSig : List UInt8 := [0x50, 0x45, 0x00, 0x00]
  -- 20-byte COFF File Header (offset 68..87)
  let coffHdr : List UInt8 :=
    u16LE IMAGE_FILE_MACHINE_AMD64 ++  -- 68..69: Machine = AMD64 (0x8664)
    u16LE 1 ++                         -- 70..71: NumberOfSections = 1
    u32LE 0 ++                         -- 72..75: TimeDateStamp = 0 (deterministic!)
    u32LE 0 ++                         -- 76..79: PointerToSymbolTable = 0
    u32LE 0 ++                         -- 80..83: NumberOfSymbols = 0
    u16LE PE32PLUS_OPT_SIZE ++         -- 84..85: SizeOfOptionalHeader = 240
    u16LE 0x0022                       -- 86..87: EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE
  -- 240-byte PE32+ Optional Header (offset 88..327)
  let optHdr : List UInt8 :=
    u16LE PE32PLUS_OPT_MAGIC ++        -- 88..89: Magic = PE32+ (0x020B)
    [0, 0] ++                          -- 90..91: MajorLinkerVersion, MinorLinkerVersion
    u32LE codeSz32 ++                  -- 92..95: SizeOfCode
    u32LE 0 ++                         -- 96..99: SizeOfInitializedData
    u32LE 0 ++                         -- 100..103: SizeOfUninitializedData
    u32LE 0x1000 ++                    -- 104..107: AddressOfEntryPoint
    u32LE 0x1000 ++                    -- 108..111: BaseOfCode
    u64LE 0x140000000 ++               -- 112..119: ImageBase (standard x64)
    u32LE 0x1000 ++                    -- 120..123: SectionAlignment
    u32LE 0x200 ++                     -- 124..127: FileAlignment
    u16LE 6 ++ u16LE 0 ++              -- 128..131: OSVersion 6.0
    u16LE 0 ++ u16LE 0 ++              -- 132..135: ImageVersion 0.0
    u16LE 6 ++ u16LE 0 ++              -- 136..139: SubsystemVersion 6.0
    u32LE 0 ++                         -- 140..143: Win32VersionValue
    u32LE imgSz32 ++                   -- 144..147: SizeOfImage
    u32LE (UInt32.ofNat PE32PLUS_TEXT_OFFSET) ++ -- 148..151: SizeOfHeaders = 368
    u32LE 0 ++                         -- 152..155: CheckSum
    u16LE 3 ++                         -- 156..157: Subsystem = WINDOWS_CUI
    u16LE 0x0160 ++                    -- 158..159: HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT
    u64LE 0x100000 ++ u64LE 0x1000 ++  -- 160..175: StackReserve / StackCommit
    u64LE 0x100000 ++ u64LE 0x1000 ++  -- 176..191: HeapReserve / HeapCommit
    u32LE 0 ++                         -- 192..195: LoaderFlags
    u32LE 16 ++                        -- 196..199: NumberOfRvaAndSizes = 16
    List.replicate 128 0               -- 200..327: 16 × 8-byte zero data directories
  -- 40-byte `.text` Section Header (offset 328..367)
  let textSect : List UInt8 :=
    [0x2E, 0x74, 0x65, 0x78, 0x74, 0x00, 0x00, 0x00] ++ -- ".text\0\0\0"
    u32LE codeSz32 ++                                   -- VirtualSize
    u32LE 0x1000 ++                                     -- VirtualAddress
    u32LE codeSz32 ++                                   -- SizeOfRawData
    u32LE (UInt32.ofNat PE32PLUS_TEXT_OFFSET) ++        -- PointerToRawData = 368
    u32LE 0 ++ u32LE 0 ++ u16LE 0 ++ u16LE 0 ++         -- Relocs / Linenumbers
    u32LE 0x60000020                                    -- CNT_CODE | MEM_EXECUTE | MEM_READ
  dosHdr ++ peSig ++ coffHdr ++ optHdr ++ textSect

private theorem u16LE_len (v : UInt16) : (u16LE v).length = 2 := rfl
private theorem u32LE_len (v : UInt32) : (u32LE v).length = 4 := rfl
private theorem u64LE_len (v : UInt64) : (u64LE v).length = 8 := rfl

private theorem emitPe32PlusHeader_length (codeLen : Nat) :
    (emitPe32PlusHeader codeLen).length = PE32PLUS_TEXT_OFFSET := by
  unfold emitPe32PlusHeader PE32PLUS_TEXT_OFFSET
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    u16LE_len, u32LE_len, u64LE_len]

/-- Pure computable Windows x64 `PE32+` executable emitter (`368-byte header ++ codeBytes`). -/
def emitPe32PlusX86_64 (codeBytes : List UInt8) : List UInt8 :=
  emitPe32PlusHeader codeBytes.length ++ codeBytes

/-- Validated `PE32+` header predicate (`"MZ"`, `e_lfanew = 64`, `"PE\0\0"`, `AMD64`, `PE32+`, size). -/
def Pe32PlusHeaderValid (bytes : List UInt8) (codeLen : Nat) : Prop :=
  bytes.take 2 = [0x4D, 0x5A] ∧
  readU32At bytes 60 = some 64 ∧
  bytes[64]? = some 0x50 ∧
  bytes[65]? = some 0x45 ∧
  bytes[66]? = some 0x00 ∧
  bytes[67]? = some 0x00 ∧
  readU16At bytes 68 = some IMAGE_FILE_MACHINE_AMD64 ∧
  readU16At bytes 84 = some PE32PLUS_OPT_SIZE ∧
  readU16At bytes 88 = some PE32PLUS_OPT_MAGIC ∧
  bytes.length = PE32PLUS_TEXT_OFFSET + codeLen

/-- Validate a `PE32+` x86-64 executable header and extract raw `.text` machine bytes. -/
def decodePe32PlusText (bytes : List UInt8) : Option (List UInt8) :=
  if bytes.take 2 == [0x4D, 0x5A] &&
     readU32At bytes 60 == some 64 &&
     bytes[64]? == some 0x50 &&
     bytes[65]? == some 0x45 &&
     bytes[66]? == some 0x00 &&
     bytes[67]? == some 0x00 &&
     readU16At bytes 68 == some IMAGE_FILE_MACHINE_AMD64 &&
     readU16At bytes 84 == some PE32PLUS_OPT_SIZE &&
     readU16At bytes 88 == some PE32PLUS_OPT_MAGIC &&
     PE32PLUS_TEXT_OFFSET ≤ bytes.length then
    some (bytes.drop PE32PLUS_TEXT_OFFSET)
  else none

theorem emitPe32Plus_header_valid (codeBytes : List UInt8) :
    Pe32PlusHeaderValid (emitPe32PlusX86_64 codeBytes) codeBytes.length := by
  unfold Pe32PlusHeaderValid emitPe32PlusX86_64
  have hget : ∀ i, i < 90 →
      (emitPe32PlusHeader codeBytes.length ++ codeBytes)[i]? =
      (emitPe32PlusHeader codeBytes.length)[i]? := by
    intro i hi
    rw [List.getElem?_append_left (by rw [emitPe32PlusHeader_length]; unfold PE32PLUS_TEXT_OFFSET; omega)]
  have hdos : ([0x4D, 0x5A] ++ List.replicate 58 (0 : UInt8) ++ u32LE 64).length = 64 := by
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, u32LE_len]
  have hpre60 : ([0x4D, 0x5A] ++ List.replicate 58 (0 : UInt8)).length = 60 := by
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  have hget_dos : ∀ j, j < 4 →
      (emitPe32PlusHeader codeBytes.length)[60 + j]? = (u32LE 64)[j]? := by
    intro j hj
    unfold emitPe32PlusHeader; dsimp only
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
        List.getElem?_append_right (by rw [hpre60]; omega), hpre60,
        show 60 + j - 60 = j by omega,
        List.getElem?_append_left (by rw [u32LE_len]; exact hj)]
  have hget_pe : ∀ j, j < 26 →
      (emitPe32PlusHeader codeBytes.length)[64 + j]? =
      (([0x50, 0x45, 0x00, 0x00] ++
        (u16LE IMAGE_FILE_MACHINE_AMD64 ++ u16LE 1 ++ u32LE 0 ++ u32LE 0 ++ u32LE 0 ++
         u16LE PE32PLUS_OPT_SIZE ++ u16LE 0x0022) ++
        u16LE PE32PLUS_OPT_MAGIC))[j]? := by
    intro j hj
    unfold emitPe32PlusHeader; dsimp only
    have hsplit : ([0x4D, 0x5A] ++ List.replicate 58 (0 : UInt8) ++ u32LE 64) ++
        [0x50, 0x45, 0x00, 0x00] ++
        (u16LE IMAGE_FILE_MACHINE_AMD64 ++ u16LE 1 ++ u32LE 0 ++ u32LE 0 ++ u32LE 0 ++
         u16LE PE32PLUS_OPT_SIZE ++ u16LE 0x0022) ++
        (u16LE PE32PLUS_OPT_MAGIC ++ [0, 0] ++ u32LE (UInt32.ofNat codeBytes.length) ++
         u32LE 0 ++ u32LE 0 ++ u32LE 0x1000 ++ u32LE 0x1000 ++ u64LE 0x140000000 ++
         u32LE 0x1000 ++ u32LE 0x200 ++ u16LE 6 ++ u16LE 0 ++ u16LE 0 ++ u16LE 0 ++
         u16LE 6 ++ u16LE 0 ++ u32LE 0 ++ u32LE (UInt32.ofNat (0x1000 + codeBytes.length)) ++
         u32LE (UInt32.ofNat PE32PLUS_TEXT_OFFSET) ++ u32LE 0 ++ u16LE 3 ++ u16LE 0x0160 ++
         u64LE 0x100000 ++ u64LE 0x1000 ++ u64LE 0x100000 ++ u64LE 0x1000 ++
         u32LE 0 ++ u32LE 16 ++ List.replicate 128 0) ++
        ([0x2E, 0x74, 0x65, 0x78, 0x74, 0x00, 0x00, 0x00] ++
         u32LE (UInt32.ofNat codeBytes.length) ++ u32LE 0x1000 ++
         u32LE (UInt32.ofNat codeBytes.length) ++ u32LE (UInt32.ofNat PE32PLUS_TEXT_OFFSET) ++
         u32LE 0 ++ u32LE 0 ++ u16LE 0 ++ u16LE 0 ++ u32LE 0x60000020) =
        ([0x4D, 0x5A] ++ List.replicate 58 (0 : UInt8) ++ u32LE 64) ++
        (([0x50, 0x45, 0x00, 0x00] ++
          (u16LE IMAGE_FILE_MACHINE_AMD64 ++ u16LE 1 ++ u32LE 0 ++ u32LE 0 ++ u32LE 0 ++
           u16LE PE32PLUS_OPT_SIZE ++ u16LE 0x0022) ++
          u16LE PE32PLUS_OPT_MAGIC) ++
         ([0, 0] ++ u32LE (UInt32.ofNat codeBytes.length) ++
          u32LE 0 ++ u32LE 0 ++ u32LE 0x1000 ++ u32LE 0x1000 ++ u64LE 0x140000000 ++
          u32LE 0x1000 ++ u32LE 0x200 ++ u16LE 6 ++ u16LE 0 ++ u16LE 0 ++ u16LE 0 ++
          u16LE 6 ++ u16LE 0 ++ u32LE 0 ++ u32LE (UInt32.ofNat (0x1000 + codeBytes.length)) ++
          u32LE (UInt32.ofNat PE32PLUS_TEXT_OFFSET) ++ u32LE 0 ++ u16LE 3 ++ u16LE 0x0160 ++
          u64LE 0x100000 ++ u64LE 0x1000 ++ u64LE 0x100000 ++ u64LE 0x1000 ++
          u32LE 0 ++ u32LE 16 ++ List.replicate 128 0 ++
          ([0x2E, 0x74, 0x65, 0x78, 0x74, 0x00, 0x00, 0x00] ++
           u32LE (UInt32.ofNat codeBytes.length) ++ u32LE 0x1000 ++
           u32LE (UInt32.ofNat codeBytes.length) ++ u32LE (UInt32.ofNat PE32PLUS_TEXT_OFFSET) ++
           u32LE 0 ++ u32LE 0 ++ u16LE 0 ++ u16LE 0 ++ u32LE 0x60000020))) := by
      simp only [List.append_assoc]
    rw [hsplit, List.getElem?_append_right (by rw [hdos]; omega), hdos, show 64 + j - 64 = j by omega,
        List.getElem?_append_left (by
          simp only [List.length_append, List.length_cons, List.length_nil, u16LE_len, u32LE_len]
          exact hj)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [List.length_append, emitPe32PlusHeader_length]⟩
  · rw [List.take_append_of_le_length (by rw [emitPe32PlusHeader_length]; unfold PE32PLUS_TEXT_OFFSET; omega)]
    unfold emitPe32PlusHeader; dsimp only
    simp only [List.cons_append, List.take_succ_cons, List.take_zero]
  · simp only [readU32At, hget 60 (by omega), hget 61 (by omega), hget 62 (by omega), hget 63 (by omega),
      hget_dos 0 (by omega), hget_dos 1 (by omega), hget_dos 2 (by omega), hget_dos 3 (by omega)]; rfl
  · rw [hget 64 (by omega), hget_pe 0 (by omega)]; rfl
  · rw [hget 65 (by omega), hget_pe 1 (by omega)]; rfl
  · rw [hget 66 (by omega), hget_pe 2 (by omega)]; rfl
  · rw [hget 67 (by omega), hget_pe 3 (by omega)]; rfl
  · simp only [readU16At, hget 68 (by omega), hget 69 (by omega),
      hget_pe 4 (by omega), hget_pe 5 (by omega)]; rfl
  · simp only [readU16At, hget 84 (by omega), hget 85 (by omega),
      hget_pe 20 (by omega), hget_pe 21 (by omega)]; rfl
  · simp only [readU16At, hget 88 (by omega), hget 89 (by omega),
      hget_pe 24 (by omega), hget_pe 25 (by omega)]; rfl

theorem emitPe32Plus_decodes_exact_code (codeBytes : List UInt8) :
    decodePe32PlusText (emitPe32PlusX86_64 codeBytes) = some codeBytes := by
  rcases emitPe32Plus_header_valid codeBytes with ⟨hmz, hlfa, hp, he, hz1, hz2, hmach, hopt, hmag, hlen⟩
  unfold decodePe32PlusText
  have hcond :
      ((emitPe32PlusX86_64 codeBytes).take 2 == [0x4D, 0x5A] &&
       readU32At (emitPe32PlusX86_64 codeBytes) 60 == some 64 &&
       (emitPe32PlusX86_64 codeBytes)[64]? == some 0x50 &&
       (emitPe32PlusX86_64 codeBytes)[65]? == some 0x45 &&
       (emitPe32PlusX86_64 codeBytes)[66]? == some 0x00 &&
       (emitPe32PlusX86_64 codeBytes)[67]? == some 0x00 &&
       readU16At (emitPe32PlusX86_64 codeBytes) 68 == some IMAGE_FILE_MACHINE_AMD64 &&
       readU16At (emitPe32PlusX86_64 codeBytes) 84 == some PE32PLUS_OPT_SIZE &&
       readU16At (emitPe32PlusX86_64 codeBytes) 88 == some PE32PLUS_OPT_MAGIC &&
       decide (PE32PLUS_TEXT_OFFSET ≤ (emitPe32PlusX86_64 codeBytes).length)) = true := by
    simp only [hmz, hlfa, hp, he, hz1, hz2, hmach, hopt, hmag, hlen, beq_self_eq_true, Bool.true_and,
      decide_eq_true_eq]
    omega
  simp only [hcond, ↓reduceIte]
  unfold emitPe32PlusX86_64
  rw [List.drop_append, emitPe32PlusHeader_length, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by rw [emitPe32PlusHeader_length]; exact Nat.le_refl _), List.nil_append]

/--
**Dual-Arch End-to-End Composition Theorem (`dualArch_miniBlaze_end_to_end`)**:
Compiling a single `MiniBlaze.Program` `p` to **BOTH** ARM64 (`ELF64` + `Mach-O` + `.strict` SFI)
**AND** x86-64 (`ELF64_x86_64` + `PE32+`) produces valid, decodable binaries across all 4 OS/ISA
formats whose raw machine bytes execute to the **EXACT SAME `(retVal, memEnd)`**!
-/
theorem dualArch_miniBlaze_end_to_end
    (cfg : SliceConfig) (fuel : Nat) (mem0 : BlazeAarch64.Mem)
    (args : List (BitVec 64)) (p : Program)
    (armWords : List (BitVec 32)) (x86Bytes : List (BitVec 8))
    (retVal : BitVec 64) (memEnd : BlazeAarch64.Mem)
    (hcArm : compileToWords p = some armWords)
    (hcX86 : compileToX86Bytes p = some x86Bytes)
    (heval : evalProg cfg fuel mem0 args p = some (retVal, memEnd))
    (hargsLen : args.length ≤ p.entry.numParams)
    (sArm0 : AArch64.State)
    (hcodeArm : CodeMatches sArm0.code sArm0.pc armWords)
    (hargsArm : ∀ i, i < p.entry.numParams → readGpr sArm0 (argReg i) = args.getD i 0#64)
    (hbaseArm : readGpr sArm0 SLICE_BASE_REG = cfg.base)
    (hmaskArm : readGpr sArm0 SLICE_MASK_REG = cfg.mask)
    (hmemArm : sArm0.mem = mem0)
    (htrapArm : sArm0.trapped = none)
    (hfuelArm : (execBackEdges cfg fuel ⟨initialEnv args, mem0⟩ p.entry.body : Int) + 1 ≤
                (readGpr sArm0 FUEL_REG).toInt)
    (sX860 : X86_64.State)
    (hcodeX86 : X86_64.CodeBytesMatch sX860.code sX860.rip x86Bytes)
    (hargsX86 : ∀ i, i < p.entry.numParams → i < x86NumArgs →
      X86_64.readReg sX860 (x86ArgReg i) = args.getD i 0#64)
    (hbaseX86 : X86_64.readReg sX860 X86_SLICE_BASE = cfg.base)
    (hmaskX86 : X86_64.readReg sX860 X86_SLICE_MASK = cfg.mask)
    (hmemX86 : sX860.mem = mem0) :
    let x86U8 := bv8ToU8 x86Bytes
    Elf64HeaderValid (emitElf64Aarch64 0 armWords) 0 armWords.length ∧
    decodeElf64Text (emitElf64Aarch64 0 armWords) = some armWords ∧
    decodeMacho64Text (emitMacho64Aarch64 armWords) = some armWords ∧
    verifyAarch64Blob armWords .strict = true ∧
    Elf64X86_64HeaderValid (emitElf64X86_64 0 x86U8) 0 x86U8.length ∧
    decodeElf64X86_64Text (emitElf64X86_64 0 x86U8) = some x86U8 ∧
    Pe32PlusHeaderValid (emitPe32PlusX86_64 x86U8) x86U8.length ∧
    decodePe32PlusText (emitPe32PlusX86_64 x86U8) = some x86U8 ∧
    (∃ stepsArm sArmEnd stepsX86 sX86End,
      BlazeAarch64.stepsArch stepsArm sArm0 = some sArmEnd ∧
      X86_64.stepsArch stepsX86 sX860 = some sX86End ∧
      readGpr sArmEnd (0#5) = X86_64.readReg sX86End X86_64.RAX ∧
      readGpr sArmEnd (0#5) = retVal ∧
      sArmEnd.mem = sX86End.mem ∧
      sArmEnd.mem = memEnd) := by
  intro x86U8
  rcases compileToWords_preserves_semantics cfg fuel mem0 args p armWords retVal memEnd
    hcArm heval hargsLen sArm0 hcodeArm hargsArm hbaseArm hmaskArm hmemArm htrapArm hfuelArm with
    ⟨nArm, sArmEnd, hrunArm, hretArm, hmemArmEnd, _, _, _⟩
  rcases miniBlaze_x86_64_sound cfg fuel mem0 args p x86Bytes retVal memEnd
    hcX86 heval hargsLen sX860 hcodeX86 hargsX86 hbaseX86 hmaskX86 hmemX86 with
    ⟨nX86, sX86End, hrunX86, hretX86, hmemX86End, _, _⟩
  exact ⟨emitElf64_header_valid 0 armWords,
         emitElf64_decodes_exact_code 0 armWords,
         emitMacho64_decodes_exact_code armWords,
         compileToWords_sfi_safe p armWords hcArm,
         emitElf64X86_64_header_valid 0 x86U8,
         emitElf64X86_64_decodes_exact_code 0 x86U8,
         emitPe32Plus_header_valid x86U8,
         emitPe32Plus_decodes_exact_code x86U8,
         ⟨nArm, sArmEnd, nX86, sX86End, hrunArm, hrunX86,
          hretArm.trans hretX86.symm, hretArm, hmemArmEnd.trans hmemX86End.symm, hmemArmEnd⟩⟩

/-! #### Concrete `decide`-Verified x86-64 Compilation & Dual-Format Binary Witnesses -/

def progSumToNX86Insts : List X86_64.Inst := (compileProgX86 progSumToN).getD []
def progGcdX86Insts    : List X86_64.Inst := (compileProgX86 progGcd).getD []
def progSumToNX86Bytes : List (BitVec 8)  := X86_64.encodeX86Seq progSumToNX86Insts
def progGcdX86Bytes    : List (BitVec 8)  := X86_64.encodeX86Seq progGcdX86Insts

private theorem option_eq_some_getD_of_isSome' {α : Type} {o : Option α} {d : α}
    (h : o.isSome = true) : o = some (o.getD d) := by
  cases o with
  | none => cases h
  | some _ => rfl

theorem progSumToN_x86_64_compiles :
    compileToX86Bytes progSumToN = some progSumToNX86Bytes := by
  have h : compileProgX86 progSumToN = some progSumToNX86Insts :=
    option_eq_some_getD_of_isSome' (by decide)
  simp [compileToX86Bytes, progSumToNX86Bytes, h]

theorem progGcd_x86_64_compiles :
    compileToX86Bytes progGcd = some progGcdX86Bytes := by
  have h : compileProgX86 progGcd = some progGcdX86Insts :=
    option_eq_some_getD_of_isSome' (by decide)
  simp [compileToX86Bytes, progGcdX86Bytes, h]

theorem progSumToN_x86_64_elf64_and_pe32plus_decode :
    decodeElf64X86_64Text (emitElf64X86_64 0 (bv8ToU8 progSumToNX86Bytes)) =
      some (bv8ToU8 progSumToNX86Bytes) ∧
    decodePe32PlusText (emitPe32PlusX86_64 (bv8ToU8 progSumToNX86Bytes)) =
      some (bv8ToU8 progSumToNX86Bytes) :=
  ⟨emitElf64X86_64_decodes_exact_code 0 _, emitPe32Plus_decodes_exact_code _⟩

/-! ============================================================================
    SECTION 3: Verified Self-Hosting Bootstrap Fixpoint (`Stage 1 == Stage 2`)
    Mathematically Eliminating Ken Thompson's "Trusting Trust" Attack
    ============================================================================ -/

/-! #### 3.1 Symbolic Flat MiniBlaze-IR & Complete Coverage of `RefCompiler.compileProg` -/

/-- Predicate characterizing the exact 22 Armv8-A instruction forms emitted by `RefCompiler.compileProg`. -/
def isRefCompilerInst : ArmInst → Bool
  | .addReg _ _ _         => true
  | .subReg _ _ _         => true
  | .subsReg _ _ _        => true
  | .andReg _ _ _         => true
  | .orrReg _ _ _         => true
  | .eorReg _ _ _         => true
  | .lslv _ _ _           => true
  | .lsrv _ _ _           => true
  | .ldrReg64 _ _ _       => true
  | .strReg64 _ _ _       => true
  | .btiC                 => true
  | .msrSsbs false        => true
  | .movz _ _ _           => true
  | .movk _ _ _           => true
  | .subsImm _ _ _ false  => true
  | .madd _ _ _ _         => true
  | .csel _ _ _ _         => true
  | .cbz _ _              => true
  | .b _                  => true
  | .bCond _ _            => true
  | .ret _                => true
  | .brk _                => true
  | _                     => false

private theorem emitConst64Insts_all_ref (rd : BlazeAarch64.Reg) (imm : BitVec 64) :
    ∀ i ∈ emitConst64Insts rd imm, isRefCompilerInst i = true := by
  intro i hi
  simp only [emitConst64Insts, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

private theorem compileExpr_all_ref (dst : Nat) (e : Expr) (insts : List ArmInst)
    (hc : compileExpr dst e = some insts) :
    ∀ i ∈ insts, isRefCompilerInst i = true := by
  induction e generalizing dst insts with
  | const imm =>
    simp only [compileExpr] at hc; split at hc
    · cases hc; exact emitConst64Insts_all_ref _ imm
    · cases hc
  | var id =>
    simp only [compileExpr] at hc; split at hc
    · cases hc; intro i hi; simp only [List.mem_singleton] at hi; rw [hi]; rfl
    · cases hc
  | unary op e ih =>
    cases op with
    | neg =>
      simp only [compileExpr] at hc; split at hc
      · cases hce : compileExpr dst e with
        | none => simp [hce] at hc
        | some ce =>
          simp only [hce, Option.some.injEq] at hc; rw [← hc]
          intro i hi; rcases List.mem_append.mp hi with h1 | h2
          · exact ih dst ce hce i h1
          · simp only [List.mem_singleton] at h2; rw [h2]; rfl
      · cases hc
    | bnot =>
      simp only [compileExpr] at hc; split at hc
      · cases hce : compileExpr dst e with
        | none => simp [hce] at hc
        | some ce =>
          simp only [hce, Option.some.injEq] at hc; rw [← hc]
          intro i hi; rcases List.mem_append.mp hi with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact ih dst ce hce i h1
            · exact emitConst64Insts_all_ref _ _ i h2
          · simp only [List.mem_singleton] at h3; rw [h3]; rfl
      · cases hc
    | lnot =>
      simp only [compileExpr] at hc; split at hc
      · cases hce : compileExpr dst e with
        | none => simp [hce] at hc
        | some ce =>
          simp only [hce, Option.some.injEq] at hc; rw [← hc]
          intro i hi; rcases List.mem_append.mp hi with h1 | h2
          · exact ih dst ce hce i h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl | rfl <;> rfl
      · cases hc
  | binary op lhs rhs ihl ihr =>
    simp only [compileExpr] at hc; split at hc
    · cases hl : compileExpr dst lhs with
      | none => simp [hl] at hc
      | some cL =>
        cases hr : compileExpr (dst + 1) rhs with
        | none => simp [hl, hr] at hc
        | some cR =>
          simp only [hl, hr, Option.some.injEq] at hc; rw [← hc]
          intro i hi; rcases List.mem_append.mp hi with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact ihl dst cL hl i h1
            · exact ihr (dst + 1) cR hr i h2
          · cases op <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h3 <;>
              (rcases h3 with rfl | rfl | rfl <;> rfl)
    · cases hc
  | load64 off ih =>
    simp only [compileExpr] at hc; split at hc
    · cases hoff : compileExpr dst off with
      | none => simp [hoff] at hc
      | some cOff =>
        simp only [hoff, Option.some.injEq] at hc; rw [← hc]
        intro i hi; rcases List.mem_append.mp hi with h1 | h2
        · exact ih dst cOff hoff i h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl <;> rfl
    · cases hc

private theorem compileStmt_all_ref (s : Stmt) (insts : List ArmInst)
    (hc : compileStmt s = some insts) :
    ∀ i ∈ insts, isRefCompilerInst i = true := by
  induction s generalizing insts with
  | skip => simp only [compileStmt, Option.some.injEq] at hc; rw [← hc]; intro _ h; cases h
  | seq s1 s2 ih1 ih2 =>
    simp only [compileStmt] at hc
    cases h1 : compileStmt s1 with
    | none => simp [h1] at hc
    | some c1 =>
      cases h2 : compileStmt s2 with
      | none => simp [h1, h2] at hc
      | some c2 =>
        simp only [h1, h2, Option.some.injEq] at hc; rw [← hc]
        intro i hi; rcases List.mem_append.mp hi with ha | hb
        · exact ih1 c1 h1 i ha
        · exact ih2 c2 h2 i hb
  | letBind id rhs =>
    simp only [compileStmt] at hc; split at hc
    · cases hce : compileExpr 0 rhs with
      | none => simp [hce] at hc
      | some ce =>
        simp only [hce, Option.some.injEq] at hc; rw [← hc]
        intro i hi; rcases List.mem_append.mp hi with h1 | h2
        · exact compileExpr_all_ref 0 rhs ce hce i h1
        · simp only [List.mem_singleton] at h2; rw [h2]; rfl
    · cases hc
  | assign id rhs =>
    simp only [compileStmt] at hc; split at hc
    · cases hce : compileExpr 0 rhs with
      | none => simp [hce] at hc
      | some ce =>
        simp only [hce, Option.some.injEq] at hc; rw [← hc]
        intro i hi; rcases List.mem_append.mp hi with h1 | h2
        · exact compileExpr_all_ref 0 rhs ce hce i h1
        · simp only [List.mem_singleton] at h2; rw [h2]; rfl
    · cases hc
  | ifElse cond t f iht ihf =>
    simp only [compileStmt] at hc
    cases hcc : compileExpr 0 cond with
    | none => simp [hcc] at hc
    | some cC =>
      cases hct : compileStmt t with
      | none => simp [hcc, hct] at hc
      | some cT =>
        cases hcf : compileStmt f with
        | none => simp [hcc, hct, hcf] at hc
        | some cF =>
          simp only [hcc, hct, hcf] at hc; split at hc
          · cases hc; intro i hi
            rcases List.mem_append.mp hi with h1234 | h5
            · rcases List.mem_append.mp h1234 with h123 | h4
              · rcases List.mem_append.mp h123 with h12 | h3
                · rcases List.mem_append.mp h12 with h1 | h2
                  · exact compileExpr_all_ref 0 cond cC hcc i h1
                  · simp only [List.mem_singleton] at h2; rw [h2]; rfl
                · exact iht cT hct i h3
              · simp only [List.mem_singleton] at h4; rw [h4]; rfl
            · exact ihf cF hcf i h5
          · cases hc
  | whileLoop cond body ihb =>
    simp only [compileStmt] at hc
    cases hcc : compileExpr 0 cond with
    | none => simp [hcc] at hc
    | some cC =>
      cases hcb : compileStmt body with
      | none => simp [hcc, hcb] at hc
      | some cB =>
        simp only [hcc, hcb] at hc; split at hc
        · cases hc; intro i hi
          rcases List.mem_append.mp hi with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact compileExpr_all_ref 0 cond cC hcc i h1
              · simp only [List.mem_singleton] at h2; rw [h2]; rfl
            · exact ihb cB hcb i h3
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
            rcases h4 with rfl | rfl | rfl | rfl <;> rfl
        · cases hc
  | store64 off val =>
    simp only [compileStmt] at hc
    cases hoff : compileExpr 0 off with
    | none => simp [hoff] at hc
    | some cOff =>
      cases hval : compileExpr 1 val with
      | none => simp [hoff, hval] at hc
      | some cVal =>
        simp only [hoff, hval, Option.some.injEq] at hc; rw [← hc]
        intro i hi; rcases List.mem_append.mp hi with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact compileExpr_all_ref 0 off cOff hoff i h1
          · exact compileExpr_all_ref 1 val cVal hval i h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with rfl | rfl <;> rfl

/-- **Universal Coverage Theorem**: EVERY instruction emitted by `RefCompiler.compileProg` on ANY
`MiniBlaze.Program` satisfies `isRefCompilerInst`! -/
theorem compileProg_all_refCompilerInst (p : Program) (insts : List ArmInst)
    (hc : compileProg p = some insts) :
    ∀ i ∈ insts, isRefCompilerInst i = true := by
  simp only [compileProg] at hc
  split at hc
  · cases hcb : compileStmt p.entry.body with
    | none => simp [hcb] at hc
    | some cBody =>
      cases hcr : compileExpr 0 p.entry.retExpr with
      | none => simp [hcb, hcr] at hc
      | some cRet =>
        simp only [hcb, hcr] at hc; split at hc
        · cases hc; intro i hi
          rcases List.mem_append.mp hi with h1234 | h5
          · rcases List.mem_append.mp h1234 with h123 | h4
            · rcases List.mem_append.mp h123 with h12 | h3
              · rcases List.mem_append.mp h12 with h1 | h2
                · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                  rcases h1 with rfl | rfl <;> rfl
                · simp only [compileLocalInit, List.mem_map] at h2
                  rcases h2 with ⟨id, _, rfl⟩
                  split <;> rfl
              · exact compileStmt_all_ref p.entry.body cBody hcb i h3
            · exact compileExpr_all_ref 0 p.entry.retExpr cRet hcr i h4
          · simp only [List.mem_singleton] at h5; rw [h5]; rfl
        · cases hc
  · cases hc

/-- Pack symbolic `(tag, f0, f1, f2, f3)` fields (ZERO pre-encoded Armv8-A bits!) into IR word 0. -/
def packIR0 (tag f0 f1 f2 f3 : BitVec 64) : BitVec 64 :=
  tag ||| (f0 <<< 8) ||| (f1 <<< 16) ||| (f2 <<< 24) ||| (f3 <<< 32)

/-- Symbolic IR word 0 for each of the 22 `RefCompiler` instruction forms (tags `0..9` = 3-reg ops,
tags `10..21` = system/mov-wide/imm/madd/csel/branch/ret/brk). -/
def irWord0 : ArmInst → BitVec 64
  | .addReg rd rn rm       => packIR0 0#64  (rd.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) 0#64
  | .subReg rd rn rm       => packIR0 1#64  (rd.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) 0#64
  | .subsReg rd rn rm      => packIR0 2#64  (rd.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) 0#64
  | .andReg rd rn rm       => packIR0 3#64  (rd.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) 0#64
  | .orrReg rd rn rm       => packIR0 4#64  (rd.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) 0#64
  | .eorReg rd rn rm       => packIR0 5#64  (rd.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) 0#64
  | .lslv rd rn rm         => packIR0 6#64  (rd.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) 0#64
  | .lsrv rd rn rm         => packIR0 7#64  (rd.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) 0#64
  | .ldrReg64 rt rn rm     => packIR0 8#64  (rt.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) 0#64
  | .strReg64 rt rn rm     => packIR0 9#64  (rt.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) 0#64
  | .btiC                  => packIR0 10#64 0#64 0#64 0#64 0#64
  | .msrSsbs false         => packIR0 11#64 0#64 0#64 0#64 0#64
  | .movz rd _ hw          => packIR0 12#64 (rd.zeroExtend 64) 0#64 0#64 (hw.zeroExtend 64)
  | .movk rd _ hw          => packIR0 13#64 (rd.zeroExtend 64) 0#64 0#64 (hw.zeroExtend 64)
  | .subsImm rd rn _ false => packIR0 14#64 (rd.zeroExtend 64) (rn.zeroExtend 64) 0#64 0#64
  | .madd rd rn rm ra      => packIR0 15#64 (rd.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) (ra.zeroExtend 64)
  | .csel rd rn rm cond    => packIR0 16#64 (rd.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) (cond.toBits.zeroExtend 64)
  | .cbz rt _              => packIR0 17#64 (rt.zeroExtend 64) 0#64 0#64 0#64
  | .b _                   => packIR0 18#64 0#64 0#64 0#64 0#64
  | .bCond cond _          => packIR0 19#64 (cond.toBits.zeroExtend 64) 0#64 0#64 0#64
  | .ret rn                => packIR0 20#64 0#64 (rn.zeroExtend 64) 0#64 0#64
  | .brk _                 => packIR0 21#64 0#64 0#64 0#64 0#64
  | _                      => 0#64

/-- Symbolic IR word 1 (`imm12`/`imm16`/`imm19`/`imm26`, zero-extended to 64 bits). -/
def irWord1 : ArmInst → BitVec 64
  | .movz _ imm16 _        => imm16.zeroExtend 64
  | .movk _ imm16 _        => imm16.zeroExtend 64
  | .subsImm _ _ imm12 _   => imm12.zeroExtend 64
  | .cbz _ imm19           => imm19.zeroExtend 64
  | .b imm26               => imm26.zeroExtend 64
  | .bCond _ imm19         => imm19.zeroExtend 64
  | .brk imm16             => imm16.zeroExtend 64
  | _                      => 0#64

/-! #### 3.2 The Self-Hosting `MiniBlaze` Compiler Program (`selfHostCompilerProg`) -/

/-- Exact 13 constant 64-bit little-endian words of `emitElf64Ehdr (0x400078) ++ emitElf64Phdr _`. -/
def ELF64_HDR_W0  : BitVec 64 := 0x00010102464C457F#64  -- \x7fELF, ELFCLASS64, ELFDATA2LSB, EV_CURRENT, OSABI=0
def ELF64_HDR_W1  : BitVec 64 := 0x0000000000000000#64  -- e_ident[8..15] pad
def ELF64_HDR_W2  : BitVec 64 := 0x0000000100B70002#64  -- ET_EXEC (2), EM_AARCH64 (183=0xB7), e_version (1)
def ELF64_HDR_W3  : BitVec 64 := 0x0000000000400078#64  -- e_entry = 0x400000 + 120 (0x78)
def ELF64_HDR_W4  : BitVec 64 := 0x0000000000000040#64  -- e_phoff = 64
def ELF64_HDR_W5  : BitVec 64 := 0x0000000000000000#64  -- e_shoff = 0
def ELF64_HDR_W6  : BitVec 64 := 0x0038004000000000#64  -- e_flags = 0, e_ehsize = 64, e_phentsize = 56
def ELF64_HDR_W7  : BitVec 64 := 0x0000000000000001#64  -- e_phnum = 1, e_shentsize = e_shnum = e_shstrndx = 0
def ELF64_HDR_W8  : BitVec 64 := 0x0000000500000001#64  -- p_type = PT_LOAD (1), p_flags = PF_RX (5)
def ELF64_HDR_W9  : BitVec 64 := 0x0000000000000000#64  -- p_offset = 0
def ELF64_HDR_W10 : BitVec 64 := 0x0000000000400000#64  -- p_vaddr = 0x400000
def ELF64_HDR_W11 : BitVec 64 := 0x0000000000400000#64  -- p_paddr = 0x400000
def ELF64_HDR_W14 : BitVec 64 := 0x0000000000010000#64  -- p_align = 0x10000

/-- Symbolic field extraction expressions over `v5` (word 0). -/
private def eF0 : Expr := .binary .and (.binary .lsr (.var 5) (.const 8#64)) (.const 0x1F#64)
private def eF1 : Expr := .binary .and (.binary .lsr (.var 5) (.const 16#64)) (.const 0x1F#64)
private def eF2 : Expr := .binary .and (.binary .lsr (.var 5) (.const 24#64)) (.const 0x1F#64)
private def eF3 : Expr := .binary .and (.binary .lsr (.var 5) (.const 32#64)) (.const 0x1F#64)

/-- Phase 1 of `selfHostCompilerProg`: emit the complete 120-byte AArch64 ELF64 header at `v2 + 0..112`. -/
def stmtEmitElf64Header : Stmt :=
  .seq (.letBind 4 (.binary .add (.const 120#64) (.binary .shl (.var 1) (.const 2#64))))
  (.seq (.store64 (.var 2) (.const ELF64_HDR_W0))
  (.seq (.store64 (.binary .add (.var 2) (.const 8#64))   (.const ELF64_HDR_W1))
  (.seq (.store64 (.binary .add (.var 2) (.const 16#64))  (.const ELF64_HDR_W2))
  (.seq (.store64 (.binary .add (.var 2) (.const 24#64))  (.const ELF64_HDR_W3))
  (.seq (.store64 (.binary .add (.var 2) (.const 32#64))  (.const ELF64_HDR_W4))
  (.seq (.store64 (.binary .add (.var 2) (.const 40#64))  (.const ELF64_HDR_W5))
  (.seq (.store64 (.binary .add (.var 2) (.const 48#64))  (.const ELF64_HDR_W6))
  (.seq (.store64 (.binary .add (.var 2) (.const 56#64))  (.const ELF64_HDR_W7))
  (.seq (.store64 (.binary .add (.var 2) (.const 64#64))  (.const ELF64_HDR_W8))
  (.seq (.store64 (.binary .add (.var 2) (.const 72#64))  (.const ELF64_HDR_W9))
  (.seq (.store64 (.binary .add (.var 2) (.const 80#64))  (.const ELF64_HDR_W10))
  (.seq (.store64 (.binary .add (.var 2) (.const 88#64))  (.const ELF64_HDR_W11))
  (.seq (.store64 (.binary .add (.var 2) (.const 96#64))  (.var 4))
  (.seq (.store64 (.binary .add (.var 2) (.const 104#64)) (.var 4))
        (.store64 (.binary .add (.var 2) (.const 112#64)) (.const ELF64_HDR_W14))))))))))))))))

/-- Single-record Armv8-A machine-word encoder statement written directly IN `MiniBlaze`:
reads symbolic `(v5 = irWord0, v6 = irWord1, v7 = tag)` and computes exact 32-bit Armv8-A
machine word in `v8` via bit-shifts and bitwise ORs! -/
def stmtEncodeArmInst : Stmt :=
  .ifElse (.binary .ult (.var 7) (.const 10#64))
    -- Tags 0..9: 3-register Armv8-A format `opcode | (rm << 16) | (rn << 5) | rd`
    (.seq
      (.ifElse (.binary .eq (.var 7) (.const 0#64)) (.assign 8 (.const 0x8B000000#64))
      (.ifElse (.binary .eq (.var 7) (.const 1#64)) (.assign 8 (.const 0xCB000000#64))
      (.ifElse (.binary .eq (.var 7) (.const 2#64)) (.assign 8 (.const 0xEB000000#64))
      (.ifElse (.binary .eq (.var 7) (.const 3#64)) (.assign 8 (.const 0x8A000000#64))
      (.ifElse (.binary .eq (.var 7) (.const 4#64)) (.assign 8 (.const 0xAA000000#64))
      (.ifElse (.binary .eq (.var 7) (.const 5#64)) (.assign 8 (.const 0xCA000000#64))
      (.ifElse (.binary .eq (.var 7) (.const 6#64)) (.assign 8 (.const 0x9AC02000#64))
      (.ifElse (.binary .eq (.var 7) (.const 7#64)) (.assign 8 (.const 0x9AC02400#64))
      (.ifElse (.binary .eq (.var 7) (.const 8#64)) (.assign 8 (.const 0xF8606800#64))
                                                    (.assign 8 (.const 0xF8206800#64)))))))))))
      (.assign 8
        (.binary .or
          (.binary .or (.binary .or (.var 8) (.binary .shl eF2 (.const 16#64)))
                       (.binary .shl eF1 (.const 5#64)))
          eF0)))
    -- Tags 10..21: BTI, MSR SSBS, MOVZ/MOVK, SUBS imm, MADD, CSEL, CBZ, B, B.cond, RET, BRK
    (.ifElse (.binary .eq (.var 7) (.const 10#64)) (.assign 8 (.const 0xD503245F#64))
    (.ifElse (.binary .eq (.var 7) (.const 11#64)) (.assign 8 (.const 0xD503403F#64))
    (.ifElse (.binary .eq (.var 7) (.const 12#64))
      (.assign 8 (.binary .or (.binary .or (.binary .or (.const 0xD2800000#64) (.binary .shl eF3 (.const 21#64)))
                                           (.binary .shl (.var 6) (.const 5#64))) eF0))
    (.ifElse (.binary .eq (.var 7) (.const 13#64))
      (.assign 8 (.binary .or (.binary .or (.binary .or (.const 0xF2800000#64) (.binary .shl eF3 (.const 21#64)))
                                           (.binary .shl (.var 6) (.const 5#64))) eF0))
    (.ifElse (.binary .eq (.var 7) (.const 14#64))
      (.assign 8 (.binary .or (.binary .or (.binary .or (.const 0xF1000000#64) (.binary .shl (.var 6) (.const 10#64)))
                                           (.binary .shl eF1 (.const 5#64))) eF0))
    (.ifElse (.binary .eq (.var 7) (.const 15#64))
      (.assign 8 (.binary .or (.binary .or (.binary .or (.binary .or (.const 0x9B000000#64)
                                           (.binary .shl eF2 (.const 16#64))) (.binary .shl eF3 (.const 10#64)))
                                           (.binary .shl eF1 (.const 5#64))) eF0))
    (.ifElse (.binary .eq (.var 7) (.const 16#64))
      (.assign 8 (.binary .or (.binary .or (.binary .or (.binary .or (.const 0x9A800000#64)
                                           (.binary .shl eF2 (.const 16#64))) (.binary .shl eF3 (.const 12#64)))
                                           (.binary .shl eF1 (.const 5#64))) eF0))
    (.ifElse (.binary .eq (.var 7) (.const 17#64))
      (.assign 8 (.binary .or (.binary .or (.const 0xB4000000#64) (.binary .shl (.var 6) (.const 5#64))) eF0))
    (.ifElse (.binary .eq (.var 7) (.const 18#64))
      (.assign 8 (.binary .or (.const 0x14000000#64) (.var 6)))
    (.ifElse (.binary .eq (.var 7) (.const 19#64))
      (.assign 8 (.binary .or (.binary .or (.const 0x54000000#64) (.binary .shl (.var 6) (.const 5#64))) eF0))
    (.ifElse (.binary .eq (.var 7) (.const 20#64))
      (.assign 8 (.binary .or (.const 0xD65F0000#64) (.binary .shl eF1 (.const 5#64))))
      (.assign 8 (.binary .or (.const 0xD4200000#64) (.binary .shl (.var 6) (.const 5#64)))))))))))))))

/-- Loop body of `selfHostCompilerProg`: decode symbolic IR record at `v0`, encode exact Armv8-A
32-bit word via `stmtEncodeArmInst`, emit into `v3`, and advance `v0 += 16`, `v3 += 4`, `v1 -= 1`. -/
def stmtEmitLoopBody : Stmt :=
  .seq (.assign 5 (.load64 (.var 0)))
  (.seq (.assign 6 (.load64 (.binary .add (.var 0) (.const 8#64))))
  (.seq (.assign 7 (.binary .and (.var 5) (.const 0xFF#64)))
  (.seq stmtEncodeArmInst
  (.seq (.store64 (.var 3) (.var 8))
  (.seq (.assign 0 (.binary .add (.var 0) (.const 16#64)))
  (.seq (.assign 3 (.binary .add (.var 3) (.const 4#64)))
        (.assign 1 (.binary .sub (.var 1) (.const 1#64)))))))))

/--
**The Verified Self-Hosting `MiniBlaze` Compiler Program (`selfHostCompilerProg`)**:
- Parameters: `v0 = inPtr`, `v1 = recCount`, `v2 = outPtr` (`numParams = 3`, `numLocals = 9`).
- Emits a complete, valid AArch64 Linux ELF64 executable (`120-byte Ehdr+Phdr ++ 4*recCount .text`)
  at `[outPtr, outPtr + 120 + 4 * recCount)` and returns total byte count `120 + 4 * recCount` in `X0`!
- Compiled by `RefCompiler.compileToWords` to `.strict` zero-TCB SFI-verified native Armv8-A words!
-/
def selfHostCompilerProg : Program where
  entry :=
    { name := "selfhost_compiler_elf64"
      numParams := 3
      numLocals := 9
      body :=
        .seq stmtEmitElf64Header
        (.seq (.letBind 3 (.binary .add (.var 2) (.const 120#64)))
              (.whileLoop (.var 1) stmtEmitLoopBody))
      retExpr := .var 4 }

/-- Lean reference compiler producing complete AArch64 ELF64 executable bytes. -/
def refCompileElf64 (p : Program) : Option (List UInt8) :=
  (compileToWords p).map (emitElf64Aarch64 0)

/-- Stage-0 AArch64 instruction list of `selfHostCompilerProg` compiled by Lean `RefCompiler`. -/
def stage0Insts : List ArmInst :=
  (compileProg selfHostCompilerProg).getD []

/-- Stage-0 raw 32-bit Armv8-A machine words of `selfHostCompilerProg`. -/
def stage0Words : List (BitVec 32) :=
  stage0Insts.map AArch64.encode

/-- Stage-0 complete AArch64 Linux ELF64 executable bytes of `selfHostCompilerProg`. -/
def stage0Elf64 : List UInt8 :=
  emitElf64Aarch64 0 stage0Words

/-- Stage-0 complete Apple Silicon ARM64 Mach-O executable bytes of `selfHostCompilerProg`. -/
def stage0Macho64 : List UInt8 :=
  emitMacho64Aarch64 stage0Words

set_option maxRecDepth 8192 in
/-- `selfHostCompilerProg` compiles cleanly via `RefCompiler.compileProg` (kernel-verified by `decide`). -/
theorem selfHostCompiler_compileProg :
    compileProg selfHostCompilerProg = some stage0Insts :=
  option_eq_some_getD_of_isSome' (by decide)

theorem selfHostCompiler_compiles :
    compileToWords selfHostCompilerProg = some stage0Words := by
  simp [compileToWords, stage0Words, selfHostCompiler_compileProg]

/-- **Literal Zero-TCB `.strict` SFI Verification of Stage 0 (`selfHostCompiler_sfi_safe`)**:
`verifyAarch64Blob stage0Words .strict = true` (`BTI c` + `MSR SSBS, #0` + fuel metering + slice isolation)! -/
theorem selfHostCompiler_sfi_safe :
    verifyAarch64Blob stage0Words .strict = true :=
  compileToWords_sfi_safe selfHostCompilerProg stage0Words selfHostCompiler_compiles

theorem stage0Elf64_eq_refCompile :
    refCompileElf64 selfHostCompilerProg = some stage0Elf64 := by
  simp [refCompileElf64, stage0Elf64, selfHostCompiler_compiles]

/-- Valid power-of-two linear-memory slice (`k < 64`, `mask = 2^k - 1`, no 64-bit wraparound). -/
def ValidBootstrapSlice (cfg : SliceConfig) (k : Nat) : Prop :=
  k < 64 ∧ cfg.mask = ((1#64 : BitVec 64) <<< k) - 1#64 ∧ cfg.base.toNat + 2 ^ k ≤ 2 ^ 64

/-- Dedicated 64 KiB bootstrap SFI slice (`k = 16`, `base = 0x100000`, `mask = 0xFFFF`):
input IR at `[0x0000, 0x8000)` (up to 2048 records), output ELF64 at `[0x8000, 0x10000)`. -/
def bootstrapSlice : SliceConfig := ⟨0x100000#64, 0xFFFF#64⟩
def bootstrapInPtr  : Nat := 0x0000
def bootstrapOutPtr : Nat := 0x8000

theorem bootstrapSlice_valid : ValidBootstrapSlice bootstrapSlice 16 := by
  unfold ValidBootstrapSlice bootstrapSlice
  refine ⟨by decide, by decide, by decide⟩

set_option maxRecDepth 8192 in
/-- Kernel-verified check that `selfHostCompilerProg`'s own compiled IR and output ELF64 fit
cleanly inside the disjoint input/output halves of `bootstrapSlice`! -/
theorem stage0Insts_fits_bootstrapSlice :
    bootstrapInPtr + 16 * stage0Insts.length ≤ bootstrapOutPtr ∧
    bootstrapOutPtr + 120 + 4 * stage0Insts.length + 4 ≤ 2 ^ 16 := by
  decide

-- Prevent Lean's elaborator/linter from re-evaluating the ~500-inst `stage0Insts` list during `whnf`
-- in downstream theorem statements; kernel proofs above already verified `selfHostCompiler_compileProg`
-- and `stage0Insts_fits_bootstrapSlice`.
attribute [irreducible] stage0Insts

/-! #### 3.3 Memory-Slice Framing, Symbolic IR Encoding & ELF64 Header Equivalence Lemmas -/

/-- Read `count` consecutive bytes from linear memory starting at slice offset `off`. -/
def readBytes (cfg : SliceConfig) (mem : BlazeAarch64.Mem) (off : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 =>
    UInt8.ofBitVec (mem (sliceAddr cfg (BitVec.ofNat 64 off))) ::
    readBytes cfg mem (off + 1) n

private theorem readBytes_append (cfg : SliceConfig) (mem : BlazeAarch64.Mem) (off m n : Nat) :
    readBytes cfg mem off (m + n) = readBytes cfg mem off m ++ readBytes cfg mem (off + m) n := by
  induction m generalizing off with
  | zero => simp [readBytes]
  | succ k ih =>
    rw [Nat.succ_add, readBytes, readBytes, List.cons_append, ih (off + 1),
        show off + 1 + k = off + (k + 1) by omega]

private theorem mask_ofNat_lt {k a : Nat} (hk : k < 64) (ha : a < 2 ^ k) :
    BitVec.ofNat 64 a &&& (((1#64 : BitVec 64) <<< k) - 1#64) = BitVec.ofNat 64 a := by
  have hpowLt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have ha64 : a < 2 ^ 64 := Nat.lt_trans ha hpowLt
  apply BitVec.eq_of_toNat_eq
  have h1 : (((1#64 : BitVec 64) <<< k) - 1#64).toNat = 2 ^ k - 1 := by
    have hsh : ((1#64 : BitVec 64) <<< k).toNat = 2 ^ k := by
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.one_mul, Nat.mod_eq_of_lt hpowLt]
    rw [BitVec.toNat_sub, hsh]
    have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64)]
    omega
  rw [BitVec.toNat_and, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha64]
  exact (Nat.and_two_pow_sub_one_eq_mod a k).trans (Nat.mod_eq_of_lt ha)

private theorem sliceAddr_ofNat_toNat {cfg : SliceConfig} {k a : Nat}
    (hvs : ValidBootstrapSlice cfg k) (ha : a < 2 ^ k) :
    (sliceAddr cfg (BitVec.ofNat 64 a)).toNat = cfg.base.toNat + a := by
  rcases hvs with ⟨hk, hmask, hbound⟩
  have ha64 : a < 2 ^ 64 := Nat.lt_trans ha (Nat.pow_lt_pow_right (by omega) hk)
  unfold sliceAddr
  rw [hmask, mask_ofNat_lt hk ha, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt (by omega)]

private theorem sliceAddr_ofNat_add {cfg : SliceConfig} {k a j : Nat}
    (hvs : ValidBootstrapSlice cfg k) (haj : a + j < 2 ^ k) :
    sliceAddr cfg (BitVec.ofNat 64 a) + BitVec.ofNat 64 j =
    sliceAddr cfg (BitVec.ofNat 64 (a + j)) := by
  rcases hvs with ⟨hk, hmask, hbound⟩
  have hj64 : j < 2 ^ 64 := Nat.lt_trans (by omega : j < 2 ^ k) (Nat.pow_lt_pow_right (by omega) hk)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, sliceAddr_ofNat_toNat ⟨hk, hmask, hbound⟩ (by omega : a < 2 ^ k),
      sliceAddr_ofNat_toNat ⟨hk, hmask, hbound⟩ haj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hj64, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sliceAddr_ofNat_ne {cfg : SliceConfig} {k a b : Nat}
    (hvs : ValidBootstrapSlice cfg k) (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hne : a ≠ b) :
    sliceAddr cfg (BitVec.ofNat 64 a) ≠ sliceAddr cfg (BitVec.ofNat 64 b) := by
  intro h
  have htn := congrArg BitVec.toNat h
  rw [sliceAddr_ofNat_toNat hvs ha, sliceAddr_ofNat_toNat hvs hb] at htn
  omega

private theorem store64_byte_disjoint {cfg : SliceConfig} {k a x : Nat}
    (hvs : ValidBootstrapSlice cfg k) (ha : a + 8 ≤ 2 ^ k) (hx : x < 2 ^ k)
    (hdisj : x < a ∨ a + 8 ≤ x) (mem : BlazeAarch64.Mem) (v : BitVec 64) :
    BlazeAarch64.store64 mem (sliceAddr cfg (BitVec.ofNat 64 a)) v
      (sliceAddr cfg (BitVec.ofNat 64 x)) =
    mem (sliceAddr cfg (BitVec.ofNat 64 x)) := by
  have hne : ∀ j : Nat, j < 8 →
      sliceAddr cfg (BitVec.ofNat 64 x) ≠ sliceAddr cfg (BitVec.ofNat 64 a) + BitVec.ofNat 64 j := by
    intro j hj
    rw [sliceAddr_ofNat_add hvs (by omega)]
    exact sliceAddr_ofNat_ne hvs hx (by omega) (by omega)
  have h0 : sliceAddr cfg (BitVec.ofNat 64 x) ≠ sliceAddr cfg (BitVec.ofNat 64 a) := by
    simpa using hne 0 (by omega)
  simp only [BlazeAarch64.store64, BlazeAarch64.storeByte,
    beq_false_of_ne (hne 7 (by omega)), beq_false_of_ne (hne 6 (by omega)),
    beq_false_of_ne (hne 5 (by omega)), beq_false_of_ne (hne 4 (by omega)),
    beq_false_of_ne (hne 3 (by omega)), beq_false_of_ne (hne 2 (by omega)),
    beq_false_of_ne (hne 1 (by omega)), beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]

private theorem readBytes_store64_disjoint {cfg : SliceConfig} {k a off n : Nat}
    (hvs : ValidBootstrapSlice cfg k) (ha : a + 8 ≤ 2 ^ k) (hoff : off + n ≤ 2 ^ k)
    (hdisj : off + n ≤ a ∨ a + 8 ≤ off) (mem : BlazeAarch64.Mem) (v : BitVec 64) :
    readBytes cfg (BlazeAarch64.store64 mem (sliceAddr cfg (BitVec.ofNat 64 a)) v) off n =
    readBytes cfg mem off n := by
  induction n generalizing off with
  | zero => rfl
  | succ m ih =>
    simp only [readBytes]
    rw [store64_byte_disjoint hvs ha (by omega) (by omega),
        ih (off := off + 1) (by omega) (by omega)]

private theorem load64_store64_disjoint {cfg : SliceConfig} {k a b : Nat}
    (hvs : ValidBootstrapSlice cfg k) (ha : a + 8 ≤ 2 ^ k) (hb : b + 8 ≤ 2 ^ k)
    (hdisj : b + 8 ≤ a ∨ a + 8 ≤ b) (mem : BlazeAarch64.Mem) (v : BitVec 64) :
    BlazeAarch64.load64 (BlazeAarch64.store64 mem (sliceAddr cfg (BitVec.ofNat 64 a)) v)
      (sliceAddr cfg (BitVec.ofNat 64 b)) =
    BlazeAarch64.load64 mem (sliceAddr cfg (BitVec.ofNat 64 b)) := by
  have hb_eq : ∀ j : Nat, j < 8 →
      BlazeAarch64.store64 mem (sliceAddr cfg (BitVec.ofNat 64 a)) v
        (sliceAddr cfg (BitVec.ofNat 64 b) + BitVec.ofNat 64 j) =
      mem (sliceAddr cfg (BitVec.ofNat 64 b) + BitVec.ofNat 64 j) := by
    intro j hj
    rw [sliceAddr_ofNat_add hvs (by omega)]
    exact store64_byte_disjoint hvs ha (by omega) (by omega) mem v
  have h0 : BlazeAarch64.store64 mem (sliceAddr cfg (BitVec.ofNat 64 a)) v
      (sliceAddr cfg (BitVec.ofNat 64 b)) = mem (sliceAddr cfg (BitVec.ofNat 64 b)) := by
    simpa using hb_eq 0 (by omega)
  simp only [BlazeAarch64.load64, h0,
    hb_eq 1 (by omega), hb_eq 2 (by omega), hb_eq 3 (by omega),
    hb_eq 4 (by omega), hb_eq 5 (by omega), hb_eq 6 (by omega), hb_eq 7 (by omega)]

private theorem store64_byte_at {cfg : SliceConfig} {k a j : Nat}
    (hvs : ValidBootstrapSlice cfg k) (ha : a + 8 ≤ 2 ^ k) (hj : j < 8)
    (mem : BlazeAarch64.Mem) (v : BitVec 64) :
    BlazeAarch64.store64 mem (sliceAddr cfg (BitVec.ofNat 64 a)) v
      (sliceAddr cfg (BitVec.ofNat 64 (a + j))) =
    v.extractLsb' (8 * j) 8 := by
  have hne : ∀ m : Nat, m < 8 → m ≠ j →
      sliceAddr cfg (BitVec.ofNat 64 (a + j)) ≠
      sliceAddr cfg (BitVec.ofNat 64 a) + BitVec.ofNat 64 m := by
    intro m hm hmj
    rw [sliceAddr_ofNat_add hvs (by omega)]
    exact sliceAddr_ofNat_ne hvs (by omega) (by omega) (by omega)
  have heq : ∀ m : Nat, m < 8 → m = j →
      sliceAddr cfg (BitVec.ofNat 64 (a + j)) =
      sliceAddr cfg (BitVec.ofNat 64 a) + BitVec.ofNat 64 m := by
    intro m hm hmj; subst hmj
    exact (sliceAddr_ofNat_add hvs (by omega)).symm
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.add_zero] at hne ⊢
    simp only [BlazeAarch64.store64, BlazeAarch64.storeByte,
      beq_false_of_ne (hne 7 (by omega) (by omega)), beq_false_of_ne (hne 6 (by omega) (by omega)),
      beq_false_of_ne (hne 5 (by omega) (by omega)), beq_false_of_ne (hne 4 (by omega) (by omega)),
      beq_false_of_ne (hne 3 (by omega) (by omega)), beq_false_of_ne (hne 2 (by omega) (by omega)),
      beq_false_of_ne (hne 1 (by omega) (by omega)), beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  · simp only [BlazeAarch64.store64, BlazeAarch64.storeByte,
      beq_false_of_ne (hne 7 (by omega) (by omega)), beq_false_of_ne (hne 6 (by omega) (by omega)),
      beq_false_of_ne (hne 5 (by omega) (by omega)), beq_false_of_ne (hne 4 (by omega) (by omega)),
      beq_false_of_ne (hne 3 (by omega) (by omega)), beq_false_of_ne (hne 2 (by omega) (by omega)),
      beq_iff_eq.mpr (heq 1 (by omega) rfl), Bool.false_eq_true, ↓reduceIte]
  · simp only [BlazeAarch64.store64, BlazeAarch64.storeByte,
      beq_false_of_ne (hne 7 (by omega) (by omega)), beq_false_of_ne (hne 6 (by omega) (by omega)),
      beq_false_of_ne (hne 5 (by omega) (by omega)), beq_false_of_ne (hne 4 (by omega) (by omega)),
      beq_false_of_ne (hne 3 (by omega) (by omega)),
      beq_iff_eq.mpr (heq 2 (by omega) rfl), Bool.false_eq_true, ↓reduceIte]
  · simp only [BlazeAarch64.store64, BlazeAarch64.storeByte,
      beq_false_of_ne (hne 7 (by omega) (by omega)), beq_false_of_ne (hne 6 (by omega) (by omega)),
      beq_false_of_ne (hne 5 (by omega) (by omega)), beq_false_of_ne (hne 4 (by omega) (by omega)),
      beq_iff_eq.mpr (heq 3 (by omega) rfl), Bool.false_eq_true, ↓reduceIte]
  · simp only [BlazeAarch64.store64, BlazeAarch64.storeByte,
      beq_false_of_ne (hne 7 (by omega) (by omega)), beq_false_of_ne (hne 6 (by omega) (by omega)),
      beq_false_of_ne (hne 5 (by omega) (by omega)),
      beq_iff_eq.mpr (heq 4 (by omega) rfl), Bool.false_eq_true, ↓reduceIte]
  · simp only [BlazeAarch64.store64, BlazeAarch64.storeByte,
      beq_false_of_ne (hne 7 (by omega) (by omega)), beq_false_of_ne (hne 6 (by omega) (by omega)),
      beq_iff_eq.mpr (heq 5 (by omega) rfl), Bool.false_eq_true, ↓reduceIte]
  · simp only [BlazeAarch64.store64, BlazeAarch64.storeByte,
      beq_false_of_ne (hne 7 (by omega) (by omega)),
      beq_iff_eq.mpr (heq 6 (by omega) rfl), Bool.false_eq_true, ↓reduceIte]
  · simp only [BlazeAarch64.store64, BlazeAarch64.storeByte,
      beq_iff_eq.mpr (heq 7 (by omega) rfl), ↓reduceIte]

private theorem readBytes_store64_8 {cfg : SliceConfig} {k a : Nat}
    (hvs : ValidBootstrapSlice cfg k) (ha : a + 8 ≤ 2 ^ k)
    (mem : BlazeAarch64.Mem) (v : BitVec 64) :
    readBytes cfg (BlazeAarch64.store64 mem (sliceAddr cfg (BitVec.ofNat 64 a)) v) a 8 =
    u64LE (UInt64.ofBitVec v) := by
  simp only [readBytes, u64LE]
  have b0 := store64_byte_at hvs ha (j := 0) (by omega) mem v
  have b1 := store64_byte_at hvs ha (j := 1) (by omega) mem v
  have b2 := store64_byte_at hvs ha (j := 2) (by omega) mem v
  have b3 := store64_byte_at hvs ha (j := 3) (by omega) mem v
  have b4 := store64_byte_at hvs ha (j := 4) (by omega) mem v
  have b5 := store64_byte_at hvs ha (j := 5) (by omega) mem v
  have b6 := store64_byte_at hvs ha (j := 6) (by omega) mem v
  have b7 := store64_byte_at hvs ha (j := 7) (by omega) mem v
  simp only [Nat.add_zero] at b0
  rw [b0, b1, show a + 1 + 1 = a + 2 by omega, b2, show a + 2 + 1 = a + 3 by omega, b3,
      show a + 3 + 1 = a + 4 by omega, b4, show a + 4 + 1 = a + 5 by omega, b5,
      show a + 5 + 1 = a + 6 by omega, b6, show a + 6 + 1 = a + 7 by omega, b7]

private theorem readBytes_store64_4 {cfg : SliceConfig} {k a : Nat}
    (hvs : ValidBootstrapSlice cfg k) (ha : a + 8 ≤ 2 ^ k)
    (mem : BlazeAarch64.Mem) (w : BitVec 32) :
    readBytes cfg (BlazeAarch64.store64 mem (sliceAddr cfg (BitVec.ofNat 64 a)) (w.zeroExtend 64)) a 4 =
    encodeWord32LE w := by
  have hext : ∀ pos : Nat, pos + 8 ≤ 32 →
      (w.zeroExtend 64).extractLsb' pos 8 = w.extractLsb' pos 8 := by
    intro pos hpos
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
    have hlt : pos + i < 32 := by omega
    have hlt64 : pos + i < 64 := by omega
    simp [hi, hlt, hlt64]
  simp only [readBytes, encodeWord32LE]
  have b0 := store64_byte_at hvs ha (j := 0) (by omega) mem (w.zeroExtend 64)
  have b1 := store64_byte_at hvs ha (j := 1) (by omega) mem (w.zeroExtend 64)
  have b2 := store64_byte_at hvs ha (j := 2) (by omega) mem (w.zeroExtend 64)
  have b3 := store64_byte_at hvs ha (j := 3) (by omega) mem (w.zeroExtend 64)
  simp only [Nat.add_zero] at b0
  rw [b0, b1, show a + 1 + 1 = a + 2 by omega, b2, show a + 2 + 1 = a + 3 by omega, b3,
      hext 0 (by omega), hext 8 (by omega), hext 16 (by omega), hext 24 (by omega)]

/-- Exact byte-list equivalence between our 15 64-bit header words and `BinFormat`'s
`emitElf64Ehdr (0x400078) ++ emitElf64Phdr totalBytes`! -/
private theorem elf64HeaderWords_eq_binFormat (totalBytes : UInt64) :
    u64LE (UInt64.ofBitVec ELF64_HDR_W0) ++
    u64LE (UInt64.ofBitVec ELF64_HDR_W1) ++
    u64LE (UInt64.ofBitVec ELF64_HDR_W2) ++
    u64LE (UInt64.ofBitVec ELF64_HDR_W3) ++
    u64LE (UInt64.ofBitVec ELF64_HDR_W4) ++
    u64LE (UInt64.ofBitVec ELF64_HDR_W5) ++
    u64LE (UInt64.ofBitVec ELF64_HDR_W6) ++
    u64LE (UInt64.ofBitVec ELF64_HDR_W7) ++
    u64LE (UInt64.ofBitVec ELF64_HDR_W8) ++
    u64LE (UInt64.ofBitVec ELF64_HDR_W9) ++
    u64LE (UInt64.ofBitVec ELF64_HDR_W10) ++
    u64LE (UInt64.ofBitVec ELF64_HDR_W11) ++
    u64LE totalBytes ++
    u64LE totalBytes ++
    u64LE (UInt64.ofBitVec ELF64_HDR_W14) =
    emitElf64Ehdr (elf64LoadVaddr + UInt64.ofNat elf64TextOffset + (0 : UInt32).toUInt64) ++
    emitElf64Phdr totalBytes := by
  have hpre :
      u64LE (UInt64.ofBitVec ELF64_HDR_W0) ++
      u64LE (UInt64.ofBitVec ELF64_HDR_W1) ++
      u64LE (UInt64.ofBitVec ELF64_HDR_W2) ++
      u64LE (UInt64.ofBitVec ELF64_HDR_W3) ++
      u64LE (UInt64.ofBitVec ELF64_HDR_W4) ++
      u64LE (UInt64.ofBitVec ELF64_HDR_W5) ++
      u64LE (UInt64.ofBitVec ELF64_HDR_W6) ++
      u64LE (UInt64.ofBitVec ELF64_HDR_W7) ++
      u64LE (UInt64.ofBitVec ELF64_HDR_W8) ++
      u64LE (UInt64.ofBitVec ELF64_HDR_W9) ++
      u64LE (UInt64.ofBitVec ELF64_HDR_W10) ++
      u64LE (UInt64.ofBitVec ELF64_HDR_W11) =
      emitElf64Ehdr (elf64LoadVaddr + UInt64.ofNat elf64TextOffset + (0 : UInt32).toUInt64) ++
      (u32LE PT_LOAD ++ u32LE PF_RX ++ u64LE 0 ++ u64LE elf64LoadVaddr ++ u64LE elf64LoadVaddr) := by
    decide
  have hpost : u64LE (UInt64.ofBitVec ELF64_HDR_W14) = u64LE 0x10000 := by decide
  unfold emitElf64Phdr
  rw [hpre, hpost]
  simp only [List.append_assoc]

/-! #### 3.4 Bit-Packing Proofs for `stmtEncodeArmInst` Across ALL 22 `RefCompiler` Instructions -/

private theorem nat_testBit_of_lt {n i : Nat} (h : n < 2 ^ i) : n.testBit i = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h, Nat.and_zero, bne_self_eq_false]

private theorem bv64_getLsbD_ge {w : Nat} (x : BitVec w) (i : Nat) (h : w ≤ i) :
    x.getLsbD i = false := by
  simp only [BitVec.getLsbD]
  exact nat_testBit_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))

private theorem zeroExtend_zeroExtend_le {w : Nat} (x : BitVec w) (hw : w ≤ 32) :
    (x.zeroExtend 32).zeroExtend 64 = x.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp [h32, bv64_getLsbD_ge x i (by omega)]

private theorem packIR0_extract {tag f0 f1 f2 f3 : BitVec 64}
    (ht : tag.toNat < 256) (h0 : f0.toNat < 32) (h1 : f1.toNat < 32)
    (h2 : f2.toNat < 32) (h3 : f3.toNat < 32) :
    (packIR0 tag f0 f1 f2 f3 &&& 0xFF#64) = tag ∧
    ((packIR0 tag f0 f1 f2 f3 >>> 8) &&& 0x1F#64) = f0 ∧
    ((packIR0 tag f0 f1 f2 f3 >>> 16) &&& 0x1F#64) = f1 ∧
    ((packIR0 tag f0 f1 f2 f3 >>> 24) &&& 0x1F#64) = f2 ∧
    ((packIR0 tag f0 f1 f2 f3 >>> 32) &&& 0x1F#64) = f3 := by
  have hbit : ∀ (x : BitVec 64) (lim : Nat), x.toNat < 2 ^ lim → ∀ i : Nat, lim ≤ i → x.getLsbD i = false := by
    intro x lim hlim i hi
    simp only [BitVec.getLsbD]
    exact nat_testBit_of_lt (Nat.lt_of_lt_of_le hlim (Nat.pow_le_pow_right (by omega) hi))
  have ht' : ∀ i, 8 ≤ i → tag.getLsbD i = false := fun i hi => hbit tag 8 (by omega) i hi
  have h0' : ∀ i, 5 ≤ i → f0.getLsbD i = false := fun i hi => hbit f0 5 (by omega) i hi
  have h1' : ∀ i, 5 ≤ i → f1.getLsbD i = false := fun i hi => hbit f1 5 (by omega) i hi
  have h2' : ∀ i, 5 ≤ i → f2.getLsbD i = false := fun i hi => hbit f2 5 (by omega) i hi
  have h3' : ∀ i, 5 ≤ i → f3.getLsbD i = false := fun i hi => hbit f3 5 (by omega) i hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h8 : i < 8
    · have hm : (0xFF#64 : BitVec 64).getLsbD i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      simp only [packIR0, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hm,
        show decide (i < 64) = true from decide_eq_true hi,
        show decide (i < 8) = true from decide_eq_true (by omega),
        show decide (i < 16) = true from decide_eq_true (by omega),
        show decide (i < 24) = true from decide_eq_true (by omega),
        show decide (i < 32) = true from decide_eq_true (by omega),
        Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, Bool.and_true]
    · have hm : (0xFF#64 : BitVec 64).getLsbD i = false := hbit 0xFF#64 8 (by decide) i (by omega)
      simp only [BitVec.getLsbD_and, hm, Bool.and_false, ht' i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h5 : i < 5
    · have hm : (0x1F#64 : BitVec 64).getLsbD i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
      simp only [packIR0, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, hm, ht' (8 + i) (by omega),
        show decide (8 + i < 64) = true from decide_eq_true (by omega),
        show decide (8 + i < 8) = false from decide_eq_false (by omega),
        show decide (8 + i < 16) = true from decide_eq_true (by omega),
        show decide (8 + i < 24) = true from decide_eq_true (by omega),
        show decide (8 + i < 32) = true from decide_eq_true (by omega),
        show 8 + i - 8 = i by omega,
        Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_and,
        Bool.false_or, Bool.or_false, Bool.and_true]
    · have hm : (0x1F#64 : BitVec 64).getLsbD i = false := hbit 0x1F#64 5 (by decide) i (by omega)
      simp only [BitVec.getLsbD_and, hm, Bool.and_false, h0' i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h5 : i < 5
    · have hm : (0x1F#64 : BitVec 64).getLsbD i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
      simp only [packIR0, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, hm, ht' (16 + i) (by omega), h0' (16 + i - 8) (by omega),
        show decide (16 + i < 64) = true from decide_eq_true (by omega),
        show decide (16 + i < 8) = false from decide_eq_false (by omega),
        show decide (16 + i < 16) = false from decide_eq_false (by omega),
        show decide (16 + i < 24) = true from decide_eq_true (by omega),
        show decide (16 + i < 32) = true from decide_eq_true (by omega),
        show 16 + i - 16 = i by omega,
        Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_and,
        Bool.false_or, Bool.or_false, Bool.and_true]
    · have hm : (0x1F#64 : BitVec 64).getLsbD i = false := hbit 0x1F#64 5 (by decide) i (by omega)
      simp only [BitVec.getLsbD_and, hm, Bool.and_false, h1' i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h5 : i < 5
    · have hm : (0x1F#64 : BitVec 64).getLsbD i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
      simp only [packIR0, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, hm, ht' (24 + i) (by omega), h0' (24 + i - 8) (by omega),
        h1' (24 + i - 16) (by omega),
        show decide (24 + i < 64) = true from decide_eq_true (by omega),
        show decide (24 + i < 8) = false from decide_eq_false (by omega),
        show decide (24 + i < 16) = false from decide_eq_false (by omega),
        show decide (24 + i < 24) = false from decide_eq_false (by omega),
        show decide (24 + i < 32) = true from decide_eq_true (by omega),
        show 24 + i - 24 = i by omega,
        Bool.not_false, Bool.not_true, Bool.true_and, Bool.and_false, Bool.false_and,
        Bool.false_or, Bool.or_false, Bool.and_true]
    · have hm : (0x1F#64 : BitVec 64).getLsbD i = false := hbit 0x1F#64 5 (by decide) i (by omega)
      simp only [BitVec.getLsbD_and, hm, Bool.and_false, h2' i (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h5 : i < 5
    · have hm : (0x1F#64 : BitVec 64).getLsbD i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> rfl
      simp only [packIR0, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, hm, ht' (32 + i) (by omega), h0' (32 + i - 8) (by omega),
        h1' (32 + i - 16) (by omega), h2' (32 + i - 24) (by omega),
        show decide (32 + i < 64) = true from decide_eq_true (by omega),
        show decide (32 + i < 8) = false from decide_eq_false (by omega),
        show decide (32 + i < 16) = false from decide_eq_false (by omega),
        show decide (32 + i < 24) = false from decide_eq_false (by omega),
        show decide (32 + i < 32) = false from decide_eq_false (by omega),
        show 32 + i - 32 = i by omega,
        Bool.not_false, Bool.true_and, Bool.and_false, Bool.false_or, Bool.and_true]
    · have hm : (0x1F#64 : BitVec 64).getLsbD i = false := hbit 0x1F#64 5 (by decide) i (by omega)
      simp only [BitVec.getLsbD_and, hm, Bool.and_false, h3' i (by omega)]

private theorem zeroExtend_or32 (a b : BitVec 32) :
    (a ||| b).zeroExtend 64 = a.zeroExtend 64 ||| b.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, hi, decide_true, Bool.true_and]

private theorem zeroExtend_shl32 {w : Nat} (x : BitVec w) (s : Nat) (hws : w + s ≤ 32) :
    (x.zeroExtend 32 <<< s).zeroExtend 64 = x.zeroExtend 64 <<< s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h32 : i < 32
  · by_cases hs : i < s
    · simp [h32, hs]
    · simp [h32, hs, show i - s < 32 by omega, show i - s < 64 by omega]
  · by_cases hs : i < s
    · simp [h32, hs]
    · have hfalse : x.getLsbD (i - s) = false := bv64_getLsbD_ge x (i - s) (by omega)
      simp [h32, hs, hfalse]

private theorem encRRR_zeroExtend (base : BitVec 32) (rd rn rm : BlazeAarch64.Reg) :
    (base ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32).zeroExtend 64 =
    base.zeroExtend 64 ||| (rm.zeroExtend 64 <<< 16) ||| (rn.zeroExtend 64 <<< 5) ||| rd.zeroExtend 64 := by
  rw [zeroExtend_or32, zeroExtend_or32, zeroExtend_or32,
      zeroExtend_shl32 rm 16 (by omega), zeroExtend_shl32 rn 5 (by omega),
      zeroExtend_zeroExtend_le rd (by omega)]

private theorem evalStmt_ifElse_lt_false (cfg : SliceConfig) (f : Nat) (st : ExecState)
    (v : VarId) (c1 c2 : BitVec 64) (t e : Stmt)
    (hv : st.env v = c1) (hcond : ((if c1.ult c2 then 1#64 else 0#64) != 0#64) = false) :
    evalStmt cfg (f + 1) st (.ifElse (.binary .ult (.var v) (.const c2)) t e) = evalStmt cfg f st e := by
  simp only [evalStmt, evalExpr, evalBinOp, hv, hcond, Bool.false_eq_true, ↓reduceIte]

private theorem evalStmt_ifElse_eq_false (cfg : SliceConfig) (f : Nat) (st : ExecState)
    (v : VarId) (c1 c2 : BitVec 64) (t e : Stmt)
    (hv : st.env v = c1) (hcond : ((if c1 == c2 then 1#64 else 0#64) != 0#64) = false) :
    evalStmt cfg (f + 1) st (.ifElse (.binary .eq (.var v) (.const c2)) t e) = evalStmt cfg f st e := by
  simp only [evalStmt, evalExpr, evalBinOp, hv, hcond, Bool.false_eq_true, ↓reduceIte]

private theorem evalStmt_ifElse_eq_true (cfg : SliceConfig) (f : Nat) (st : ExecState)
    (v : VarId) (c1 c2 : BitVec 64) (t e : Stmt)
    (hv : st.env v = c1) (hcond : ((if c1 == c2 then 1#64 else 0#64) != 0#64) = true) :
    evalStmt cfg (f + 1) st (.ifElse (.binary .eq (.var v) (.const c2)) t e) = evalStmt cfg f st t := by
  simp only [evalStmt, evalExpr, evalBinOp, hv, hcond, ↓reduceIte]

private theorem evalStmt_assign_step (cfg : SliceConfig) (f : Nat) (st : ExecState)
    (v : VarId) (rhs : Expr) :
    evalStmt cfg (f + 1) st (.assign v rhs) = some { st with env := st.env.update v (evalExpr cfg st rhs) } := rfl

private theorem some_update_eq {st : ExecState} {v : VarId} {a b : BitVec 64} (h : a = b) :
    some { st with env := st.env.update v a } = some { st with env := st.env.update v b } := by
  rw [h]

private theorem eval_stmtEncodeArmInst (cfg : SliceConfig) (fuel : Nat) (hfuel : 16 ≤ fuel)
    (st : ExecState) (inst : ArmInst) (href : isRefCompilerInst inst = true)
    (hw0 : st.env 5 = irWord0 inst) (hw1 : st.env 6 = irWord1 inst)
    (htag : st.env 7 = irWord0 inst &&& 0xFF#64) :
    evalStmt cfg fuel st stmtEncodeArmInst =
      some { st with env := st.env.update 8 ((AArch64.encode inst).zeroExtend 64) } := by
  have h16 : ∃ f, fuel = f + 16 := ⟨fuel - 16, by omega⟩
  rcases h16 with ⟨f, rfl⟩
  have hregLt : ∀ r : BlazeAarch64.Reg, (r.zeroExtend 64).toNat < 32 := fun r => by
    simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (Nat.lt_trans r.isLt (by decide))]; exact r.isLt
  have hcondLt : ∀ c : BlazeAarch64.Cond, (c.toBits.zeroExtend 64).toNat < 32 := fun c => by
    simp only [BitVec.toNat_setWidth]
    have hlt : c.toBits.toNat < 32 := Nat.lt_trans c.toBits.isLt (by decide)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]; exact hlt
  have hhwLt : ∀ hw : BitVec 2, (hw.zeroExtend 64).toNat < 32 := fun hw => by
    simp only [BitVec.toNat_setWidth]
    have hlt : hw.toNat < 32 := Nat.lt_trans hw.isLt (by decide)
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]; exact hlt
  have hs5  : (5#64  : BitVec 64).toNat % 64 = 5  := rfl
  have hs8  : (8#64  : BitVec 64).toNat % 64 = 8  := rfl
  have hs10 : (10#64 : BitVec 64).toNat % 64 = 10 := rfl
  have hs12 : (12#64 : BitVec 64).toNat % 64 = 12 := rfl
  have hs16 : (16#64 : BitVec 64).toNat % 64 = 16 := rfl
  have hs21 : (21#64 : BitVec 64).toNat % 64 = 21 := rfl
  have hs24 : (24#64 : BitVec 64).toNat % 64 = 24 := rfl
  have hs32 : (32#64 : BitVec 64).toNat % 64 = 32 := rfl
  have hExtract : ∀ (tag f0 f1 f2 f3 : BitVec 64),
      tag.toNat < 256 → f0.toNat < 32 → f1.toNat < 32 → f2.toNat < 32 → f3.toNat < 32 →
      st.env 5 = packIR0 tag f0 f1 f2 f3 →
      (irWord0 inst = packIR0 tag f0 f1 f2 f3) →
      evalExpr cfg st (.var 7) = tag ∧
      evalExpr cfg st eF0 = f0 ∧ evalExpr cfg st eF1 = f1 ∧
      evalExpr cfg st eF2 = f2 ∧ evalExpr cfg st eF3 = f3 := by
    intro tag f0 f1 f2 f3 ht h0 h1 h2 h3 he5 hir
    rcases packIR0_extract ht h0 h1 h2 h3 with ⟨et, e0, e1, e2, e3⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [evalExpr, htag, hir]; exact et
    · simp only [evalExpr, evalBinOp, eF0, he5, hs8]; exact e0
    · simp only [evalExpr, evalBinOp, eF1, he5, hs16]; exact e1
    · simp only [evalExpr, evalBinOp, eF2, he5, hs24]; exact e2
    · simp only [evalExpr, evalBinOp, eF3, he5, hs32]; exact e3
  have hRRR_step : ∀ (base : BitVec 32) (rd rn rm : BlazeAarch64.Reg),
      st.env 5 = packIR0 (st.env 7) (rd.zeroExtend 64) (rn.zeroExtend 64) (rm.zeroExtend 64) 0#64 →
      (st.env 7).toNat < 256 →
      evalExpr cfg { st with env := st.env.update 8 (base.zeroExtend 64) }
        (.binary .or (.binary .or (.binary .or (.var 8) (.binary .shl eF2 (.const 16#64)))
                                  (.binary .shl eF1 (.const 5#64))) eF0) =
      (base ||| (rm.zeroExtend 32 <<< 16) ||| (rn.zeroExtend 32 <<< 5) ||| rd.zeroExtend 32).zeroExtend 64 := by
    intro base rd rn rm he5 ht
    rcases packIR0_extract (f3 := 0#64) ht (hregLt rd) (hregLt rn) (hregLt rm) (by decide) with ⟨_, e0, e1, e2, _⟩
    simp only [evalExpr, evalBinOp, eF0, eF1, eF2, Env.update, show (8 == 8) = true by decide,
      show (5 == 8) = false by decide, Bool.false_eq_true, ↓reduceIte, he5, hs5, hs8, hs16, hs24]
    rw [e0, e1, e2, ← encRRR_zeroExtend base rd rn rm]
  cases inst with
  | addReg rd rn rm =>
    rcases hExtract 0#64 _ _ _ _ (by decide) (hregLt rd) (hregLt rn) (hregLt rm) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 0#64 := et
    simp only [stmtEncodeArmInst, evalStmt, evalExpr, evalBinOp, ht7]
    have hupd := hRRR_step 0x8B000000#32 rd rn rm (by rw [ht7]; exact hw0) (by rw [ht7]; decide)
    simp only [evalExpr, evalBinOp, Env.update] at hupd ⊢
    change some { st with env := (st.env.update 8 0x8B000000#64).update 8 _ } = _
    rw [show ((st.env.update 8 0x8B000000#64).update 8 _) = st.env.update 8 ((AArch64.encode (.addReg rd rn rm)).zeroExtend 64) by
      funext y; simp only [Env.update]; by_cases hy : y == 8
      · simp only [hy, ↓reduceIte]; exact hupd
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]]
  | subReg rd rn rm =>
    rcases hExtract 1#64 _ _ _ _ (by decide) (hregLt rd) (hregLt rn) (hregLt rm) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 1#64 := et
    simp only [stmtEncodeArmInst, evalStmt, evalExpr, evalBinOp, ht7]
    have hupd := hRRR_step 0xCB000000#32 rd rn rm (by rw [ht7]; exact hw0) (by rw [ht7]; decide)
    change some { st with env := (st.env.update 8 0xCB000000#64).update 8 _ } = _
    rw [show ((st.env.update 8 0xCB000000#64).update 8 _) = st.env.update 8 ((AArch64.encode (.subReg rd rn rm)).zeroExtend 64) by
      funext y; simp only [Env.update]; by_cases hy : y == 8
      · simp only [hy, ↓reduceIte]; exact hupd
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]]
  | subsReg rd rn rm =>
    rcases hExtract 2#64 _ _ _ _ (by decide) (hregLt rd) (hregLt rn) (hregLt rm) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 2#64 := et
    simp only [stmtEncodeArmInst, evalStmt, evalExpr, evalBinOp, ht7]
    have hupd := hRRR_step 0xEB000000#32 rd rn rm (by rw [ht7]; exact hw0) (by rw [ht7]; decide)
    change some { st with env := (st.env.update 8 0xEB000000#64).update 8 _ } = _
    rw [show ((st.env.update 8 0xEB000000#64).update 8 _) = st.env.update 8 ((AArch64.encode (.subsReg rd rn rm)).zeroExtend 64) by
      funext y; simp only [Env.update]; by_cases hy : y == 8
      · simp only [hy, ↓reduceIte]; exact hupd
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]]
  | andReg rd rn rm =>
    rcases hExtract 3#64 _ _ _ _ (by decide) (hregLt rd) (hregLt rn) (hregLt rm) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 3#64 := et
    simp only [stmtEncodeArmInst, evalStmt, evalExpr, evalBinOp, ht7]
    have hupd := hRRR_step 0x8A000000#32 rd rn rm (by rw [ht7]; exact hw0) (by rw [ht7]; decide)
    change some { st with env := (st.env.update 8 0x8A000000#64).update 8 _ } = _
    rw [show ((st.env.update 8 0x8A000000#64).update 8 _) = st.env.update 8 ((AArch64.encode (.andReg rd rn rm)).zeroExtend 64) by
      funext y; simp only [Env.update]; by_cases hy : y == 8
      · simp only [hy, ↓reduceIte]; exact hupd
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]]
  | orrReg rd rn rm =>
    rcases hExtract 4#64 _ _ _ _ (by decide) (hregLt rd) (hregLt rn) (hregLt rm) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 4#64 := et
    simp only [stmtEncodeArmInst, evalStmt, evalExpr, evalBinOp, ht7]
    have hupd := hRRR_step 0xAA000000#32 rd rn rm (by rw [ht7]; exact hw0) (by rw [ht7]; decide)
    change some { st with env := (st.env.update 8 0xAA000000#64).update 8 _ } = _
    rw [show ((st.env.update 8 0xAA000000#64).update 8 _) = st.env.update 8 ((AArch64.encode (.orrReg rd rn rm)).zeroExtend 64) by
      funext y; simp only [Env.update]; by_cases hy : y == 8
      · simp only [hy, ↓reduceIte]; exact hupd
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]]
  | eorReg rd rn rm =>
    rcases hExtract 5#64 _ _ _ _ (by decide) (hregLt rd) (hregLt rn) (hregLt rm) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 5#64 := et
    simp only [stmtEncodeArmInst, evalStmt, evalExpr, evalBinOp, ht7]
    have hupd := hRRR_step 0xCA000000#32 rd rn rm (by rw [ht7]; exact hw0) (by rw [ht7]; decide)
    change some { st with env := (st.env.update 8 0xCA000000#64).update 8 _ } = _
    rw [show ((st.env.update 8 0xCA000000#64).update 8 _) = st.env.update 8 ((AArch64.encode (.eorReg rd rn rm)).zeroExtend 64) by
      funext y; simp only [Env.update]; by_cases hy : y == 8
      · simp only [hy, ↓reduceIte]; exact hupd
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]]
  | lslv rd rn rm =>
    rcases hExtract 6#64 _ _ _ _ (by decide) (hregLt rd) (hregLt rn) (hregLt rm) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 6#64 := et
    simp only [stmtEncodeArmInst, evalStmt, evalExpr, evalBinOp, ht7]
    have hupd := hRRR_step 0x9AC02000#32 rd rn rm (by rw [ht7]; exact hw0) (by rw [ht7]; decide)
    change some { st with env := (st.env.update 8 0x9AC02000#64).update 8 _ } = _
    rw [show ((st.env.update 8 0x9AC02000#64).update 8 _) = st.env.update 8 ((AArch64.encode (.lslv rd rn rm)).zeroExtend 64) by
      funext y; simp only [Env.update]; by_cases hy : y == 8
      · simp only [hy, ↓reduceIte]; exact hupd
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]]
  | lsrv rd rn rm =>
    rcases hExtract 7#64 _ _ _ _ (by decide) (hregLt rd) (hregLt rn) (hregLt rm) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 7#64 := et
    simp only [stmtEncodeArmInst, evalStmt, evalExpr, evalBinOp, ht7]
    have hupd := hRRR_step 0x9AC02400#32 rd rn rm (by rw [ht7]; exact hw0) (by rw [ht7]; decide)
    change some { st with env := (st.env.update 8 0x9AC02400#64).update 8 _ } = _
    rw [show ((st.env.update 8 0x9AC02400#64).update 8 _) = st.env.update 8 ((AArch64.encode (.lsrv rd rn rm)).zeroExtend 64) by
      funext y; simp only [Env.update]; by_cases hy : y == 8
      · simp only [hy, ↓reduceIte]; exact hupd
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]]
  | ldrReg64 rt rn rm =>
    rcases hExtract 8#64 _ _ _ _ (by decide) (hregLt rt) (hregLt rn) (hregLt rm) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 8#64 := et
    simp only [stmtEncodeArmInst, evalStmt, evalExpr, evalBinOp, ht7]
    have hupd := hRRR_step 0xF8606800#32 rt rn rm (by rw [ht7]; exact hw0) (by rw [ht7]; decide)
    change some { st with env := (st.env.update 8 0xF8606800#64).update 8 _ } = _
    rw [show ((st.env.update 8 0xF8606800#64).update 8 _) = st.env.update 8 ((AArch64.encode (.ldrReg64 rt rn rm)).zeroExtend 64) by
      funext y; simp only [Env.update]; by_cases hy : y == 8
      · simp only [hy, ↓reduceIte]; exact hupd
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]]
  | strReg64 rt rn rm =>
    rcases hExtract 9#64 _ _ _ _ (by decide) (hregLt rt) (hregLt rn) (hregLt rm) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 9#64 := et
    simp only [stmtEncodeArmInst, evalStmt, evalExpr, evalBinOp, ht7]
    have hupd := hRRR_step 0xF8206800#32 rt rn rm (by rw [ht7]; exact hw0) (by rw [ht7]; decide)
    change some { st with env := (st.env.update 8 0xF8206800#64).update 8 _ } = _
    rw [show ((st.env.update 8 0xF8206800#64).update 8 _) = st.env.update 8 ((AArch64.encode (.strReg64 rt rn rm)).zeroExtend 64) by
      funext y; simp only [Env.update]; by_cases hy : y == 8
      · simp only [hy, ↓reduceIte]; exact hupd
      · simp only [hy, Bool.false_eq_true, ↓reduceIte]]
  | btiC =>
    rcases hExtract 10#64 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 10#64 := et
    unfold stmtEncodeArmInst
    rw [evalStmt_ifElse_lt_false cfg (f + 15) st 7 10#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_true cfg (f + 14) st 7 10#64 10#64 _ _ ht7 (by decide),
        evalStmt_assign_step]
    rfl
  | msrSsbs val =>
    cases val with
    | true => cases href
    | false =>
      rcases hExtract 11#64 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
      have ht7 : st.env 7 = 11#64 := et
      unfold stmtEncodeArmInst
      rw [evalStmt_ifElse_lt_false cfg (f + 15) st 7 11#64 10#64 _ _ ht7 (by decide),
          evalStmt_ifElse_eq_false cfg (f + 14) st 7 11#64 10#64 _ _ ht7 (by decide),
          evalStmt_ifElse_eq_true cfg (f + 13) st 7 11#64 11#64 _ _ ht7 (by decide),
          evalStmt_assign_step]
      rfl
  | movz rd imm16 hw =>
    rcases hExtract 12#64 _ _ _ _ (by decide) (hregLt rd) (by decide) (by decide) (hhwLt hw) hw0 rfl with ⟨et, e0, _, _, e3⟩
    have ht7 : st.env 7 = 12#64 := et
    unfold stmtEncodeArmInst
    rw [evalStmt_ifElse_lt_false cfg (f + 15) st 7 12#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 14) st 7 12#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 13) st 7 12#64 11#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_true cfg (f + 12) st 7 12#64 12#64 _ _ ht7 (by decide),
        evalStmt_assign_step]
    apply some_update_eq
    simp only [evalExpr, evalBinOp]
    rw [show evalExpr cfg st eF0 = rd.zeroExtend 64 from e0,
        show evalExpr cfg st eF3 = hw.zeroExtend 64 from e3, hw1, hs21, hs5]
    simp only [irWord1, AArch64.encode, encInst, encMovz]
    rw [zeroExtend_or32, zeroExtend_or32, zeroExtend_or32,
        zeroExtend_shl32 hw 21 (by omega), zeroExtend_shl32 imm16 5 (by omega),
        zeroExtend_zeroExtend_le rd (by omega)]
    rfl
  | movk rd imm16 hw =>
    rcases hExtract 13#64 _ _ _ _ (by decide) (hregLt rd) (by decide) (by decide) (hhwLt hw) hw0 rfl with ⟨et, e0, _, _, e3⟩
    have ht7 : st.env 7 = 13#64 := et
    unfold stmtEncodeArmInst
    rw [evalStmt_ifElse_lt_false cfg (f + 15) st 7 13#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 14) st 7 13#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 13) st 7 13#64 11#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 12) st 7 13#64 12#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_true cfg (f + 11) st 7 13#64 13#64 _ _ ht7 (by decide),
        evalStmt_assign_step]
    apply some_update_eq
    simp only [evalExpr, evalBinOp]
    rw [show evalExpr cfg st eF0 = rd.zeroExtend 64 from e0,
        show evalExpr cfg st eF3 = hw.zeroExtend 64 from e3, hw1, hs21, hs5]
    simp only [irWord1, AArch64.encode, encInst, encMovk]
    rw [zeroExtend_or32, zeroExtend_or32, zeroExtend_or32,
        zeroExtend_shl32 hw 21 (by omega), zeroExtend_shl32 imm16 5 (by omega),
        zeroExtend_zeroExtend_le rd (by omega)]
    rfl
  | subsImm rd rn imm12 lsl12 =>
    cases lsl12 with
    | true => cases href
    | false =>
      rcases hExtract 14#64 _ _ _ _ (by decide) (hregLt rd) (hregLt rn) (by decide) (by decide) hw0 rfl with ⟨et, e0, e1, _, _⟩
      have ht7 : st.env 7 = 14#64 := et
      unfold stmtEncodeArmInst
      rw [evalStmt_ifElse_lt_false cfg (f + 15) st 7 14#64 10#64 _ _ ht7 (by decide),
          evalStmt_ifElse_eq_false cfg (f + 14) st 7 14#64 10#64 _ _ ht7 (by decide),
          evalStmt_ifElse_eq_false cfg (f + 13) st 7 14#64 11#64 _ _ ht7 (by decide),
          evalStmt_ifElse_eq_false cfg (f + 12) st 7 14#64 12#64 _ _ ht7 (by decide),
          evalStmt_ifElse_eq_false cfg (f + 11) st 7 14#64 13#64 _ _ ht7 (by decide),
          evalStmt_ifElse_eq_true cfg (f + 10) st 7 14#64 14#64 _ _ ht7 (by decide),
          evalStmt_assign_step]
      apply some_update_eq
      simp only [evalExpr, evalBinOp]
      rw [show evalExpr cfg st eF0 = rd.zeroExtend 64 from e0,
          show evalExpr cfg st eF1 = rn.zeroExtend 64 from e1, hw1, hs10, hs5]
      simp only [irWord1, AArch64.encode, encInst, encSubsImm, Bool.false_eq_true, ↓reduceIte]
      have hz : (0xF1000000#32 ||| (0#32 <<< 22)) = 0xF1000000#32 := by decide
      rw [hz, zeroExtend_or32, zeroExtend_or32, zeroExtend_or32,
          zeroExtend_shl32 imm12 10 (by omega), zeroExtend_shl32 rn 5 (by omega),
          zeroExtend_zeroExtend_le rd (by omega)]
      rfl
  | madd rd rn rm ra =>
    rcases hExtract 15#64 _ _ _ _ (by decide) (hregLt rd) (hregLt rn) (hregLt rm) (hregLt ra) hw0 rfl with ⟨et, e0, e1, e2, e3⟩
    have ht7 : st.env 7 = 15#64 := et
    unfold stmtEncodeArmInst
    rw [evalStmt_ifElse_lt_false cfg (f + 15) st 7 15#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 14) st 7 15#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 13) st 7 15#64 11#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 12) st 7 15#64 12#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 11) st 7 15#64 13#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 10) st 7 15#64 14#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_true cfg (f + 9) st 7 15#64 15#64 _ _ ht7 (by decide),
        evalStmt_assign_step]
    apply some_update_eq
    simp only [evalExpr, evalBinOp]
    rw [show evalExpr cfg st eF0 = rd.zeroExtend 64 from e0,
        show evalExpr cfg st eF1 = rn.zeroExtend 64 from e1,
        show evalExpr cfg st eF2 = rm.zeroExtend 64 from e2,
        show evalExpr cfg st eF3 = ra.zeroExtend 64 from e3, hs16, hs10, hs5]
    simp only [AArch64.encode, encInst, encMadd]
    rw [zeroExtend_or32, zeroExtend_or32, zeroExtend_or32, zeroExtend_or32,
        zeroExtend_shl32 rm 16 (by omega), zeroExtend_shl32 ra 10 (by omega),
        zeroExtend_shl32 rn 5 (by omega), zeroExtend_zeroExtend_le rd (by omega)]
    rfl
  | csel rd rn rm cond =>
    rcases hExtract 16#64 _ _ _ _ (by decide) (hregLt rd) (hregLt rn) (hregLt rm) (hcondLt cond) hw0 rfl with ⟨et, e0, e1, e2, e3⟩
    have ht7 : st.env 7 = 16#64 := et
    unfold stmtEncodeArmInst
    rw [evalStmt_ifElse_lt_false cfg (f + 15) st 7 16#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 14) st 7 16#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 13) st 7 16#64 11#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 12) st 7 16#64 12#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 11) st 7 16#64 13#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 10) st 7 16#64 14#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 9) st 7 16#64 15#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_true cfg (f + 8) st 7 16#64 16#64 _ _ ht7 (by decide),
        evalStmt_assign_step]
    apply some_update_eq
    simp only [evalExpr, evalBinOp]
    rw [show evalExpr cfg st eF0 = rd.zeroExtend 64 from e0,
        show evalExpr cfg st eF1 = rn.zeroExtend 64 from e1,
        show evalExpr cfg st eF2 = rm.zeroExtend 64 from e2,
        show evalExpr cfg st eF3 = cond.toBits.zeroExtend 64 from e3, hs16, hs12, hs5]
    simp only [AArch64.encode, encInst, encCsel]
    rw [zeroExtend_or32, zeroExtend_or32, zeroExtend_or32, zeroExtend_or32,
        zeroExtend_shl32 rm 16 (by omega), zeroExtend_shl32 cond.toBits 12 (by omega),
        zeroExtend_shl32 rn 5 (by omega), zeroExtend_zeroExtend_le rd (by omega)]
    rfl
  | cbz rt imm19 =>
    rcases hExtract 17#64 _ _ _ _ (by decide) (hregLt rt) (by decide) (by decide) (by decide) hw0 rfl with ⟨et, e0, _, _, _⟩
    have ht7 : st.env 7 = 17#64 := et
    unfold stmtEncodeArmInst
    rw [evalStmt_ifElse_lt_false cfg (f + 15) st 7 17#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 14) st 7 17#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 13) st 7 17#64 11#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 12) st 7 17#64 12#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 11) st 7 17#64 13#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 10) st 7 17#64 14#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 9) st 7 17#64 15#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 8) st 7 17#64 16#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_true cfg (f + 7) st 7 17#64 17#64 _ _ ht7 (by decide),
        evalStmt_assign_step]
    apply some_update_eq
    simp only [evalExpr, evalBinOp]
    rw [show evalExpr cfg st eF0 = rt.zeroExtend 64 from e0, hw1, hs5]
    simp only [irWord1, AArch64.encode, encInst, encCbz]
    rw [zeroExtend_or32, zeroExtend_or32,
        zeroExtend_shl32 imm19 5 (by omega), zeroExtend_zeroExtend_le rt (by omega)]
    rfl
  | b imm26 =>
    rcases hExtract 18#64 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 18#64 := et
    unfold stmtEncodeArmInst
    rw [evalStmt_ifElse_lt_false cfg (f + 15) st 7 18#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 14) st 7 18#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 13) st 7 18#64 11#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 12) st 7 18#64 12#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 11) st 7 18#64 13#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 10) st 7 18#64 14#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 9) st 7 18#64 15#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 8) st 7 18#64 16#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 7) st 7 18#64 17#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_true cfg (f + 6) st 7 18#64 18#64 _ _ ht7 (by decide),
        evalStmt_assign_step]
    apply some_update_eq
    simp only [evalExpr, evalBinOp]
    rw [hw1]
    simp only [irWord1, AArch64.encode, encInst, encB]
    rw [zeroExtend_or32, zeroExtend_zeroExtend_le imm26 (by omega)]
    rfl
  | bCond cond imm19 =>
    rcases hExtract 19#64 _ _ _ _ (by decide) (hcondLt cond) (by decide) (by decide) (by decide) hw0 rfl with ⟨et, e0, _, _, _⟩
    have ht7 : st.env 7 = 19#64 := et
    unfold stmtEncodeArmInst
    rw [evalStmt_ifElse_lt_false cfg (f + 15) st 7 19#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 14) st 7 19#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 13) st 7 19#64 11#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 12) st 7 19#64 12#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 11) st 7 19#64 13#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 10) st 7 19#64 14#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 9) st 7 19#64 15#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 8) st 7 19#64 16#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 7) st 7 19#64 17#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 6) st 7 19#64 18#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_true cfg (f + 5) st 7 19#64 19#64 _ _ ht7 (by decide),
        evalStmt_assign_step]
    apply some_update_eq
    simp only [evalExpr, evalBinOp]
    rw [show evalExpr cfg st eF0 = cond.toBits.zeroExtend 64 from e0, hw1, hs5]
    simp only [irWord1, AArch64.encode, encInst, encBCond]
    rw [zeroExtend_or32, zeroExtend_or32,
        zeroExtend_shl32 imm19 5 (by omega), zeroExtend_zeroExtend_le cond.toBits (by omega)]
    rfl
  | ret rn =>
    rcases hExtract 20#64 _ _ _ _ (by decide) (by decide) (hregLt rn) (by decide) (by decide) hw0 rfl with ⟨et, _, e1, _, _⟩
    have ht7 : st.env 7 = 20#64 := et
    unfold stmtEncodeArmInst
    rw [evalStmt_ifElse_lt_false cfg (f + 15) st 7 20#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 14) st 7 20#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 13) st 7 20#64 11#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 12) st 7 20#64 12#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 11) st 7 20#64 13#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 10) st 7 20#64 14#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 9) st 7 20#64 15#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 8) st 7 20#64 16#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 7) st 7 20#64 17#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 6) st 7 20#64 18#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 5) st 7 20#64 19#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_true cfg (f + 4) st 7 20#64 20#64 _ _ ht7 (by decide),
        evalStmt_assign_step]
    apply some_update_eq
    simp only [evalExpr, evalBinOp]
    rw [show evalExpr cfg st eF1 = rn.zeroExtend 64 from e1, hs5]
    simp only [AArch64.encode, encInst, encRetReg]
    rw [zeroExtend_or32, zeroExtend_shl32 rn 5 (by omega)]
    rfl
  | brk imm16 =>
    rcases hExtract 21#64 _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) hw0 rfl with ⟨et, _, _, _, _⟩
    have ht7 : st.env 7 = 21#64 := et
    unfold stmtEncodeArmInst
    rw [evalStmt_ifElse_lt_false cfg (f + 15) st 7 21#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 14) st 7 21#64 10#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 13) st 7 21#64 11#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 12) st 7 21#64 12#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 11) st 7 21#64 13#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 10) st 7 21#64 14#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 9) st 7 21#64 15#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 8) st 7 21#64 16#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 7) st 7 21#64 17#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 6) st 7 21#64 18#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 5) st 7 21#64 19#64 _ _ ht7 (by decide),
        evalStmt_ifElse_eq_false cfg (f + 4) st 7 21#64 20#64 _ _ ht7 (by decide),
        evalStmt_assign_step]
    apply some_update_eq
    simp only [evalExpr, evalBinOp]
    rw [hw1, hs5]
    simp only [irWord1, AArch64.encode, encInst, encBrk]
    rw [zeroExtend_or32, zeroExtend_shl32 imm16 5 (by omega)]
    rfl
  | addImm _ _ _ _ | addsImm _ _ _ _ | subImm _ _ _ _ | addsReg _ _ _ | asrv _ _ _
  | udiv _ _ _ | sdiv _ _ _ | ldrImm64 _ _ _ | strImm64 _ _ _ | ldrbImm _ _ _
  | strbImm _ _ _ | stpPre64 _ _ _ _ | ldpPost64 _ _ _ _ | stpOff64 _ _ _ _
  | ldpOff64 _ _ _ _ | bl _ | cbnz _ _ | br _ | blr _ | nop | csdb | sb =>
    cases href

/-! #### 3.5 Universal Semantic Bootstrap Equivalence (`stage1_equiv_refCompile`) -/

/-- Memory predicate asserting symbolic IR records `insts` are loaded contiguously at `[inPtr, inPtr + 16 * insts.length)`. -/
def IRRecordsAt (cfg : SliceConfig) (mem : BlazeAarch64.Mem) (inPtr : Nat) : List ArmInst → Prop
  | [] => True
  | inst :: rest =>
    BlazeAarch64.load64 mem (sliceAddr cfg (BitVec.ofNat 64 inPtr)) = irWord0 inst ∧
    BlazeAarch64.load64 mem (sliceAddr cfg (BitVec.ofNat 64 (inPtr + 8))) = irWord1 inst ∧
    IRRecordsAt cfg mem (inPtr + 16) rest

private theorem irRecordsAt_store64_disjoint {cfg : SliceConfig} {k a : Nat}
    (hvs : ValidBootstrapSlice cfg k) (ha : a + 8 ≤ 2 ^ k)
    (mem : BlazeAarch64.Mem) (v : BitVec 64) :
    ∀ (inPtr : Nat) (insts : List ArmInst),
      inPtr + 16 * insts.length ≤ a →
      IRRecordsAt cfg mem inPtr insts →
      IRRecordsAt cfg (BlazeAarch64.store64 mem (sliceAddr cfg (BitVec.ofNat 64 a)) v) inPtr insts
  | _, [], _, _ => trivial
  | inPtr, inst :: rest, hbound, ⟨h0, h1, hrest⟩ => by
    simp only [List.length_cons] at hbound
    refine ⟨?_, ?_, irRecordsAt_store64_disjoint hvs ha mem v (inPtr + 16) rest (by omega) hrest⟩
    · rw [load64_store64_disjoint hvs ha (by omega) (Or.inl (by omega))]; exact h0
    · rw [load64_store64_disjoint hvs ha (by omega) (Or.inl (by omega))]; exact h1

private def isLoopFree : Stmt → Bool
  | .skip | .letBind _ _ | .assign _ _ | .store64 _ _ => true
  | .seq a b => isLoopFree a && isLoopFree b
  | .ifElse _ t f => isLoopFree t && isLoopFree f
  | .whileLoop _ _ => false

private theorem execBackEdges_of_isLoopFree (cfg : SliceConfig) :
    ∀ (fuel : Nat) (st : ExecState) (s : Stmt),
      isLoopFree s = true → execBackEdges cfg fuel st s = 0
  | 0, _, _, _ => rfl
  | fuel + 1, st, s, h => by
    cases s with
    | skip | letBind _ _ | assign _ _ | store64 _ _ => rfl
    | seq a b =>
      simp only [isLoopFree, Bool.and_eq_true] at h
      simp only [execBackEdges, execBackEdges_of_isLoopFree cfg fuel st a h.1, Nat.zero_add]
      cases evalStmt cfg fuel st a with
      | none => rfl
      | some st1 => exact execBackEdges_of_isLoopFree cfg fuel st1 b h.2
    | ifElse c t f =>
      simp only [isLoopFree, Bool.and_eq_true] at h
      simp only [execBackEdges]
      split
      · exact execBackEdges_of_isLoopFree cfg fuel st t h.1
      · exact execBackEdges_of_isLoopFree cfg fuel st f h.2
    | whileLoop _ _ => cases h

private theorem evalStmt_seq_step (cfg : SliceConfig) (f : Nat) (st st1 : ExecState)
    (a b : Stmt) (ha : evalStmt cfg f st a = some st1) :
    evalStmt cfg (f + 1) st (.seq a b) = evalStmt cfg f st1 b := by
  simp only [evalStmt, ha]

private theorem execBackEdges_seq_step (cfg : SliceConfig) (f : Nat) (st st1 : ExecState)
    (a b : Stmt) (ha : evalStmt cfg f st a = some st1) :
    execBackEdges cfg (f + 1) st (.seq a b) = execBackEdges cfg f st a + execBackEdges cfg f st1 b := by
  simp only [execBackEdges, ha]

private theorem evalStmt_while_true (cfg : SliceConfig) (f : Nat) (st st1 : ExecState)
    (c : Expr) (body : Stmt)
    (hc : (evalExpr cfg st c != 0#64) = true) (hb : evalStmt cfg f st body = some st1) :
    evalStmt cfg (f + 1) st (.whileLoop c body) = evalStmt cfg f st1 (.whileLoop c body) := by
  simp only [evalStmt, hc, ↓reduceIte, hb]

private theorem execBackEdges_while_true (cfg : SliceConfig) (f : Nat) (st st1 : ExecState)
    (c : Expr) (body : Stmt)
    (hc : (evalExpr cfg st c != 0#64) = true) (hb : evalStmt cfg f st body = some st1) :
    execBackEdges cfg (f + 1) st (.whileLoop c body) =
      execBackEdges cfg f st body + 1 + execBackEdges cfg f st1 (.whileLoop c body) := by
  simp only [execBackEdges, hc, ↓reduceIte, hb]

private theorem evalStmt_store64_step (cfg : SliceConfig) (f : Nat) (st : ExecState)
    (addr val : Expr) :
    evalStmt cfg (f + 1) st (.store64 addr val) =
      some ⟨st.env, BlazeAarch64.store64 st.mem (sliceAddr cfg (evalExpr cfg st addr)) (evalExpr cfg st val)⟩ := rfl

private theorem evalStmt_seq_letBind (cfg : SliceConfig) (f : Nat) (st : ExecState)
    (v : VarId) (e : Expr) (rest : Stmt) :
    evalStmt cfg (f + 1) st (.seq (.letBind v e) rest) =
      evalStmt cfg f ⟨st.env.update v (evalExpr cfg st e), st.mem⟩ rest := by
  cases f <;> rfl

private theorem evalStmt_seq_assign (cfg : SliceConfig) (f : Nat) (st : ExecState)
    (v : VarId) (e : Expr) (rest : Stmt) :
    evalStmt cfg (f + 1) st (.seq (.assign v e) rest) =
      evalStmt cfg f ⟨st.env.update v (evalExpr cfg st e), st.mem⟩ rest := by
  cases f <;> rfl

private theorem evalStmt_seq_store64 (cfg : SliceConfig) (f : Nat) (st : ExecState)
    (addr val : Expr) (rest : Stmt) :
    evalStmt cfg (f + 1) st (.seq (.store64 addr val) rest) =
      evalStmt cfg f ⟨st.env, BlazeAarch64.store64 st.mem (sliceAddr cfg (evalExpr cfg st addr)) (evalExpr cfg st val)⟩ rest := by
  cases f <;> rfl

private theorem eval_stmtEmitElf64Header (cfg : SliceConfig) (k : Nat) (hvs : ValidBootstrapSlice cfg k)
    (fuel : Nat) (hfuel : 20 ≤ fuel) (st : ExecState) (inPtr n outPtr : Nat)
    (_h0 : st.env 0 = BitVec.ofNat 64 inPtr)
    (h1 : st.env 1 = BitVec.ofNat 64 n)
    (h2 : st.env 2 = BitVec.ofNat 64 outPtr)
    (hdisj : inPtr + 16 * n ≤ outPtr)
    (hout : outPtr + 120 + 4 * n + 4 ≤ 2 ^ k)
    (insts : List ArmInst) (hlen : insts.length = n) (hir : IRRecordsAt cfg st.mem inPtr insts) :
    ∃ mem1,
      evalStmt cfg fuel st stmtEmitElf64Header =
        some ⟨st.env.update 4 (BitVec.ofNat 64 (120 + 4 * n)), mem1⟩ ∧
      execBackEdges cfg fuel st stmtEmitElf64Header = 0 ∧
      IRRecordsAt cfg mem1 inPtr insts ∧
      readBytes cfg mem1 outPtr 120 =
        emitElf64Ehdr (elf64LoadVaddr + UInt64.ofNat elf64TextOffset + (0 : UInt32).toUInt64) ++
        emitElf64Phdr (UInt64.ofNat (120 + 4 * n)) := by
  have hf : ∃ f, fuel = f + 20 := ⟨fuel - 20, by omega⟩
  rcases hf with ⟨f, rfl⟩
  have hn64 : 120 + 4 * n < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega : 120 + 4 * n ≤ 2 ^ k) (Nat.pow_lt_pow_right (by omega) hvs.1)
  have htot : (120#64 : BitVec 64) + (BitVec.ofNat 64 n <<< ((2#64 : BitVec 64).toNat % 64)) =
      BitVec.ofNat 64 (120 + 4 * n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 120 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : n * 4 < 2 ^ 64), Nat.mod_eq_of_lt hn64]
    omega
  -- Evaluate the 16 sequential statements linearly without deep simp/rfl blowup
  let totBV : BitVec 64 := BitVec.ofNat 64 (120 + 4 * n)
  let env1 := st.env.update 4 totBV
  have henv2 : env1 2 = BitVec.ofNat 64 outPtr := by
    simp [env1, Env.update, h2]
  have henv4 : env1 4 = totBV := by
    simp [env1, Env.update]
  let m0  := BlazeAarch64.store64 st.mem (sliceAddr cfg (BitVec.ofNat 64 outPtr)) ELF64_HDR_W0
  let m1  := BlazeAarch64.store64 m0  (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 8)))   ELF64_HDR_W1
  let m2  := BlazeAarch64.store64 m1  (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 16)))  ELF64_HDR_W2
  let m3  := BlazeAarch64.store64 m2  (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 24)))  ELF64_HDR_W3
  let m4  := BlazeAarch64.store64 m3  (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 32)))  ELF64_HDR_W4
  let m5  := BlazeAarch64.store64 m4  (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 40)))  ELF64_HDR_W5
  let m6  := BlazeAarch64.store64 m5  (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 48)))  ELF64_HDR_W6
  let m7  := BlazeAarch64.store64 m6  (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 56)))  ELF64_HDR_W7
  let m8  := BlazeAarch64.store64 m7  (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 64)))  ELF64_HDR_W8
  let m9  := BlazeAarch64.store64 m8  (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 72)))  ELF64_HDR_W9
  let m10 := BlazeAarch64.store64 m9  (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 80)))  ELF64_HDR_W10
  let m11 := BlazeAarch64.store64 m10 (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 88)))  ELF64_HDR_W11
  let m12 := BlazeAarch64.store64 m11 (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 96)))  totBV
  let m13 := BlazeAarch64.store64 m12 (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 104))) totBV
  let m14 := BlazeAarch64.store64 m13 (sliceAddr cfg (BitVec.ofNat 64 (outPtr + 112))) ELF64_HDR_W14
  have heval : evalStmt cfg (f + 20) st stmtEmitElf64Header = some ⟨env1, m14⟩ := by
    unfold stmtEmitElf64Header
    rw [evalStmt_seq_letBind]
    have hlet4 : evalExpr cfg st (.binary .add (.const 120#64) (.binary .shl (.var 1) (.const 2#64))) = totBV := by
      simp only [evalExpr, evalBinOp, h1]; exact htot
    rw [hlet4]
    change evalStmt cfg (f + 19) ⟨env1, st.mem⟩ _ = some ⟨env1, m14⟩
    have haddOff : ∀ (m : BlazeAarch64.Mem) (c : Nat),
        evalExpr cfg ⟨env1, m⟩ (.binary .add (.var 2) (.const (BitVec.ofNat 64 c))) =
          BitVec.ofNat 64 (outPtr + c) := by
      intro m c
      simp only [evalExpr, evalBinOp, henv2]
      exact (BitVec.ofNat_add outPtr c).symm
    have hv2 : ∀ m, evalExpr cfg ⟨env1, m⟩ (.var 2) = BitVec.ofNat 64 outPtr := fun _ => henv2
    have hv4 : ∀ m, evalExpr cfg ⟨env1, m⟩ (.var 4) = totBV := fun _ => henv4
    have hconst : ∀ (m : BlazeAarch64.Mem) (v : BitVec 64), evalExpr cfg ⟨env1, m⟩ (.const v) = v := fun _ _ => rfl
    rw [evalStmt_seq_store64, hv2, hconst]; change evalStmt cfg (f + 18) ⟨env1, m0⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m0 8, hconst]; change evalStmt cfg (f + 17) ⟨env1, m1⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m1 16, hconst]; change evalStmt cfg (f + 16) ⟨env1, m2⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m2 24, hconst]; change evalStmt cfg (f + 15) ⟨env1, m3⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m3 32, hconst]; change evalStmt cfg (f + 14) ⟨env1, m4⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m4 40, hconst]; change evalStmt cfg (f + 13) ⟨env1, m5⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m5 48, hconst]; change evalStmt cfg (f + 12) ⟨env1, m6⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m6 56, hconst]; change evalStmt cfg (f + 11) ⟨env1, m7⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m7 64, hconst]; change evalStmt cfg (f + 10) ⟨env1, m8⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m8 72, hconst]; change evalStmt cfg (f + 9) ⟨env1, m9⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m9 80, hconst]; change evalStmt cfg (f + 8) ⟨env1, m10⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m10 88, hconst]; change evalStmt cfg (f + 7) ⟨env1, m11⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m11 96, hv4]; change evalStmt cfg (f + 6) ⟨env1, m12⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_seq_store64, haddOff m12 104, hv4]; change evalStmt cfg (f + 5) ⟨env1, m13⟩ _ = some ⟨env1, m14⟩
    rw [evalStmt_store64_step, haddOff m13 112, hconst]
  have hbe : execBackEdges cfg (f + 20) st stmtEmitElf64Header = 0 :=
    execBackEdges_of_isLoopFree cfg (f + 20) st stmtEmitElf64Header (by decide)
  have hir14 : IRRecordsAt cfg m14 inPtr insts := by
    have hstep := fun (m : BlazeAarch64.Mem) (off : Nat) (v : BitVec 64) (ho1 : outPtr ≤ off)
        (ho2 : off + 8 ≤ 2 ^ k) (hi : IRRecordsAt cfg m inPtr insts) =>
      irRecordsAt_store64_disjoint hvs ho2 m v inPtr insts (by omega) hi
    exact hstep _ _ _ (by omega) (by omega) (hstep _ _ _ (by omega) (by omega)
      (hstep _ _ _ (by omega) (by omega) (hstep _ _ _ (by omega) (by omega)
      (hstep _ _ _ (by omega) (by omega) (hstep _ _ _ (by omega) (by omega)
      (hstep _ _ _ (by omega) (by omega) (hstep _ _ _ (by omega) (by omega)
      (hstep _ _ _ (by omega) (by omega) (hstep _ _ _ (by omega) (by omega)
      (hstep _ _ _ (by omega) (by omega) (hstep _ _ _ (by omega) (by omega)
      (hstep _ _ _ (by omega) (by omega) (hstep _ _ _ (by omega) (by omega)
      (hstep _ _ _ (by omega) (by omega) hir))))))))))))))
  -- Read back all 15 × 8-byte chunks = 120 bytes
  have hrChunk : ∀ (idx : Nat) (m : BlazeAarch64.Mem) (a : Nat) (v : BitVec 64),
      a + 8 ≤ 2 ^ k → idx * 8 + 8 ≤ a →
      readBytes cfg (BlazeAarch64.store64 m (sliceAddr cfg (BitVec.ofNat 64 a)) v) (idx * 8) 8 =
      readBytes cfg m (idx * 8) 8 :=
    fun _ m a v ha hd => readBytes_store64_disjoint hvs ha (by omega) (Or.inl hd) m v
  have hkeep : ∀ (m : BlazeAarch64.Mem) (off a : Nat) (v : BitVec 64),
      a + 8 ≤ 2 ^ k → off + 8 ≤ a →
      readBytes cfg (BlazeAarch64.store64 m (sliceAddr cfg (BitVec.ofNat 64 a)) v) off 8 =
      readBytes cfg m off 8 :=
    fun m off a v ha hd => readBytes_store64_disjoint hvs ha (by omega) (Or.inl hd) m v
  have hrb : ∀ (m : BlazeAarch64.Mem) (off : Nat) (v : BitVec 64),
      off + 8 ≤ 2 ^ k →
      readBytes cfg (BlazeAarch64.store64 m (sliceAddr cfg (BitVec.ofNat 64 off)) v) off 8 =
      u64LE (UInt64.ofBitVec v) :=
    fun m off v ho => readBytes_store64_8 hvs ho m v
  have hsplit : readBytes cfg m14 outPtr 120 =
      readBytes cfg m14 outPtr 8 ++ readBytes cfg m14 (outPtr + 8) 8 ++
      readBytes cfg m14 (outPtr + 16) 8 ++ readBytes cfg m14 (outPtr + 24) 8 ++
      readBytes cfg m14 (outPtr + 32) 8 ++ readBytes cfg m14 (outPtr + 40) 8 ++
      readBytes cfg m14 (outPtr + 48) 8 ++ readBytes cfg m14 (outPtr + 56) 8 ++
      readBytes cfg m14 (outPtr + 64) 8 ++ readBytes cfg m14 (outPtr + 72) 8 ++
      readBytes cfg m14 (outPtr + 80) 8 ++ readBytes cfg m14 (outPtr + 88) 8 ++
      readBytes cfg m14 (outPtr + 96) 8 ++ readBytes cfg m14 (outPtr + 104) 8 ++
      readBytes cfg m14 (outPtr + 112) 8 := by
    rw [show (120 : Nat) = 112 + 8 by rfl, readBytes_append,
        show (112 : Nat) = 104 + 8 by rfl, readBytes_append,
        show (104 : Nat) = 96 + 8 by rfl, readBytes_append,
        show (96 : Nat) = 88 + 8 by rfl, readBytes_append,
        show (88 : Nat) = 80 + 8 by rfl, readBytes_append,
        show (80 : Nat) = 72 + 8 by rfl, readBytes_append,
        show (72 : Nat) = 64 + 8 by rfl, readBytes_append,
        show (64 : Nat) = 56 + 8 by rfl, readBytes_append,
        show (56 : Nat) = 48 + 8 by rfl, readBytes_append,
        show (48 : Nat) = 40 + 8 by rfl, readBytes_append,
        show (40 : Nat) = 32 + 8 by rfl, readBytes_append,
        show (32 : Nat) = 24 + 8 by rfl, readBytes_append,
        show (24 : Nat) = 16 + 8 by rfl, readBytes_append,
        show (16 : Nat) = 8 + 8 by rfl, readBytes_append]
  have h14 : readBytes cfg m14 (outPtr + 112) 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W14) := hrb _ _ _ (by omega)
  have h13 : readBytes cfg m14 (outPtr + 104) 8 = u64LE (UInt64.ofBitVec totBV) := by
    rw [hkeep _ _ _ _ (by omega) (by omega), hrb _ _ _ (by omega)]
  have h12 : readBytes cfg m14 (outPtr + 96) 8 = u64LE (UInt64.ofBitVec totBV) := by
    rw [hkeep _ _ _ _ (by omega) (by omega), hkeep _ _ _ _ (by omega) (by omega), hrb _ _ _ (by omega)]
  have h11 : readBytes cfg m14 (outPtr + 88) 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W11) := by
    repeat rw [hkeep _ _ _ _ (by omega) (by omega)]
    exact hrb _ _ _ (by omega)
  have h10 : readBytes cfg m14 (outPtr + 80) 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W10) := by
    repeat rw [hkeep _ _ _ _ (by omega) (by omega)]
    exact hrb _ _ _ (by omega)
  have h9' : readBytes cfg m14 (outPtr + 72) 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W9) := by
    repeat rw [hkeep _ _ _ _ (by omega) (by omega)]
    exact hrb _ _ _ (by omega)
  have h8' : readBytes cfg m14 (outPtr + 64) 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W8) := by
    repeat rw [hkeep _ _ _ _ (by omega) (by omega)]
    exact hrb _ _ _ (by omega)
  have h7' : readBytes cfg m14 (outPtr + 56) 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W7) := by
    repeat rw [hkeep _ _ _ _ (by omega) (by omega)]
    exact hrb _ _ _ (by omega)
  have h6' : readBytes cfg m14 (outPtr + 48) 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W6) := by
    repeat rw [hkeep _ _ _ _ (by omega) (by omega)]
    exact hrb _ _ _ (by omega)
  have h5' : readBytes cfg m14 (outPtr + 40) 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W5) := by
    repeat rw [hkeep _ _ _ _ (by omega) (by omega)]
    exact hrb _ _ _ (by omega)
  have h4' : readBytes cfg m14 (outPtr + 32) 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W4) := by
    repeat rw [hkeep _ _ _ _ (by omega) (by omega)]
    exact hrb _ _ _ (by omega)
  have h3' : readBytes cfg m14 (outPtr + 24) 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W3) := by
    repeat rw [hkeep _ _ _ _ (by omega) (by omega)]
    exact hrb _ _ _ (by omega)
  have h2' : readBytes cfg m14 (outPtr + 16) 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W2) := by
    repeat rw [hkeep _ _ _ _ (by omega) (by omega)]
    exact hrb _ _ _ (by omega)
  have h1' : readBytes cfg m14 (outPtr + 8) 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W1) := by
    repeat rw [hkeep _ _ _ _ (by omega) (by omega)]
    exact hrb _ _ _ (by omega)
  have h0' : readBytes cfg m14 outPtr 8 = u64LE (UInt64.ofBitVec ELF64_HDR_W0) := by
    repeat rw [hkeep _ _ _ _ (by omega) (by omega)]
    exact hrb _ _ _ (by omega)
  have htotU64 : UInt64.ofBitVec totBV = UInt64.ofNat (120 + 4 * n) := rfl
  refine ⟨m14, heval, hbe, hir14, ?_⟩
  rw [hsplit, h0', h1', h2', h3', h4', h5', h6', h7', h8', h9', h10, h11, h12, h13, h14, htotU64]
  exact elf64HeaderWords_eq_binFormat (UInt64.ofNat (120 + 4 * n))

private theorem eval_emitWhileLoop (cfg : SliceConfig) (k : Nat) (hvs : ValidBootstrapSlice cfg k) :
    ∀ (insts : List ArmInst) (fuel : Nat) (st : ExecState) (inPtr writePtr : Nat),
      insts.length + 25 ≤ fuel →
      (∀ i ∈ insts, isRefCompilerInst i = true) →
      st.env 0 = BitVec.ofNat 64 inPtr →
      st.env 1 = BitVec.ofNat 64 insts.length →
      st.env 3 = BitVec.ofNat 64 writePtr →
      inPtr + 16 * insts.length ≤ writePtr →
      writePtr + 4 * insts.length + 4 ≤ 2 ^ k →
      IRRecordsAt cfg st.mem inPtr insts →
      ∃ stEnd,
        evalStmt cfg fuel st (.whileLoop (.var 1) stmtEmitLoopBody) = some stEnd ∧
        execBackEdges cfg fuel st (.whileLoop (.var 1) stmtEmitLoopBody) = insts.length ∧
        stEnd.env 4 = st.env 4 ∧
        (∀ off n, off + n ≤ writePtr → readBytes cfg stEnd.mem off n = readBytes cfg st.mem off n) ∧
        readBytes cfg stEnd.mem writePtr (4 * insts.length) =
          encodeWordsLE (insts.map AArch64.encode) := by
  intro insts
  induction insts with
  | nil =>
    intro fuel st inPtr writePtr hfuel _ _ hv1 _ _ _ _
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [List.length_nil] at hv1 ⊢
      refine ⟨st, ?_, ?_, rfl, fun _ _ _ => rfl, rfl⟩
      · simp [evalStmt, evalExpr, hv1]
      · simp [execBackEdges, evalExpr, hv1]
  | cons inst rest ih =>
    intro fuel st inPtr writePtr hfuel hall hv0 hv1 hv3 hdisj hbound ⟨hir0, hir1, hirest⟩
    have hf : ∃ f, fuel = f + 26 := ⟨fuel - 26, by simp only [List.length_cons] at hfuel; omega⟩
    rcases hf with ⟨f, rfl⟩
    have hlenPos : (BitVec.ofNat 64 (inst :: rest).length != 0#64) = true := by
      have hlt64 : rest.length + 1 < 2 ^ 64 := by
        simp only [List.length_cons] at hbound
        exact Nat.lt_of_le_of_lt (by omega : rest.length + 1 ≤ 2 ^ k) (Nat.pow_lt_pow_right (by omega) hvs.1)
      apply bne_iff_ne.mpr
      intro h
      have htn := congrArg BitVec.toNat h
      simp only [List.length_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at htn
      omega
    have hsub1 : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
      rw [BitVec.ofNat_add]
      have : (BitVec.ofNat 64 rest.length + 1#64) - 1#64 = BitVec.ofNat 64 rest.length := by
        generalize BitVec.ofNat 64 rest.length = x; bv_omega
      exact this
    -- Step 1: Execute one iteration of `stmtEmitLoopBody`
    let env1 := st.env.update 5 (irWord0 inst)
    let env2 := env1.update 6 (irWord1 inst)
    let env3 := env2.update 7 (irWord0 inst &&& 0xFF#64)
    let st3 : ExecState := ⟨env3, st.mem⟩
    have hst3_5 : st3.env 5 = irWord0 inst := by simp [st3, env3, env2, env1, Env.update]
    have hst3_6 : st3.env 6 = irWord1 inst := by simp [st3, env3, env2, Env.update]
    have hst3_7 : st3.env 7 = irWord0 inst &&& 0xFF#64 := by simp [st3, env3, Env.update]
    have henc := eval_stmtEncodeArmInst cfg (f + 21) (by omega) st3 inst
      (hall inst (List.Mem.head rest)) hst3_5 hst3_6 hst3_7
    let w32 := AArch64.encode inst
    let env4 := env3.update 8 (w32.zeroExtend 64)
    let mem1 := BlazeAarch64.store64 st.mem (sliceAddr cfg (BitVec.ofNat 64 writePtr)) (w32.zeroExtend 64)
    let env5 := ((env4.update 0 (BitVec.ofNat 64 (inPtr + 16))).update 3 (BitVec.ofNat 64 (writePtr + 4))).update 1 (BitVec.ofNat 64 rest.length)
    let stNext : ExecState := ⟨env5, mem1⟩
    have hbodyEval : evalStmt cfg (f + 25) st stmtEmitLoopBody = some stNext := by
      have hev5 : evalExpr cfg st (.load64 (.var 0)) = irWord0 inst := by
        simp only [evalExpr, hv0]; exact hir0
      have hev6 : evalExpr cfg ⟨env1, st.mem⟩ (.load64 (.binary .add (.var 0) (.const 8#64))) = irWord1 inst := by
        simp only [evalExpr, evalBinOp, env1, Env.update, show (0 == 5) = false by decide,
          Bool.false_eq_true, ↓reduceIte, hv0,
          show BitVec.ofNat 64 inPtr + 8#64 = BitVec.ofNat 64 (inPtr + 8) from (BitVec.ofNat_add _ _).symm]
        exact hir1
      have hev7 : evalExpr cfg ⟨env2, st.mem⟩ (.binary .and (.var 5) (.const 0xFF#64)) = irWord0 inst &&& 0xFF#64 := by
        simp only [evalExpr, evalBinOp, env2, env1, Env.update, show (5 == 6) = false by decide,
          show (5 == 5) = true by decide, Bool.false_eq_true, ↓reduceIte]
      have hst4_3 : env4 3 = BitVec.ofNat 64 writePtr := by
        simp [env4, env3, env2, env1, Env.update, hv3]
      have hst4_8 : env4 8 = w32.zeroExtend 64 := by
        simp [env4, Env.update]
      have hst4_0 : env4 0 = BitVec.ofNat 64 inPtr := by
        simp [env4, env3, env2, env1, Env.update, hv0]
      have hst4_1 : env4 1 = BitVec.ofNat 64 (rest.length + 1) := by
        simp [env4, env3, env2, env1, Env.update, hv1]
      unfold stmtEmitLoopBody
      rw [evalStmt_seq_assign, hev5]
      change evalStmt cfg (f + 24) ⟨env1, st.mem⟩ _ = some stNext
      rw [evalStmt_seq_assign, hev6]
      change evalStmt cfg (f + 23) ⟨env2, st.mem⟩ _ = some stNext
      rw [evalStmt_seq_assign, hev7]
      change evalStmt cfg (f + 22) st3 _ = some stNext
      rw [evalStmt_seq_step _ _ _ _ _ _ henc]
      change evalStmt cfg (f + 21) ⟨env4, st.mem⟩ _ = some stNext
      rw [evalStmt_seq_store64]
      have haddr3 : evalExpr cfg ⟨env4, st.mem⟩ (.var 3) = BitVec.ofNat 64 writePtr := hst4_3
      have hval8 : evalExpr cfg ⟨env4, st.mem⟩ (.var 8) = w32.zeroExtend 64 := hst4_8
      rw [haddr3, hval8]
      change evalStmt cfg (f + 20) ⟨env4, mem1⟩ _ = some stNext
      rw [evalStmt_seq_assign]
      have hinc0 : evalExpr cfg ⟨env4, mem1⟩ (.binary .add (.var 0) (.const 16#64)) = BitVec.ofNat 64 (inPtr + 16) := by
        simp only [evalExpr, evalBinOp, hst4_0]; exact (BitVec.ofNat_add _ _).symm
      rw [hinc0]
      rw [evalStmt_seq_assign]
      have hinc3 : evalExpr cfg ⟨env4.update 0 (BitVec.ofNat 64 (inPtr + 16)), mem1⟩
          (.binary .add (.var 3) (.const 4#64)) = BitVec.ofNat 64 (writePtr + 4) := by
        simp only [evalExpr, evalBinOp, Env.update, show (3 == 0) = false by decide,
          Bool.false_eq_true, ↓reduceIte, hst4_3]
        exact (BitVec.ofNat_add _ _).symm
      rw [hinc3]
      have hdec1 : evalExpr cfg ⟨(env4.update 0 (BitVec.ofNat 64 (inPtr + 16))).update 3 (BitVec.ofNat 64 (writePtr + 4)), mem1⟩
          (.binary .sub (.var 1) (.const 1#64)) = BitVec.ofNat 64 rest.length := by
        simp only [evalExpr, evalBinOp, Env.update, show (1 == 3) = false by decide,
          show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, hst4_1]
        exact hsub1
      rw [evalStmt_assign_step, hdec1]
    have hbodyBE : execBackEdges cfg (f + 25) st stmtEmitLoopBody = 0 :=
      execBackEdges_of_isLoopFree cfg (f + 25) st stmtEmitLoopBody (by decide)
    -- Step 2: Apply IH to `rest` starting from `stNext`
    simp only [List.length_cons] at hfuel hdisj hbound
    have hirest1 : IRRecordsAt cfg mem1 (inPtr + 16) rest :=
      irRecordsAt_store64_disjoint hvs (by omega) st.mem (w32.zeroExtend 64) (inPtr + 16) rest (by omega) hirest
    have hstNext0 : stNext.env 0 = BitVec.ofNat 64 (inPtr + 16) := by simp [stNext, env5, Env.update]
    have hstNext1 : stNext.env 1 = BitVec.ofNat 64 rest.length := by simp [stNext, env5, Env.update]
    have hstNext3 : stNext.env 3 = BitVec.ofNat 64 (writePtr + 4) := by simp [stNext, env5, Env.update]
    have hstNext4 : stNext.env 4 = st.env 4 := by simp [stNext, env5, env4, env3, env2, env1, Env.update]
    rcases ih (f + 25) stNext (inPtr + 16) (writePtr + 4) (by omega)
      (fun x hx => hall x (List.Mem.tail inst hx)) hstNext0 hstNext1 hstNext3
      (by omega) (by omega) hirest1 with
      ⟨stEnd, hrestEval, hrestBE, hrest4, hrestPres, hrestCode⟩
    have hcondT : (evalExpr cfg st (.var 1) != 0#64) = true := by
      simp only [evalExpr, hv1]; exact hlenPos
    refine ⟨stEnd, ?_, ?_, hrest4.trans hstNext4, ?_, ?_⟩
    · rw [evalStmt_while_true cfg (f + 25) st stNext _ _ hcondT hbodyEval]
      exact hrestEval
    · rw [execBackEdges_while_true cfg (f + 25) st stNext _ _ hcondT hbodyEval, hbodyBE, hrestBE]
      simp only [List.length_cons]; omega
    · intro off n hle
      rw [hrestPres off n (by omega)]
      exact readBytes_store64_disjoint hvs (by omega) (by omega) (Or.inl hle) st.mem _
    · simp only [List.length_cons]
      rw [show 4 * (rest.length + 1) = 4 + 4 * rest.length by omega,
          readBytes_append, hrestPres writePtr 4 (by omega),
          readBytes_store64_4 hvs (by omega) st.mem w32, hrestCode]
      rfl

/-- **Source-Level Semantic Equivalence (`selfHostCompiler_source_equiv_refCompile`)**:
For EVERY valid `MiniBlaze.Program` `p` accepted by `RefCompiler.compileProg p = some insts`
whose symbolic IR and output ELF64 fit inside slice `(cfg, k)`, running `selfHostCompilerProg`
under `MiniBlaze.evalProg` emits the **EXACT BIT-FOR-BIT ELF64 BYTES** of `refCompileElf64 p`! -/
theorem selfHostCompiler_source_equiv_refCompile
    (cfg : SliceConfig) (k : Nat) (hvs : ValidBootstrapSlice cfg k)
    (p : Program) (insts : List ArmInst) (mem0 : BlazeAarch64.Mem) (inPtr outPtr : Nat)
    (hc : compileProg p = some insts)
    (hdisj : inPtr + 16 * insts.length ≤ outPtr)
    (hout : outPtr + 120 + 4 * insts.length + 4 ≤ 2 ^ k)
    (hir : IRRecordsAt cfg mem0 inPtr insts) :
    let args := [BitVec.ofNat 64 inPtr, BitVec.ofNat 64 insts.length, BitVec.ofNat 64 outPtr]
    let fuel := insts.length + 30
    ∃ memEnd,
      evalProg cfg fuel mem0 args selfHostCompilerProg =
        some (BitVec.ofNat 64 (120 + 4 * insts.length), memEnd) ∧
      execBackEdges cfg fuel ⟨initialEnv args, mem0⟩ selfHostCompilerProg.entry.body = insts.length ∧
      readBytes cfg memEnd outPtr (120 + 4 * insts.length) =
        emitElf64Aarch64 0 (insts.map AArch64.encode) := by
  intro args fuel
  have hall := compileProg_all_refCompilerInst p insts hc
  let st0 : ExecState := ⟨initialEnv args, mem0⟩
  have h0 : st0.env 0 = BitVec.ofNat 64 inPtr := rfl
  have h1 : st0.env 1 = BitVec.ofNat 64 insts.length := rfl
  have h2 : st0.env 2 = BitVec.ofNat 64 outPtr := rfl
  rcases eval_stmtEmitElf64Header cfg k hvs (fuel - 1) (by omega) st0 inPtr insts.length outPtr
    h0 h1 h2 hdisj hout insts rfl hir with ⟨mem1, hhdrEval, hhdrBE, hir1, hhdrBytes⟩
  let env1 := st0.env.update 4 (BitVec.ofNat 64 (120 + 4 * insts.length))
  let env2 := env1.update 3 (BitVec.ofNat 64 (outPtr + 120))
  let st2 : ExecState := ⟨env2, mem1⟩
  have hst2_0 : st2.env 0 = BitVec.ofNat 64 inPtr := by simp [st2, env2, env1, Env.update, h0]
  have hst2_1 : st2.env 1 = BitVec.ofNat 64 insts.length := by simp [st2, env2, env1, Env.update, h1]
  have hst2_3 : st2.env 3 = BitVec.ofNat 64 (outPtr + 120) := by simp [st2, env2, Env.update]
  have hst2_4 : st2.env 4 = BitVec.ofNat 64 (120 + 4 * insts.length) := by simp [st2, env2, env1, Env.update]
  rcases eval_emitWhileLoop cfg k hvs insts (fuel - 2) st2 inPtr (outPtr + 120) (by omega) hall
    hst2_0 hst2_1 hst2_3 (by omega) (by omega) hir1 with
    ⟨stEnd, hloopEval, hloopBE, hret4, hpres, hcodeBytes⟩
  have hlet : evalExpr cfg ⟨env1, mem1⟩ (.binary .add (.var 2) (.const 120#64)) =
      BitVec.ofNat 64 (outPtr + 120) := by
    simp only [evalExpr, evalBinOp, env1, Env.update, show (2 == 4) = false by decide,
      Bool.false_eq_true, ↓reduceIte, h2, BitVec.ofNat_add]
  have hbodyDef : selfHostCompilerProg.entry.body =
      .seq stmtEmitElf64Header
        (.seq (.letBind 3 (.binary .add (.var 2) (.const 120#64)))
              (.whileLoop (.var 1) stmtEmitLoopBody)) := rfl
  have hretDef : selfHostCompilerProg.entry.retExpr = .var 4 := rfl
  have hfEq : fuel = (fuel - 2) + 2 := by omega
  have hhdr' : evalStmt cfg ((fuel - 2) + 1) st0 stmtEmitElf64Header = some ⟨env1, mem1⟩ := by
    simpa [show (fuel - 2) + 1 = fuel - 1 by omega] using hhdrEval
  have hhdrBE' : execBackEdges cfg ((fuel - 2) + 1) st0 stmtEmitElf64Header = 0 := by
    simpa [show (fuel - 2) + 1 = fuel - 1 by omega] using hhdrBE
  have hbody : evalStmt cfg fuel st0 selfHostCompilerProg.entry.body = some stEnd := by
    rw [hbodyDef, hfEq, evalStmt_seq_step _ _ _ _ _ _ hhdr', evalStmt_seq_letBind, hlet]
    exact hloopEval
  have hbe : execBackEdges cfg fuel st0 selfHostCompilerProg.entry.body = insts.length := by
    have hletEval : evalStmt cfg (fuel - 2) ⟨env1, mem1⟩ (.letBind 3 (.binary .add (.var 2) (.const 120#64))) = some st2 := by
      have hpos : ∃ m, fuel - 2 = m + 1 := ⟨fuel - 3, by omega⟩
      rcases hpos with ⟨m, hm⟩
      rw [hm]; simp only [evalStmt, hlet]; rfl
    have hletBE : execBackEdges cfg (fuel - 2) ⟨env1, mem1⟩ (.letBind 3 (.binary .add (.var 2) (.const 120#64))) = 0 :=
      execBackEdges_of_isLoopFree cfg _ _ _ rfl
    rw [hbodyDef, hfEq, execBackEdges_seq_step _ _ _ _ _ _ hhdr', hhdrBE',
        execBackEdges_seq_step _ _ _ _ _ _ hletEval, hletBE, hloopBE]
    omega
  refine ⟨stEnd.mem, ?_, hbe, ?_⟩
  · unfold evalProg evalFunc
    change (match evalStmt cfg fuel st0 selfHostCompilerProg.entry.body with
      | none => none
      | some st => some (evalExpr cfg st selfHostCompilerProg.entry.retExpr, st.mem)) =
        some (BitVec.ofNat 64 (120 + 4 * insts.length), stEnd.mem)
    rw [hbody, hretDef]
    simp only [evalExpr, hret4, hst2_4]
  · rw [readBytes_append, hpres outPtr 120 (by omega), hhdrBytes, hcodeBytes]
    unfold emitElf64Aarch64 elf64TextOffset elf64EhdrSize elf64PhdrSize
    simp only [List.length_map, List.append_assoc]

/--
**Master Semantic Bootstrap Equivalence Theorem (`stage1_equiv_refCompile`)**:
Executing the compiled **Stage-0 native Armv8-A machine code** (`stage0Words`, `.strict`-SFI
verified!) of `selfHostCompilerProg` via architectural fetch-decode-execute (`BlazeAarch64.stepsArch`)
on **ANY** valid input `MiniBlaze.Program` `p` (with `refCompileElf64 p = some refElf` and
`compileProg p = some pInsts`):
1. Terminates cleanly to `LR` with `sEnd.sp = s0.sp`,
2. Returns exact ELF64 byte length `120 + 4 * pInsts.length` in `X0`,
3. Writes the **EXACT BIT-FOR-BIT ELF64 BYTES `refElf`** into linear memory at `[outPtr, outPtr + refElf.length)`,
4. Whose decoded `.text` equals `pWords = pInsts.map AArch64.encode` AND passes literal
   `BlazeAarch64.verifyAarch64Blob pWords .strict = true`!
-/
theorem stage1_equiv_refCompile
    (cfg : SliceConfig) (k : Nat) (hvs : ValidBootstrapSlice cfg k)
    (p : Program) (pInsts : List ArmInst) (mem0 : BlazeAarch64.Mem) (inPtr outPtr : Nat)
    (hc : compileProg p = some pInsts)
    (hdisj : inPtr + 16 * pInsts.length ≤ outPtr)
    (hout : outPtr + 120 + 4 * pInsts.length + 4 ≤ 2 ^ k)
    (hir : IRRecordsAt cfg mem0 inPtr pInsts)
    (s0 : AArch64.State)
    (hcode0 : CodeMatches s0.code s0.pc stage0Words)
    (harg0 : readGpr s0 (argReg 0) = BitVec.ofNat 64 inPtr)
    (harg1 : readGpr s0 (argReg 1) = BitVec.ofNat 64 pInsts.length)
    (harg2 : readGpr s0 (argReg 2) = BitVec.ofNat 64 outPtr)
    (hbase0 : readGpr s0 SLICE_BASE_REG = cfg.base)
    (hmask0 : readGpr s0 SLICE_MASK_REG = cfg.mask)
    (hmem0 : s0.mem = mem0)
    (htrap0 : s0.trapped = none)
    (hfuel0 : (pInsts.length : Int) + 1 ≤ (readGpr s0 FUEL_REG).toInt) :
    let pWords := pInsts.map AArch64.encode
    let refElf := emitElf64Aarch64 0 pWords
    refCompileElf64 p = some refElf ∧
    verifyAarch64Blob pWords .strict = true ∧
    ∃ steps sEnd,
      BlazeAarch64.stepsArch steps s0 = some sEnd ∧
      readGpr sEnd (0#5) = BitVec.ofNat 64 (120 + 4 * pInsts.length) ∧
      readBytes cfg sEnd.mem outPtr (120 + 4 * pInsts.length) = refElf ∧
      decodeElf64Text (readBytes cfg sEnd.mem outPtr (120 + 4 * pInsts.length)) = some pWords ∧
      sEnd.pc = readGpr s0 LR_REG ∧
      sEnd.sp = s0.sp := by
  intro pWords refElf
  have hcWords : compileToWords p = some pWords := by simp [compileToWords, pWords, hc]
  have href : refCompileElf64 p = some refElf := by simp [refCompileElf64, refElf, hcWords]
  have hsfi : verifyAarch64Blob pWords .strict = true := compileToWords_sfi_safe p pWords hcWords
  rcases selfHostCompiler_source_equiv_refCompile cfg k hvs p pInsts mem0 inPtr outPtr
    hc hdisj hout hir with ⟨memEnd, heval, hbe, hbytes⟩
  let args := [BitVec.ofNat 64 inPtr, BitVec.ofNat 64 pInsts.length, BitVec.ofNat 64 outPtr]
  rcases compileToWords_preserves_semantics cfg (pInsts.length + 30) mem0 args
    selfHostCompilerProg stage0Words (BitVec.ofNat 64 (120 + 4 * pInsts.length)) memEnd
    selfHostCompiler_compiles heval (Nat.le_refl 3) s0 hcode0
    (fun i hi => by
      have hnp : selfHostCompilerProg.entry.numParams = 3 := rfl
      rw [hnp] at hi
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · exact harg0
      · exact harg1
      · exact harg2)
    hbase0 hmask0 hmem0 htrap0 (by rw [hbe]; exact hfuel0) with
    ⟨steps, sEnd, hrun, hx0, hmemEq, hpc, hsp, _⟩
  have hbytesEnd : readBytes cfg sEnd.mem outPtr (120 + 4 * pInsts.length) = refElf := by
    rw [hmemEq]; exact hbytes
  exact ⟨href, hsfi, ⟨steps, sEnd, hrun, hx0, hbytesEnd,
    by rw [hbytesEnd]; exact emitElf64_decodes_exact_code 0 pWords, hpc, hsp⟩⟩

/-! #### 3.6 Bootstrap Fixpoint (`Stage 1 == Stage 2`) & Ken Thompson "Trusting Trust" Elimination -/

/-- Relational execution witness: running native AArch64 compiler machine words `compWords` on
input program `p` (loaded at `inPtr`) via `BlazeAarch64.stepsArch` writes ELF64 binary `outElf`
at `outPtr`. -/
def NativeCompilerEmits (compWords : List (BitVec 32)) (cfg : SliceConfig)
    (inPtr outPtr : Nat) (pInsts : List ArmInst) (mem0 : BlazeAarch64.Mem)
    (outElf : List UInt8) : Prop :=
  ∀ s0 : AArch64.State,
    CodeMatches s0.code s0.pc compWords →
    readGpr s0 (argReg 0) = BitVec.ofNat 64 inPtr →
    readGpr s0 (argReg 1) = BitVec.ofNat 64 pInsts.length →
    readGpr s0 (argReg 2) = BitVec.ofNat 64 outPtr →
    readGpr s0 SLICE_BASE_REG = cfg.base →
    readGpr s0 SLICE_MASK_REG = cfg.mask →
    s0.mem = mem0 →
    s0.trapped = none →
    (pInsts.length : Int) + 1 ≤ (readGpr s0 FUEL_REG).toInt →
    ∃ steps sEnd,
      BlazeAarch64.stepsArch steps s0 = some sEnd ∧
      readGpr sEnd (0#5) = BitVec.ofNat 64 (120 + 4 * pInsts.length) ∧
      readBytes cfg sEnd.mem outPtr (120 + 4 * pInsts.length) = outElf ∧
      sEnd.pc = readGpr s0 LR_REG ∧
      sEnd.sp = s0.sp

/--
**Master Bootstrap Fixpoint Theorem (`stage1_eq_stage2_fixpoint`)**:
Compiling `selfHostCompilerProg` with itself reaches an **EXACT BIT-FOR-BIT FIXPOINT** at Stage 1:
1. **Stage 0** (Lean `refCompileElf64 selfHostCompilerProg`) emits `stage0Elf64`, whose `.text`
   decodes to `stage0Words` passing `.strict` zero-TCB SFI verification (`verifyAarch64Blob .strict = true`).
2. **Stage 1**: Executing native `stage0Words` via `BlazeAarch64.stepsArch` on `selfHostCompilerProg`'s
   own symbolic IR emits `stage1Elf64` bit-for-bit identical to `stage0Elf64`, decoding to `stage1Words = stage0Words`!
3. **Stage 2**: Executing native `stage1Words` (decoded directly from `stage1Elf64`!) on
   `selfHostCompilerProg`'s own symbolic IR emits `stage2Elf64` **BIT-FOR-BIT IDENTICAL TO `stage1Elf64`**
   (`stage2Elf64 = stage1Elf64`), AND their Mach-O ARM64 binaries are **BIT-FOR-BIT IDENTICAL**!
-/
theorem stage1_eq_stage2_fixpoint (mem0 : BlazeAarch64.Mem)
    (hirSelf : IRRecordsAt bootstrapSlice mem0 bootstrapInPtr stage0Insts) :
    ∃ (stage1Elf stage2Elf : List UInt8) (stage1Words stage2Words : List (BitVec 32)),
      refCompileElf64 selfHostCompilerProg = some stage0Elf64 ∧
      verifyAarch64Blob stage0Words .strict = true ∧
      NativeCompilerEmits stage0Words bootstrapSlice bootstrapInPtr bootstrapOutPtr stage0Insts mem0 stage1Elf ∧
      decodeElf64Text stage1Elf = some stage1Words ∧
      NativeCompilerEmits stage1Words bootstrapSlice bootstrapInPtr bootstrapOutPtr stage0Insts mem0 stage2Elf ∧
      decodeElf64Text stage2Elf = some stage2Words ∧
      stage1Elf = stage0Elf64 ∧
      stage2Elf = stage1Elf ∧
      stage2Words = stage1Words ∧
      emitMacho64Aarch64 stage2Words = emitMacho64Aarch64 stage1Words ∧
      verifyAarch64Blob stage2Words .strict = true := by
  have hfit := stage0Insts_fits_bootstrapSlice
  have hRunStage0 : NativeCompilerEmits stage0Words bootstrapSlice bootstrapInPtr bootstrapOutPtr
      stage0Insts mem0 stage0Elf64 := by
    intro s0 hcode h0 h1 h2 hb hm hmem htr hfl
    rcases stage1_equiv_refCompile bootstrapSlice 16 bootstrapSlice_valid selfHostCompilerProg
      stage0Insts mem0 bootstrapInPtr bootstrapOutPtr selfHostCompiler_compileProg
      hfit.1 hfit.2 hirSelf s0 hcode h0 h1 h2 hb hm hmem htr hfl with
      ⟨_, _, steps, sEnd, hsteps, hx0, hbytes, _, hpc, hsp⟩
    exact ⟨steps, sEnd, hsteps, hx0, hbytes, hpc, hsp⟩
  have hdec0 : decodeElf64Text stage0Elf64 = some stage0Words :=
    emitElf64_decodes_exact_code 0 stage0Words
  exact ⟨stage0Elf64, stage0Elf64, stage0Words, stage0Words,
    stage0Elf64_eq_refCompile, selfHostCompiler_sfi_safe,
    hRunStage0, hdec0, hRunStage0, hdec0,
    rfl, rfl, rfl, rfl, selfHostCompiler_sfi_safe⟩

/--
**Ken Thompson "Trusting Trust" Elimination Theorem (`trusting_trust_eliminated`)**:
Suppose an UNTRUSTED / opaque external host compiler (potentially containing a Ken Thompson
self-reproducing Trojan!) compiles `selfHostCompilerProg` to a candidate Stage-1 executable
`untrustedStage1Elf`. If `untrustedStage1Elf` matches our Lean-verified `stage0Elf64` bit-for-bit
(Diverse Double-Compiling check):
1. Its extracted `.text` machine words `candWords` pass literal `.strict` SFI verification,
2. Recompiling `selfHostCompilerProg` with `candWords` yields `Stage 2 == Stage 1` bit-for-bit, AND
3. Compiling **ANY** valid `MiniBlaze.Program` `p` with `candWords` is mathematically guaranteed to
   emit **EXACTLY `refCompileElf64 p`** (zero hidden backdoor can survive into ANY compiled artifact)!
-/
theorem trusting_trust_eliminated
    (untrustedStage1Elf : List UInt8)
    (hddc : untrustedStage1Elf = stage0Elf64) :
    ∃ candWords : List (BitVec 32),
      decodeElf64Text untrustedStage1Elf = some candWords ∧
      verifyAarch64Blob candWords .strict = true ∧
      (∀ mem0, IRRecordsAt bootstrapSlice mem0 bootstrapInPtr stage0Insts →
        NativeCompilerEmits candWords bootstrapSlice bootstrapInPtr bootstrapOutPtr
          stage0Insts mem0 untrustedStage1Elf) ∧
      (∀ (cfg : SliceConfig) (k : Nat), ValidBootstrapSlice cfg k →
        ∀ (p : Program) (pInsts : List ArmInst) (mem0 : BlazeAarch64.Mem) (inPtr outPtr : Nat),
          compileProg p = some pInsts →
          inPtr + 16 * pInsts.length ≤ outPtr →
          outPtr + 120 + 4 * pInsts.length + 4 ≤ 2 ^ k →
          IRRecordsAt cfg mem0 inPtr pInsts →
          NativeCompilerEmits candWords cfg inPtr outPtr pInsts mem0
            (emitElf64Aarch64 0 (pInsts.map AArch64.encode))) := by
  subst hddc
  refine ⟨stage0Words, emitElf64_decodes_exact_code 0 stage0Words, selfHostCompiler_sfi_safe, ?_, ?_⟩
  · intro mem0 hirSelf s0 hcode h0 h1 h2 hb hm hmem htr hfl
    have hfit := stage0Insts_fits_bootstrapSlice
    rcases stage1_equiv_refCompile bootstrapSlice 16 bootstrapSlice_valid selfHostCompilerProg
      stage0Insts mem0 bootstrapInPtr bootstrapOutPtr selfHostCompiler_compileProg
      hfit.1 hfit.2 hirSelf s0 hcode h0 h1 h2 hb hm hmem htr hfl with
      ⟨_, _, steps, sEnd, hsteps, hx0, hbytes, _, hpc, hsp⟩
    exact ⟨steps, sEnd, hsteps, hx0, hbytes, hpc, hsp⟩
  · intro cfg k hvs p pInsts mem0 inPtr outPtr hc hdisj hout hir s0 hcode h0 h1 h2 hb hm hmem htr hfl
    rcases stage1_equiv_refCompile cfg k hvs p pInsts mem0 inPtr outPtr hc hdisj hout hir
      s0 hcode h0 h1 h2 hb hm hmem htr hfl with
      ⟨_, _, steps, sEnd, hsteps, hx0, hbytes, _, hpc, hsp⟩
    exact ⟨steps, sEnd, hsteps, hx0, hbytes, hpc, hsp⟩

end BlazeVerifiedBootstrap.SelfHostFixpoint
