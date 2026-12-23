import BlazeAarch64.Armv8Isa
import BlazeAarch64.Encode

/-!
# End-to-End `LIR → Bare 32-Bit AArch64` Compiler Refinement (Sota Backend)

CompCert-style forward simulation proving that executing the raw 32-bit AArch64 machine words
(`List (BitVec 32)`) emitted by Blaze's non-LLVM Sota backend (`crates/blaze-emit/src/opt/`)
via `decode` + `stepArch` produces the bit-for-bit identical architectural register and memory
state as LIR semantics:

- `movz_movk_exact_u64`: 4-word `MOVZ` + `MOVK × 3` materializes every arbitrary `BitVec 64`.
- `store64_load64_same` / `store64_load64_disjoint`: 64-bit little-endian load/store axioms.
- `sota_lir_block_refines_aarch64`: full basic-block forward simulation for ALU, bitwise, shifts,
  multiply, signed/unsigned division, compare-and-select, constants, and 64-bit memory ops.
- `regalloc_disjoint_intervals_sound`: linear-scan disjoint live-interval soundness (`mra.rs`).
- `aapcs64_callee_saved_preserved`: raw 6-word `STP` prologue + 6-word `LDP` epilogue preserves
  `x19..x28`, `x29` (`FP`), `x30` (`LR`), and `sp` identically across arbitrary body execution.
-/

namespace BlazeAarch64

/-! ### Little-Endian 64-Bit Memory Round-Trip & Disjointness Lemmas -/

@[simp] theorem loadByte_storeByte_same (m : Mem) (a : BitVec 64) (b : BitVec 8) :
    loadByte (storeByte m a b) a = b := by
  simp [loadByte, storeByte]

theorem loadByte_storeByte_other (m : Mem) (a a' : BitVec 64) (b : BitVec 8) (h : a' ≠ a) :
    loadByte (storeByte m a b) a' = loadByte m a' := by
  simp [loadByte, storeByte, h]

private theorem add_off_ne_add_off (a : BitVec 64) (j k : BitVec 64) (h : j ≠ k) :
    a + j ≠ a + k := by
  intro heq
  apply h
  have h1 : (a + j) - a = (a + k) - a := congrArg (· - a) heq
  simpa using h1

private theorem storeByte_apply_eq (m : Mem) (a : BitVec 64) (b : BitVec 8) :
    storeByte m a b a = b := by
  simp [storeByte]

private theorem storeByte_apply_ne (m : Mem) (a a' : BitVec 64) (b : BitVec 8) (h : a' ≠ a) :
    storeByte m a b a' = m a' := by
  simp [storeByte, h]

/-- 64-bit little-endian memory round-trip: `load64 (store64 m a v) a = v` for all `a, v`. -/
theorem store64_load64_same (m : Mem) (a v : BitVec 64) :
    load64 (store64 m a v) a = v := by
  have h01 : a ≠ a + 1#64 := by intro h; exact add_off_ne_add_off a 0#64 1#64 (by decide) (by rw [BitVec.add_zero]; exact h)
  have h02 : a ≠ a + 2#64 := by intro h; exact add_off_ne_add_off a 0#64 2#64 (by decide) (by rw [BitVec.add_zero]; exact h)
  have h03 : a ≠ a + 3#64 := by intro h; exact add_off_ne_add_off a 0#64 3#64 (by decide) (by rw [BitVec.add_zero]; exact h)
  have h04 : a ≠ a + 4#64 := by intro h; exact add_off_ne_add_off a 0#64 4#64 (by decide) (by rw [BitVec.add_zero]; exact h)
  have h05 : a ≠ a + 5#64 := by intro h; exact add_off_ne_add_off a 0#64 5#64 (by decide) (by rw [BitVec.add_zero]; exact h)
  have h06 : a ≠ a + 6#64 := by intro h; exact add_off_ne_add_off a 0#64 6#64 (by decide) (by rw [BitVec.add_zero]; exact h)
  have h07 : a ≠ a + 7#64 := by intro h; exact add_off_ne_add_off a 0#64 7#64 (by decide) (by rw [BitVec.add_zero]; exact h)
  have h12 : a + 1#64 ≠ a + 2#64 := add_off_ne_add_off a 1#64 2#64 (by decide)
  have h13 : a + 1#64 ≠ a + 3#64 := add_off_ne_add_off a 1#64 3#64 (by decide)
  have h14 : a + 1#64 ≠ a + 4#64 := add_off_ne_add_off a 1#64 4#64 (by decide)
  have h15 : a + 1#64 ≠ a + 5#64 := add_off_ne_add_off a 1#64 5#64 (by decide)
  have h16 : a + 1#64 ≠ a + 6#64 := add_off_ne_add_off a 1#64 6#64 (by decide)
  have h17 : a + 1#64 ≠ a + 7#64 := add_off_ne_add_off a 1#64 7#64 (by decide)
  have h23 : a + 2#64 ≠ a + 3#64 := add_off_ne_add_off a 2#64 3#64 (by decide)
  have h24 : a + 2#64 ≠ a + 4#64 := add_off_ne_add_off a 2#64 4#64 (by decide)
  have h25 : a + 2#64 ≠ a + 5#64 := add_off_ne_add_off a 2#64 5#64 (by decide)
  have h26 : a + 2#64 ≠ a + 6#64 := add_off_ne_add_off a 2#64 6#64 (by decide)
  have h27 : a + 2#64 ≠ a + 7#64 := add_off_ne_add_off a 2#64 7#64 (by decide)
  have h34 : a + 3#64 ≠ a + 4#64 := add_off_ne_add_off a 3#64 4#64 (by decide)
  have h35 : a + 3#64 ≠ a + 5#64 := add_off_ne_add_off a 3#64 5#64 (by decide)
  have h36 : a + 3#64 ≠ a + 6#64 := add_off_ne_add_off a 3#64 6#64 (by decide)
  have h37 : a + 3#64 ≠ a + 7#64 := add_off_ne_add_off a 3#64 7#64 (by decide)
  have h45 : a + 4#64 ≠ a + 5#64 := add_off_ne_add_off a 4#64 5#64 (by decide)
  have h46 : a + 4#64 ≠ a + 6#64 := add_off_ne_add_off a 4#64 6#64 (by decide)
  have h47 : a + 4#64 ≠ a + 7#64 := add_off_ne_add_off a 4#64 7#64 (by decide)
  have h56 : a + 5#64 ≠ a + 6#64 := add_off_ne_add_off a 5#64 6#64 (by decide)
  have h57 : a + 5#64 ≠ a + 7#64 := add_off_ne_add_off a 5#64 7#64 (by decide)
  have h67 : a + 6#64 ≠ a + 7#64 := add_off_ne_add_off a 6#64 7#64 (by decide)
  simp only [load64, store64,
    storeByte_apply_eq, storeByte_apply_ne _ _ _ _ h07, storeByte_apply_ne _ _ _ _ h06,
    storeByte_apply_ne _ _ _ _ h05, storeByte_apply_ne _ _ _ _ h04, storeByte_apply_ne _ _ _ _ h03,
    storeByte_apply_ne _ _ _ _ h02, storeByte_apply_ne _ _ _ _ h01,
    storeByte_apply_ne _ _ _ _ h17, storeByte_apply_ne _ _ _ _ h16, storeByte_apply_ne _ _ _ _ h15,
    storeByte_apply_ne _ _ _ _ h14, storeByte_apply_ne _ _ _ _ h13, storeByte_apply_ne _ _ _ _ h12,
    storeByte_apply_ne _ _ _ _ h27, storeByte_apply_ne _ _ _ _ h26, storeByte_apply_ne _ _ _ _ h25,
    storeByte_apply_ne _ _ _ _ h24, storeByte_apply_ne _ _ _ _ h23,
    storeByte_apply_ne _ _ _ _ h37, storeByte_apply_ne _ _ _ _ h36, storeByte_apply_ne _ _ _ _ h35,
    storeByte_apply_ne _ _ _ _ h34,
    storeByte_apply_ne _ _ _ _ h47, storeByte_apply_ne _ _ _ _ h46, storeByte_apply_ne _ _ _ _ h45,
    storeByte_apply_ne _ _ _ _ h57, storeByte_apply_ne _ _ _ _ h56,
    storeByte_apply_ne _ _ _ _ h67]
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split
  · simp [BitVec.getLsbD_eq_getElem, hi]
  · split
    · have h : 8 + (i - 8) = i := by omega
      simp [BitVec.getLsbD_eq_getElem, hi, h]
    · split
      · have h : 16 + (i - 8 - 8) = i := by omega
        simp [BitVec.getLsbD_eq_getElem, hi, h]
      · split
        · have h : 24 + (i - 8 - 8 - 8) = i := by omega
          simp [BitVec.getLsbD_eq_getElem, hi, h]
        · split
          · have h : 32 + (i - 8 - 8 - 8 - 8) = i := by omega
            simp [BitVec.getLsbD_eq_getElem, hi, h]
          · split
            · have h : 40 + (i - 8 - 8 - 8 - 8 - 8) = i := by omega
              simp [BitVec.getLsbD_eq_getElem, hi, h]
            · split
              · have h : 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [BitVec.getLsbD_eq_getElem, hi, h]
              · have h : 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega
                simp [BitVec.getLsbD_eq_getElem, hi, h]

/-- Two 8-byte regions `[a1, a1+8)` and `[a2, a2+8)` are byte-disjoint in 64-bit address space. -/
def Disjoint8 (a1 a2 : BitVec 64) : Prop :=
  ∀ i j : BitVec 64, i.toNat < 8 → j.toNat < 8 → a2 + j ≠ a1 + i

/-- Frame lemma: storing 64 bits at `a1` does not modify a disjoint 64-bit load at `a2`. -/
theorem store64_load64_disjoint (m : Mem) (a1 a2 v : BitVec 64) (hdisj : Disjoint8 a1 a2) :
    load64 (store64 m a1 v) a2 = load64 m a2 := by
  have hbyte : ∀ j : BitVec 64, j.toNat < 8 → store64 m a1 v (a2 + j) = m (a2 + j) := by
    intro j hj
    have h0 : a2 + j ≠ a1 := by simpa using hdisj 0#64 j (by decide) hj
    have h1 : a2 + j ≠ a1 + 1#64 := hdisj 1#64 j (by decide) hj
    have h2 : a2 + j ≠ a1 + 2#64 := hdisj 2#64 j (by decide) hj
    have h3 : a2 + j ≠ a1 + 3#64 := hdisj 3#64 j (by decide) hj
    have h4 : a2 + j ≠ a1 + 4#64 := hdisj 4#64 j (by decide) hj
    have h5 : a2 + j ≠ a1 + 5#64 := hdisj 5#64 j (by decide) hj
    have h6 : a2 + j ≠ a1 + 6#64 := hdisj 6#64 j (by decide) hj
    have h7 : a2 + j ≠ a1 + 7#64 := hdisj 7#64 j (by decide) hj
    simp only [store64,
      storeByte_apply_ne _ _ _ _ h7, storeByte_apply_ne _ _ _ _ h6,
      storeByte_apply_ne _ _ _ _ h5, storeByte_apply_ne _ _ _ _ h4,
      storeByte_apply_ne _ _ _ _ h3, storeByte_apply_ne _ _ _ _ h2,
      storeByte_apply_ne _ _ _ _ h1, storeByte_apply_ne _ _ _ _ h0]
  have hb0 : store64 m a1 v a2 = m a2 := by simpa using hbyte 0#64 (by decide)
  simp only [load64,
    hbyte 7#64 (by decide), hbyte 6#64 (by decide), hbyte 5#64 (by decide),
    hbyte 4#64 (by decide), hbyte 3#64 (by decide), hbyte 2#64 (by decide),
    hbyte 1#64 (by decide), hb0]

/-- Non-wrapping offset separation implies `Disjoint8` (used for AAPCS64 frame slots). -/
theorem disjoint8_of_sep (base : BitVec 64) (o1 o2 : Nat)
    (hsep : o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) (h1 : o1 + 8 ≤ 96) (h2 : o2 + 8 ≤ 96) :
    Disjoint8 (base + BitVec.ofNat 64 o1) (base + BitVec.ofNat 64 o2) := by
  intro i j hi hj heq
  have hsub : BitVec.ofNat 64 o2 + j = BitVec.ofNat 64 o1 + i := by
    have h0 : (base + BitVec.ofNat 64 o2 + j) - base = (base + BitVec.ofNat 64 o1 + i) - base :=
      congrArg (· - base) heq
    rw [BitVec.add_assoc, BitVec.add_assoc] at h0
    simpa [BitVec.add_comm] using h0
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
  omega

/-! ### Code-Region Matching Predicate (Composable Multi-Instruction Stepping) -/

/-- `CodeMatches code pc words` asserts `words` sit contiguously at `pc, pc+4, ...` in `code`. -/
def CodeMatches (code : CodeMem) (pc : BitVec 64) : List (BitVec 32) → Prop
  | [] => True
  | w :: ws => code pc = some w ∧ CodeMatches code (pc + 4#64) ws

theorem codeMatches_append {code : CodeMem} {pc : BitVec 64} {w1 w2 : List (BitVec 32)} :
    CodeMatches code pc (w1 ++ w2) ↔
    CodeMatches code pc w1 ∧ CodeMatches code (pc + BitVec.ofNat 64 (4 * w1.length)) w2 := by
  induction w1 generalizing pc with
  | nil => simp [CodeMatches]
  | cons w ws ih =>
    simp only [List.cons_append, CodeMatches, List.length_cons, ih]
    have hpc : pc + 4#64 + BitVec.ofNat 64 (4 * ws.length) =
               pc + BitVec.ofNat 64 (4 * (ws.length + 1)) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1; omega
    rw [hpc]
    exact ⟨fun ⟨h0, h1, h2⟩ => ⟨⟨h0, h1⟩, h2⟩, fun ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, h1, h2⟩⟩

/-! ### Exact 64-Bit Constant Materialization (`MOVZ` + `MOVK × 3`) -/

/-- Emit the 4-word AArch64 sequence reconstructing an arbitrary 64-bit immediate into `rd`. -/
def emitConst64 (rd : Reg) (imm : BitVec 64) : List (BitVec 32) :=
  [ encMovz rd (imm.extractLsb' 0 16) 0#2
  , encMovk rd (imm.extractLsb' 16 16) 1#2
  , encMovk rd (imm.extractLsb' 32 16) 2#2
  , encMovk rd (imm.extractLsb' 48 16) 3#2 ]

private theorem mask16_bit (k : Nat) (hk : k < 16) :
    (0xFFFF#64 : BitVec 64)[k]'(by omega) = true := by
  have hlsb : (0xFFFF#64 : BitVec 64).getLsbD k = true := by
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
    | _ + 16 => omega
  rwa [BitVec.getLsbD_eq_getElem (by omega)] at hlsb

/-- Bit-exactness of the 4-lane `MOVZ` + `MOVK × 3` reconstruction for EVERY `imm : BitVec 64`. -/
private theorem movz_movk_lanes_eq (imm : BitVec 64) :
    let v0 : BitVec 64 := (imm.extractLsb' 0 16).zeroExtend 64 <<< 0
    let v1 := movkUpdate v0 (imm.extractLsb' 16 16) 1#2
    let v2 := movkUpdate v1 (imm.extractLsb' 32 16) 2#2
    movkUpdate v2 (imm.extractLsb' 48 16) 3#2 = imm := by
  dsimp only [movkUpdate]
  ext i hi
  have hhw1 : (1#2 : BitVec 2).toNat * 16 = 16 := rfl
  have hhw2 : (2#2 : BitVec 2).toNat * 16 = 32 := rfl
  have hhw3 : (3#2 : BitVec 2).toNat * 16 = 48 := rfl
  rw [hhw1, hhw2, hhw3]
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
    BitVec.getElem_shiftLeft]
  by_cases h48 : i < 48
  · by_cases h32 : i < 32
    · by_cases h16 : i < 16
      · simp [h48, h32, h16, BitVec.getLsbD_eq_getElem, hi]
      · have h16' : i - 16 < 16 := by omega
        have hm := mask16_bit (i - 16) h16'
        have hidx : 16 + (i - 16) = i := by omega
        simp [h48, h32, h16, h16', hm, BitVec.getLsbD_eq_getElem, hi, hidx]
    · have h32' : i - 32 < 16 := by omega
      have hm := mask16_bit (i - 32) h32'
      have hidx : 32 + (i - 32) = i := by omega
      simp [h48, h32, h32', hm, BitVec.getLsbD_eq_getElem, hi, hidx]
  · have h48' : i - 48 < 16 := by omega
    have hm := mask16_bit (i - 48) h48'
    have hidx : 48 + (i - 48) = i := by omega
    simp [h48, h48', hm, BitVec.getLsbD_eq_getElem, hi, hidx]

private theorem step_movk (s : ArmState) (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2)
    (htrap : s.trapped = none) (hbti : s.btiActive = false)
    (hc : s.code s.pc = some (encMovk rd imm16 hw)) :
    stepArch s = some { writeGpr s rd (movkUpdate (readGpr s rd) imm16 hw) with pc := s.pc + 4#64 } := by
  unfold stepArch
  simp only [htrap, hc, decode_encMovk, execInst, hbti, Bool.false_eq_true, ↓reduceIte]

/--
Exact 64-bit immediate materialization theorem: executing the 4 emitted raw `BitVec 32` words
`MOVZ` + `MOVK × 3` via `stepsArch 4` writes the exact arbitrary 64-bit constant `imm` into `rd`
and advances `pc` by `16`, leaving all other registers, flags, and memory untouched.
-/
theorem movz_movk_exact_u64 (s : ArmState) (rd : Reg) (imm : BitVec 64)
    (hrd : rd ≠ XZR)
    (htrap : s.trapped = none)
    (hbti : s.btiActive = false)
    (hcode : CodeMatches s.code s.pc (emitConst64 rd imm)) :
    stepsArch 4 s = some { writeGpr s rd imm with pc := s.pc + 16#64 } := by
  rcases hcode with ⟨hc0, hc1, hc2, hc3, _⟩
  have hpc16 : s.pc + 4#64 + 4#64 + 4#64 + 4#64 = s.pc + 16#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have hbeq : (rd == XZR) = false := beq_false_of_ne hrd
  have hcode_w : ∀ v pc', ({ writeGpr s rd v with pc := pc' } : ArmState).code = s.code := by
    intro v pc'; simp only [writeGpr, hbeq, Bool.false_eq_true, ↓reduceIte]
  have htrap_w : ∀ v pc', ({ writeGpr s rd v with pc := pc' } : ArmState).trapped = none := by
    intro v pc'; simp only [writeGpr, hbeq, Bool.false_eq_true, ↓reduceIte]; exact htrap
  have hbti_w : ∀ v pc', ({ writeGpr s rd v with pc := pc' } : ArmState).btiActive = false := by
    intro v pc'; simp only [writeGpr, hbeq, Bool.false_eq_true, ↓reduceIte]; exact hbti
  have hwrite_w : ∀ v1 v2 pc1 pc2,
      { writeGpr { writeGpr s rd v1 with pc := pc1 } rd v2 with pc := pc2 } =
      { writeGpr s rd v2 with pc := pc2 } := by
    intro v1 v2 pc1 pc2
    simp only [writeGpr, hbeq, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext r'; by_cases h : r' = rd <;> simp [h]
  have hread_w : ∀ v pc', readGpr { writeGpr s rd v with pc := pc' } rd = v := by
    intro v pc'; simpa [readGpr] using readGpr_writeGpr_same s rd v hrd
  have h0 : (0#2 : BitVec 2).toNat * 16 = 0 := rfl
  let v0 : BitVec 64 := (imm.extractLsb' 0 16).zeroExtend 64 <<< 0
  let v1 := movkUpdate v0 (imm.extractLsb' 16 16) 1#2
  let v2 := movkUpdate v1 (imm.extractLsb' 32 16) 2#2
  let s1 : ArmState := { writeGpr s rd v0 with pc := s.pc + 4#64 }
  let s2 : ArmState := { writeGpr s rd v1 with pc := s.pc + 4#64 + 4#64 }
  let s3 : ArmState := { writeGpr s rd v2 with pc := s.pc + 4#64 + 4#64 + 4#64 }
  have hstep0 : stepArch s = some s1 := by
    unfold stepArch
    simp only [htrap, hc0, decode_encMovz, execInst, hbti, Bool.false_eq_true, ↓reduceIte, h0, s1, v0]
  have hstep1 : stepArch s1 = some s2 := by
    rw [step_movk s1 rd (imm.extractLsb' 16 16) 1#2 (htrap_w v0 _) (hbti_w v0 _)
      (by show s1.code (s.pc + 4#64) = _; rw [hcode_w]; exact hc1)]
    change some { writeGpr { writeGpr s rd v0 with pc := s.pc + 4#64 } rd
        (movkUpdate (readGpr { writeGpr s rd v0 with pc := s.pc + 4#64 } rd) (imm.extractLsb' 16 16) 1#2)
        with pc := s.pc + 4#64 + 4#64 } = some s2
    rw [hread_w, hwrite_w]
  have hstep2 : stepArch s2 = some s3 := by
    rw [step_movk s2 rd (imm.extractLsb' 32 16) 2#2 (htrap_w v1 _) (hbti_w v1 _)
      (by show s2.code (s.pc + 4#64 + 4#64) = _; rw [hcode_w]; exact hc2)]
    change some { writeGpr { writeGpr s rd v1 with pc := s.pc + 4#64 + 4#64 } rd
        (movkUpdate (readGpr { writeGpr s rd v1 with pc := s.pc + 4#64 + 4#64 } rd) (imm.extractLsb' 32 16) 2#2)
        with pc := s.pc + 4#64 + 4#64 + 4#64 } = some s3
    rw [hread_w, hwrite_w]
  have hstep3 : stepArch s3 = some { writeGpr s rd imm with pc := s.pc + 16#64 } := by
    rw [step_movk s3 rd (imm.extractLsb' 48 16) 3#2 (htrap_w v2 _) (hbti_w v2 _)
      (by show s3.code (s.pc + 4#64 + 4#64 + 4#64) = _; rw [hcode_w]; exact hc3)]
    change some { writeGpr { writeGpr s rd v2 with pc := s.pc + 4#64 + 4#64 + 4#64 } rd
        (movkUpdate (readGpr { writeGpr s rd v2 with pc := s.pc + 4#64 + 4#64 + 4#64 } rd) (imm.extractLsb' 48 16) 3#2)
        with pc := s.pc + 4#64 + 4#64 + 4#64 + 4#64 } = _
    rw [hread_w, hwrite_w, movz_movk_lanes_eq imm, hpc16]
  simp only [stepsArch, hstep0, hstep1, hstep2, hstep3]

/-! ### Core LIR Semantics & CompCert-Style Forward Simulation to Bare 32-Bit AArch64 -/

/-- Virtual slots for the spill-free fragment. State matching tracks all slots
simultaneously, so there can be at most 31. The interval model below allows
arbitrarily many virtual registers with disjoint lifetimes. -/
abbrev VReg := { r : Reg // r ≠ XZR }

/-- LIR 64-bit integer comparison predicates. -/
inductive LirCmp where
  | eq
  | ne
  | ult
  | uge
  | slt
  | sle
  | sgt
  | sge
  deriving DecidableEq, Repr

/-- Exact semantic evaluation of a `LirCmp` on 64-bit operands. -/
def LirCmp.eval : LirCmp → BitVec 64 → BitVec 64 → Bool
  | .eq,  a, b => a == b
  | .ne,  a, b => a != b
  | .ult, a, b => decide (a.toNat < b.toNat)
  | .uge, a, b => decide (b.toNat ≤ a.toNat)
  | .slt, a, b => decide (a.toInt < b.toInt)
  | .sle, a, b => decide (a.toInt ≤ b.toInt)
  | .sgt, a, b => decide (b.toInt < a.toInt)
  | .sge, a, b => decide (b.toInt ≤ a.toInt)

/-- Map a `LirCmp` to its AArch64 condition code. -/
def LirCmp.toCond : LirCmp → Cond
  | .eq  => .eq
  | .ne  => .ne
  | .ult => .lo
  | .uge => .hs
  | .slt => .lt
  | .sle => .le
  | .sgt => .gt
  | .sge => .ge

/-- Soundness of lowering `LirCmp` to `CMP` (`SUBS XZR, lhs, rhs`) + `Cond`. -/
theorem lirCmp_toCond_sound (c : LirCmp) (a b : BitVec 64) :
    Cond.eval c.toCond (addWithCarry a (~~~b) true).2 = c.eval a b := by
  cases c with
  | eq =>
    apply Bool.eq_iff_iff.mpr
    simp only [LirCmp.toCond, LirCmp.eval, cmp_eq_iff_eq, beq_iff_eq]
  | ne =>
    apply Bool.eq_iff_iff.mpr
    have heq := cmp_eq_iff_eq a b
    simp only [LirCmp.toCond, LirCmp.eval, Cond.eval, bne_iff_ne, ne_eq, Bool.not_eq_true']
    cases hz : (addWithCarry a (~~~b) true).2.z with
    | false =>
      simp only [true_iff]
      intro hab
      have htrue := heq.mpr hab
      simp [Cond.eval, hz] at htrue
    | true =>
      constructor
      · intro h; cases h
      · intro hne
        exact absurd (heq.mp (by simpa [Cond.eval] using hz)) hne
  | ult =>
    apply Bool.eq_iff_iff.mpr
    simp only [LirCmp.toCond, LirCmp.eval, cmp_lt_unsigned_iff_lo, decide_eq_true_eq]
  | uge =>
    apply Bool.eq_iff_iff.mpr
    simp only [LirCmp.toCond, LirCmp.eval, cmp_ge_unsigned_iff_hs, decide_eq_true_eq]
  | slt =>
    apply Bool.eq_iff_iff.mpr
    simp only [LirCmp.toCond, LirCmp.eval, cmp_lt_signed_iff_lt, decide_eq_true_eq]
  | sle =>
    apply Bool.eq_iff_iff.mpr
    simp only [LirCmp.toCond, LirCmp.eval, cmp_le_signed_iff_le, decide_eq_true_eq]
  | sgt =>
    apply Bool.eq_iff_iff.mpr
    simp only [LirCmp.toCond, LirCmp.eval, cmp_gt_signed_iff_gt, decide_eq_true_eq]
  | sge =>
    apply Bool.eq_iff_iff.mpr
    simp only [LirCmp.toCond, LirCmp.eval, cmp_ge_signed_iff_ge, decide_eq_true_eq]

/-- Core straight-line 64-bit LIR instruction set lowered by Blaze's Sota backend. -/
inductive LirOp where
  | add       (dst lhs rhs : VReg)
  | sub       (dst lhs rhs : VReg)
  | mul       (dst lhs rhs : VReg)
  | and       (dst lhs rhs : VReg)
  | or        (dst lhs rhs : VReg)
  | xor       (dst lhs rhs : VReg)
  | shl       (dst lhs rhs : VReg)
  | lshr      (dst lhs rhs : VReg)
  | ashr      (dst lhs rhs : VReg)
  | udiv      (dst lhs rhs : VReg)
  | sdiv      (dst lhs rhs : VReg)
  | const64   (dst : VReg) (imm : BitVec 64)
  | cmpSelect (dst : VReg) (cmp : LirCmp) (lhs rhs tVal fVal : VReg)
  | load64    (dst base : VReg) (off : BitVec 12)
  | store64   (src base : VReg) (off : BitVec 12)
  deriving DecidableEq, Repr

/-- LIR virtual execution state. -/
structure LirState where
  vregs : VReg → BitVec 64
  mem   : Mem

/-- Update one virtual register in `LirState`. -/
def LirState.set (ls : LirState) (v : VReg) (val : BitVec 64) : LirState :=
  { ls with vregs := fun v' => if v' = v then val else ls.vregs v' }

/-- Exact operational semantics of a single `LirOp`. -/
def execLirOp (op : LirOp) (ls : LirState) : LirState :=
  match op with
  | .add dst l r       => ls.set dst (ls.vregs l + ls.vregs r)
  | .sub dst l r       => ls.set dst (ls.vregs l - ls.vregs r)
  | .mul dst l r       => ls.set dst (ls.vregs l * ls.vregs r)
  | .and dst l r       => ls.set dst (ls.vregs l &&& ls.vregs r)
  | .or  dst l r       => ls.set dst (ls.vregs l ||| ls.vregs r)
  | .xor dst l r       => ls.set dst (ls.vregs l ^^^ ls.vregs r)
  | .shl dst l r       => ls.set dst (ls.vregs l <<< ((ls.vregs r).toNat % 64))
  | .lshr dst l r      => ls.set dst (ls.vregs l >>> ((ls.vregs r).toNat % 64))
  | .ashr dst l r      => ls.set dst (BitVec.sshiftRight (ls.vregs l) ((ls.vregs r).toNat % 64))
  | .udiv dst l r      => ls.set dst (armUdiv64 (ls.vregs l) (ls.vregs r))
  | .sdiv dst l r      => ls.set dst (armSdiv64 (ls.vregs l) (ls.vregs r))
  | .const64 dst imm   => ls.set dst imm
  | .cmpSelect dst cmp l r t f =>
    ls.set dst (if cmp.eval (ls.vregs l) (ls.vregs r) then ls.vregs t else ls.vregs f)
  | .load64 dst base off =>
    ls.set dst (load64 ls.mem (ls.vregs base + (off.zeroExtend 64 <<< 3)))
  | .store64 src base off =>
    { ls with mem := store64 ls.mem (ls.vregs base + (off.zeroExtend 64 <<< 3)) (ls.vregs src) }

/-- Execute a straight-line basic block of LIR instructions. -/
def execLirBlock : List LirOp → LirState → LirState
  | [], ls => ls
  | op :: rest, ls => execLirBlock rest (execLirOp op ls)

/-- Sota lowering of one `LirOp` directly to raw 32-bit AArch64 machine words. -/
def lowerLirOp (ra : VReg → Reg) : LirOp → List (BitVec 32)
  | .add dst l r       => [encAddReg (ra dst) (ra l) (ra r)]
  | .sub dst l r       => [encSubReg (ra dst) (ra l) (ra r)]
  | .mul dst l r       => [encMul (ra dst) (ra l) (ra r)]
  | .and dst l r       => [encAndReg (ra dst) (ra l) (ra r)]
  | .or  dst l r       => [encOrrReg (ra dst) (ra l) (ra r)]
  | .xor dst l r       => [encEorReg (ra dst) (ra l) (ra r)]
  | .shl dst l r       => [encLslv (ra dst) (ra l) (ra r)]
  | .lshr dst l r      => [encLsrv (ra dst) (ra l) (ra r)]
  | .ashr dst l r      => [encAsrv (ra dst) (ra l) (ra r)]
  | .udiv dst l r      => [encUdiv (ra dst) (ra l) (ra r)]
  | .sdiv dst l r      => [encSdiv (ra dst) (ra l) (ra r)]
  | .const64 dst imm   => emitConst64 (ra dst) imm
  | .cmpSelect dst cmp l r t f =>
    [encCmpReg (ra l) (ra r), encCsel (ra dst) (ra t) (ra f) cmp.toCond]
  | .load64 dst base off  => [encLdrImm64 (ra dst) (ra base) off]
  | .store64 src base off => [encStrImm64 (ra src) (ra base) off]

/-- Sota lowering of a complete LIR basic block directly to raw 32-bit AArch64 machine words. -/
def lowerLirBlock (ra : VReg → Reg) : List LirOp → List (BitVec 32)
  | [] => []
  | op :: rest => lowerLirOp ra op ++ lowerLirBlock ra rest

/-- Valid injective non-XZR register assignment. -/
def ValidAlloc (ra : VReg → Reg) : Prop :=
  (∀ v, ra v ≠ XZR) ∧ (∀ v1 v2, ra v1 = ra v2 → v1 = v2)

/-- The forward simulation admits a concrete register assignment. -/
theorem validAlloc_exists : ∃ ra : VReg → Reg, ValidAlloc ra :=
  ⟨Subtype.val, fun v => v.property, fun _ _ h => Subtype.ext h⟩

/-- CompCert-style state matching invariant between `LirState` and `ArmState`. -/
def StatesMatch (ra : VReg → Reg) (ls : LirState) (as : ArmState) : Prop :=
  as.trapped = none ∧
  as.btiActive = false ∧
  as.mem = ls.mem ∧
  ∀ v, readGpr as (ra v) = ls.vregs v

private theorem readGprSp_eq_readGpr (s : ArmState) (r : Reg) (hr : r ≠ XZR) :
    readGprSp s r = readGpr s r := by
  simp only [readGprSp, readGpr, SP_REG, XZR] at hr ⊢
  simp [hr]

private theorem statesMatch_writeGpr {ra : VReg → Reg} {ls : LirState} {as : ArmState}
    (hra : ValidAlloc ra) (hm : StatesMatch ra ls as) (dst : VReg) (val : BitVec 64)
    (pc' : BitVec 64) :
    StatesMatch ra (ls.set dst val) { writeGpr as (ra dst) val with pc := pc' } := by
  rcases hm with ⟨htrap, hbti, hmem, hregs⟩
  have hrd : ra dst ≠ XZR := hra.1 dst
  have hbeq : (ra dst == XZR) = false := beq_false_of_ne hrd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [writeGpr, hbeq, Bool.false_eq_true, ↓reduceIte]; exact htrap
  · simp only [writeGpr, hbeq, Bool.false_eq_true, ↓reduceIte]; exact hbti
  · simp only [writeGpr, hbeq, Bool.false_eq_true, ↓reduceIte]; exact hmem
  · intro v
    change readGpr (writeGpr as (ra dst) val) (ra v) = (ls.set dst val).vregs v
    by_cases hv : v = dst
    · subst hv
      simp [LirState.set, readGpr_writeGpr_same as (ra v) val hrd]
    · have hne : ra v ≠ ra dst := fun heq => hv (hra.2 v dst heq)
      simp [LirState.set, hv, readGpr_writeGpr_other as (ra dst) (ra v) val hne, hregs v]

private theorem statesMatch_writeGpr_flags {ra : VReg → Reg} {ls : LirState} {as : ArmState}
    (hra : ValidAlloc ra) (hm : StatesMatch ra ls as) (dst : VReg) (val : BitVec 64)
    (pc' : BitVec 64) (nzcv' : PState) :
    StatesMatch ra (ls.set dst val) { writeGpr as (ra dst) val with pc := pc', nzcv := nzcv' } := by
  rcases hm with ⟨htrap, hbti, hmem, hregs⟩
  have hrd : ra dst ≠ XZR := hra.1 dst
  have hbeq : (ra dst == XZR) = false := beq_false_of_ne hrd
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [writeGpr, hbeq, Bool.false_eq_true, ↓reduceIte]; exact htrap
  · simp only [writeGpr, hbeq, Bool.false_eq_true, ↓reduceIte]; exact hbti
  · simp only [writeGpr, hbeq, Bool.false_eq_true, ↓reduceIte]; exact hmem
  · intro v
    change readGpr (writeGpr as (ra dst) val) (ra v) = (ls.set dst val).vregs v
    by_cases hv : v = dst
    · subst hv
      simp [LirState.set, readGpr_writeGpr_same as (ra v) val hrd]
    · have hne : ra v ≠ ra dst := fun heq => hv (hra.2 v dst heq)
      simp [LirState.set, hv, readGpr_writeGpr_other as (ra dst) (ra v) val hne, hregs v]

/-- Single-instruction forward simulation: every lowered `LirOp` refines LIR semantics bit-for-bit. -/
theorem sota_lir_op_refines_aarch64 (ra : VReg → Reg) (op : LirOp) (ls : LirState) (as : ArmState)
    (hra : ValidAlloc ra)
    (hm : StatesMatch ra ls as)
    (hcode : CodeMatches as.code as.pc (lowerLirOp ra op)) :
    ∃ as',
      stepsArch (lowerLirOp ra op).length as = some as' ∧
      as'.code = as.code ∧
      as'.pc = as.pc + BitVec.ofNat 64 (4 * (lowerLirOp ra op).length) ∧
      StatesMatch ra (execLirOp op ls) as' := by
  have ⟨htrap, hbti, hmem, hregs⟩ := hm
  cases op with
  | add dst l r =>
    rcases hcode with ⟨hc0, _⟩
    refine ⟨{ writeGpr as (ra dst) (ls.vregs l + ls.vregs r) with pc := as.pc + 4#64 }, ?_, ?_, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encAddReg, execInst,
        addWithCarry_false_val, hregs]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using statesMatch_writeGpr hra hm dst (ls.vregs l + ls.vregs r) (as.pc + 4#64)
  | sub dst l r =>
    rcases hcode with ⟨hc0, _⟩
    refine ⟨{ writeGpr as (ra dst) (ls.vregs l - ls.vregs r) with pc := as.pc + 4#64 }, ?_, ?_, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encSubReg, execInst,
        addWithCarry_sub_val, hregs]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using statesMatch_writeGpr hra hm dst (ls.vregs l - ls.vregs r) (as.pc + 4#64)
  | mul dst l r =>
    rcases hcode with ⟨hc0, _⟩
    refine ⟨{ writeGpr as (ra dst) (ls.vregs l * ls.vregs r) with pc := as.pc + 4#64 }, ?_, ?_, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encMul, execInst, hregs]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using statesMatch_writeGpr hra hm dst (ls.vregs l * ls.vregs r) (as.pc + 4#64)
  | and dst l r =>
    rcases hcode with ⟨hc0, _⟩
    refine ⟨{ writeGpr as (ra dst) (ls.vregs l &&& ls.vregs r) with pc := as.pc + 4#64 }, ?_, ?_, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encAndReg, execInst, hregs]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using statesMatch_writeGpr hra hm dst (ls.vregs l &&& ls.vregs r) (as.pc + 4#64)
  | or dst l r =>
    rcases hcode with ⟨hc0, _⟩
    refine ⟨{ writeGpr as (ra dst) (ls.vregs l ||| ls.vregs r) with pc := as.pc + 4#64 }, ?_, ?_, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encOrrReg, execInst, hregs]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using statesMatch_writeGpr hra hm dst (ls.vregs l ||| ls.vregs r) (as.pc + 4#64)
  | xor dst l r =>
    rcases hcode with ⟨hc0, _⟩
    refine ⟨{ writeGpr as (ra dst) (ls.vregs l ^^^ ls.vregs r) with pc := as.pc + 4#64 }, ?_, ?_, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encEorReg, execInst, hregs]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using statesMatch_writeGpr hra hm dst (ls.vregs l ^^^ ls.vregs r) (as.pc + 4#64)
  | shl dst l r =>
    rcases hcode with ⟨hc0, _⟩
    refine ⟨{ writeGpr as (ra dst) (ls.vregs l <<< ((ls.vregs r).toNat % 64)) with pc := as.pc + 4#64 }, ?_, ?_, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encLslv, execInst, hregs]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using
        statesMatch_writeGpr hra hm dst (ls.vregs l <<< ((ls.vregs r).toNat % 64)) (as.pc + 4#64)
  | lshr dst l r =>
    rcases hcode with ⟨hc0, _⟩
    refine ⟨{ writeGpr as (ra dst) (ls.vregs l >>> ((ls.vregs r).toNat % 64)) with pc := as.pc + 4#64 }, ?_, ?_, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encLsrv, execInst, hregs]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using
        statesMatch_writeGpr hra hm dst (ls.vregs l >>> ((ls.vregs r).toNat % 64)) (as.pc + 4#64)
  | ashr dst l r =>
    rcases hcode with ⟨hc0, _⟩
    refine ⟨{ writeGpr as (ra dst) (BitVec.sshiftRight (ls.vregs l) ((ls.vregs r).toNat % 64)) with pc := as.pc + 4#64 }, ?_, ?_, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encAsrv, execInst, hregs]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using
        statesMatch_writeGpr hra hm dst (BitVec.sshiftRight (ls.vregs l) ((ls.vregs r).toNat % 64)) (as.pc + 4#64)
  | udiv dst l r =>
    rcases hcode with ⟨hc0, _⟩
    refine ⟨{ writeGpr as (ra dst) (armUdiv64 (ls.vregs l) (ls.vregs r)) with pc := as.pc + 4#64 }, ?_, ?_, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encUdiv, execInst, hregs]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using
        statesMatch_writeGpr hra hm dst (armUdiv64 (ls.vregs l) (ls.vregs r)) (as.pc + 4#64)
  | sdiv dst l r =>
    rcases hcode with ⟨hc0, _⟩
    refine ⟨{ writeGpr as (ra dst) (armSdiv64 (ls.vregs l) (ls.vregs r)) with pc := as.pc + 4#64 }, ?_, ?_, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encSdiv, execInst, hregs]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using
        statesMatch_writeGpr hra hm dst (armSdiv64 (ls.vregs l) (ls.vregs r)) (as.pc + 4#64)
  | const64 dst imm =>
    have h4 := movz_movk_exact_u64 as (ra dst) imm (hra.1 dst) htrap hbti hcode
    refine ⟨{ writeGpr as (ra dst) imm with pc := as.pc + 16#64 }, h4, ?_, rfl, ?_⟩
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using statesMatch_writeGpr hra hm dst imm (as.pc + 16#64)
  | cmpSelect dst cmp l r t f =>
    rcases hcode with ⟨hc0, hc1, _⟩
    have hpc8 : as.pc + 4#64 + 4#64 = as.pc + 8#64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    have hcmp_dec : decode (encCmpReg (ra l) (ra r)) = some (.subsReg XZR (ra l) (ra r)) :=
      decode_encSubsReg XZR (ra l) (ra r)
    let flags := (addWithCarry (ls.vregs l) (~~~(ls.vregs r)) true).2
    let selVal := if cmp.eval (ls.vregs l) (ls.vregs r) then ls.vregs t else ls.vregs f
    let s1 : ArmState := { as with pc := as.pc + 4#64, nzcv := flags }
    have hstep0 : stepArch as = some s1 := by
      simp only [stepArch, htrap, hbti, hc0, hcmp_dec, execInst, Bool.false_eq_true, ↓reduceIte,
        writeGpr_xzr, hregs, s1, flags]
    have hstep1 : stepArch s1 = some { writeGpr as (ra dst) selVal with pc := as.pc + 8#64, nzcv := flags } := by
      have hread : ∀ v, readGpr s1 (ra v) = ls.vregs v := fun v => by simpa [s1, readGpr] using hregs v
      have hcond : cmp.toCond.eval s1.nzcv = cmp.eval (ls.vregs l) (ls.vregs r) :=
        lirCmp_toCond_sound cmp (ls.vregs l) (ls.vregs r)
      have hw : { writeGpr s1 (ra dst) selVal with pc := as.pc + 8#64 } =
                { writeGpr as (ra dst) selVal with pc := as.pc + 8#64, nzcv := flags } := by
        simp only [s1, writeGpr, beq_false_of_ne (hra.1 dst), Bool.false_eq_true, ↓reduceIte]
      have hcsel : stepArch s1 = some { writeGpr s1 (ra dst)
          (if cmp.toCond.eval s1.nzcv then readGpr s1 (ra t) else readGpr s1 (ra f))
          with pc := s1.pc + 4#64 } := by
        unfold stepArch
        simp only [s1, htrap, hbti, hc1, decode_encCsel, execInst, Bool.false_eq_true, ↓reduceIte]
      rw [hcsel, hcond, hread t, hread f]
      show some { writeGpr s1 (ra dst) selVal with pc := as.pc + 4#64 + 4#64 } = _
      rw [hpc8, hw]
    refine ⟨{ writeGpr as (ra dst) selVal with pc := as.pc + 8#64, nzcv := flags }, ?_, ?_, rfl, ?_⟩
    · simp only [lowerLirOp, List.length_cons, List.length_nil, stepsArch, hstep0, hstep1]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp, selVal] using statesMatch_writeGpr_flags hra hm dst selVal (as.pc + 8#64) flags
  | load64 dst base off =>
    rcases hcode with ⟨hc0, _⟩
    have hsp := readGprSp_eq_readGpr as (ra base) (hra.1 base)
    refine ⟨{ writeGpr as (ra dst) (load64 ls.mem (ls.vregs base + (off.zeroExtend 64 <<< 3))) with pc := as.pc + 4#64 }, ?_, ?_, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encLdrImm64, execInst,
        hsp, hregs, hmem]
    · simp [writeGpr, hra.1 dst]
    · simpa [execLirOp] using
        statesMatch_writeGpr hra hm dst (load64 ls.mem (ls.vregs base + (off.zeroExtend 64 <<< 3)))
          (as.pc + 4#64)
  | store64 src base off =>
    rcases hcode with ⟨hc0, _⟩
    have hsp := readGprSp_eq_readGpr as (ra base) (hra.1 base)
    refine ⟨{ as with
        mem := store64 ls.mem (ls.vregs base + (off.zeroExtend 64 <<< 3)) (ls.vregs src),
        pc := as.pc + 4#64 }, ?_, rfl, rfl, ?_⟩
    · simp [lowerLirOp, stepsArch, stepArch, htrap, hbti, hc0, decode_encStrImm64, execInst,
        hsp, hregs, hmem]
    · exact ⟨htrap, hbti, rfl, fun v => by simpa [execLirOp, readGpr] using hregs v⟩

/--
End-to-End `LIR → Bare 32-Bit AArch64` Block Refinement (CompCert-Style Forward Simulation):
Executing the raw 32-bit machine words emitted by `lowerLirBlock ra blk` on `ArmState` via
`decode` + `stepArch` produces the bit-for-bit identical register file and 64-bit byte-addressed
memory as executing `blk` in LIR semantics.
-/
theorem sota_lir_block_refines_aarch64 (ra : VReg → Reg) (blk : List LirOp)
    (ls : LirState) (as : ArmState)
    (hra : ValidAlloc ra)
    (hm : StatesMatch ra ls as)
    (hcode : CodeMatches as.code as.pc (lowerLirBlock ra blk)) :
    ∃ as',
      stepsArch (lowerLirBlock ra blk).length as = some as' ∧
      as'.code = as.code ∧
      as'.pc = as.pc + BitVec.ofNat 64 (4 * (lowerLirBlock ra blk).length) ∧
      StatesMatch ra (execLirBlock blk ls) as' := by
  induction blk generalizing ls as with
  | nil =>
    exact ⟨as, rfl, rfl, by simp [lowerLirBlock], hm⟩
  | cons op rest ih =>
    simp only [lowerLirBlock, List.length_append, execLirBlock] at hcode ⊢
    rw [codeMatches_append] at hcode
    rcases hcode with ⟨hcOp, hcRest⟩
    obtain ⟨as1, hsteps1, hcode1, hpc1, hm1⟩ := sota_lir_op_refines_aarch64 ra op ls as hra hm hcOp
    have hcRest' : CodeMatches as1.code as1.pc (lowerLirBlock ra rest) := by
      rw [hcode1, hpc1]; exact hcRest
    obtain ⟨as2, hsteps2, hcode2, hpc2, hm2⟩ := ih (execLirOp op ls) as1 hm1 hcRest'
    refine ⟨as2, ?_, hcode2.trans hcode1, ?_, hm2⟩
    · rw [stepsArch_add, hsteps1]; exact hsteps2
    · rw [hpc2, hpc1, BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.add_mod_mod, Nat.mod_add_mod]
      congr 1; omega

/-! ### Sota Register Allocation (`mra.rs`) Disjoint Live-Interval Soundness -/

/-- Closed live interval `[start, end_]` for a virtual register in linear-scan RA (`mra.rs`). -/
structure Interval where
  start : Nat
  end_  : Nat
  deriving DecidableEq, Repr

/-- `v` is live at program point `pos`. -/
def LiveAt (iv : VReg → Interval) (pos : Nat) (v : VReg) : Prop :=
  (iv v).start ≤ pos ∧ pos ≤ (iv v).end_

/-- Two intervals overlap iff there exists a program point where both are live. -/
def Overlaps (a b : Interval) : Prop :=
  ∃ pos, a.start ≤ pos ∧ pos ≤ a.end_ ∧ b.start ≤ pos ∧ pos ≤ b.end_

/-- Disjoint-interval register coloring invariant enforced by `crates/blaze-emit/src/opt/mra.rs`. -/
def DisjointIntervalAlloc (iv : VReg → Interval) (ra : VReg → Reg) : Prop :=
  (∀ v, ra v ≠ XZR) ∧ (∀ v1 v2, v1 ≠ v2 → Overlaps (iv v1) (iv v2) → ra v1 ≠ ra v2)

/--
Sota register allocation soundness (`mra.rs`): if `ra` assigns distinct non-`XZR` physical
registers to every pair of overlapping live intervals, writing the physical register of a live
definition `dst` at `pos` stores `val` into `ra dst` while preserving every other virtual register
live at `pos` bit-for-bit.
-/
theorem regalloc_disjoint_intervals_sound (iv : VReg → Interval) (ra : VReg → Reg)
    (pos : Nat) (dst : VReg) (val : BitVec 64) (s : ArmState)
    (halloc : DisjointIntervalAlloc iv ra)
    (hdst : LiveAt iv pos dst) :
    readGpr (writeGpr s (ra dst) val) (ra dst) = val ∧
    ∀ v, v ≠ dst → LiveAt iv pos v →
      readGpr (writeGpr s (ra dst) val) (ra v) = readGpr s (ra v) := by
  refine ⟨readGpr_writeGpr_same s (ra dst) val (halloc.1 dst), ?_⟩
  intro v hne hv
  have hov : Overlaps (iv v) (iv dst) := ⟨pos, hv.1, hv.2, hdst.1, hdst.2⟩
  have hphys : ra v ≠ ra dst := halloc.2 v dst hne hov
  exact readGpr_writeGpr_other s (ra dst) (ra v) val hphys

/-! ### Live intervals for unbounded virtual registers -/

def LiveAtNat (iv : Nat → Interval) (pos : Nat) (v : Nat) : Prop :=
  (iv v).start ≤ pos ∧ pos ≤ (iv v).end_

def DisjointIntervalAllocNat (iv : Nat → Interval) (ra : Nat → Reg) : Prop :=
  (∀ v, ra v ≠ XZR) ∧ (∀ v1 v2, v1 ≠ v2 → Overlaps (iv v1) (iv v2) → ra v1 ≠ ra v2)

/-- The same preservation result holds for unbounded virtual register indices. -/
theorem regalloc_disjoint_intervals_sound_unbounded (iv : Nat → Interval) (ra : Nat → Reg)
    (pos : Nat) (dst : Nat) (val : BitVec 64) (s : ArmState)
    (halloc : DisjointIntervalAllocNat iv ra)
    (hdst : LiveAtNat iv pos dst) :
    readGpr (writeGpr s (ra dst) val) (ra dst) = val ∧
    ∀ v, v ≠ dst → LiveAtNat iv pos v →
      readGpr (writeGpr s (ra dst) val) (ra v) = readGpr s (ra v) := by
  refine ⟨readGpr_writeGpr_same s (ra dst) val (halloc.1 dst), ?_⟩
  intro v hne hv
  have hov : Overlaps (iv v) (iv dst) := ⟨pos, hv.1, hv.2, hdst.1, hdst.2⟩
  have hphys : ra v ≠ ra dst := halloc.2 v dst hne hov
  exact readGpr_writeGpr_other s (ra dst) (ra v) val hphys

/-! ### AAPCS64 Prologue/Epilogue Callee-Saved Register Preservation -/

/-- Exact 6-word AAPCS64 callee-saved prologue saving `x29, x30, x19..x28` into `[sp - 96, sp)`. -/
def aapcs64Prologue : List (BitVec 32) :=
  [ encStpPre64 FP_REG LR_REG SP_REG 0x74#7   -- stp x29, x30, [sp, #-96]!  (-12 * 8 = -96; 0x74 = -12 in 7-bit)
  , encStpOff64 19#5 20#5 SP_REG 2#7          -- stp x19, x20, [sp, #16]
  , encStpOff64 21#5 22#5 SP_REG 4#7          -- stp x21, x22, [sp, #32]
  , encStpOff64 23#5 24#5 SP_REG 6#7          -- stp x23, x24, [sp, #48]
  , encStpOff64 25#5 26#5 SP_REG 8#7          -- stp x25, x26, [sp, #64]
  , encStpOff64 27#5 28#5 SP_REG 10#7 ]       -- stp x27, x28, [sp, #80]

/-- Exact 6-word AAPCS64 callee-saved epilogue restoring `x19..x28, x29, x30` and `sp += 96`. -/
def aapcs64Epilogue : List (BitVec 32) :=
  [ encLdpOff64 27#5 28#5 SP_REG 10#7         -- ldp x27, x28, [sp, #80]
  , encLdpOff64 25#5 26#5 SP_REG 8#7          -- ldp x25, x26, [sp, #64]
  , encLdpOff64 23#5 24#5 SP_REG 6#7          -- ldp x23, x24, [sp, #48]
  , encLdpOff64 21#5 22#5 SP_REG 4#7          -- ldp x21, x22, [sp, #32]
  , encLdpOff64 19#5 20#5 SP_REG 2#7          -- ldp x19, x20, [sp, #16]
  , encLdpPost64 FP_REG LR_REG SP_REG 12#7 ]  -- ldp x29, x30, [sp], #96

/-- Predicate: `r` is one of the 12 AAPCS64 callee-saved GPRs (`x19..x28, x29, x30`). -/
def IsCalleeSaved (r : Reg) : Prop :=
  r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨
  r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = FP_REG ∨ r = LR_REG

private theorem pairOff_neg12 : pairOff64 0x74#7 = (-96#64 : BitVec 64) := rfl
private theorem pairOff_pos12 : pairOff64 12#7 = 96#64 := rfl
private theorem pairOff_2 : pairOff64 2#7 = 16#64 := rfl
private theorem pairOff_4 : pairOff64 4#7 = 32#64 := rfl
private theorem pairOff_6 : pairOff64 6#7 = 48#64 := rfl
private theorem pairOff_8 : pairOff64 8#7 = 64#64 := rfl
private theorem pairOff_10 : pairOff64 10#7 = 80#64 := rfl

/-- Named 12-slot AAPCS64 frame writer so proofs keep `store64` chains opaque and fast in the kernel. -/
def writeFrame64 (m0 : Mem) (base : BitVec 64)
    (v29 v30 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 : BitVec 64) : Mem :=
  let m1  := store64 m0  base v29
  let m2  := store64 m1  (base + 8#64) v30
  let m3  := store64 m2  (base + 16#64) v19
  let m4  := store64 m3  (base + 24#64) v20
  let m5  := store64 m4  (base + 32#64) v21
  let m6  := store64 m5  (base + 40#64) v22
  let m7  := store64 m6  (base + 48#64) v23
  let m8  := store64 m7  (base + 56#64) v24
  let m9  := store64 m8  (base + 64#64) v25
  let m10 := store64 m9  (base + 72#64) v26
  let m11 := store64 m10 (base + 80#64) v27
  store64 m11 (base + 88#64) v28

private theorem frame_slot_load (m0 : Mem) (base : BitVec 64)
    (v29 v30 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 : BitVec 64) :
    let mf := writeFrame64 m0 base v29 v30 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28
    load64 mf base = v29 ∧
    load64 mf (base + 8#64) = v30 ∧
    load64 mf (base + 16#64) = v19 ∧
    load64 mf (base + 24#64) = v20 ∧
    load64 mf (base + 32#64) = v21 ∧
    load64 mf (base + 40#64) = v22 ∧
    load64 mf (base + 48#64) = v23 ∧
    load64 mf (base + 56#64) = v24 ∧
    load64 mf (base + 64#64) = v25 ∧
    load64 mf (base + 72#64) = v26 ∧
    load64 mf (base + 80#64) = v27 ∧
    load64 mf (base + 88#64) = v28 := by
  have hd : ∀ (o1 o2 : Nat), (o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) → o1 + 8 ≤ 96 → o2 + 8 ≤ 96 →
      Disjoint8 (base + BitVec.ofNat 64 o1) (base + BitVec.ofNat 64 o2) :=
    fun o1 o2 hsep h1 h2 => disjoint8_of_sep base o1 o2 hsep h1 h2
  have hd0 : ∀ (o : Nat), 8 ≤ o → o + 8 ≤ 96 → Disjoint8 (base + BitVec.ofNat 64 o) base := by
    intro o ho1 ho2
    simpa using hd o 0 (Or.inr (by omega)) ho2 (by omega)
  dsimp only [writeFrame64]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [store64_load64_disjoint _ _ _ _ (hd0 _ (by omega) (by omega))]
    exact store64_load64_same m0 base v29
  · repeat rw [store64_load64_disjoint _ _ _ _ (hd _ 8 (Or.inr (by omega)) (by omega) (by omega))]
    exact store64_load64_same _ (base + 8#64) v30
  · repeat rw [store64_load64_disjoint _ _ _ _ (hd _ 16 (Or.inr (by omega)) (by omega) (by omega))]
    exact store64_load64_same _ (base + 16#64) v19
  · repeat rw [store64_load64_disjoint _ _ _ _ (hd _ 24 (Or.inr (by omega)) (by omega) (by omega))]
    exact store64_load64_same _ (base + 24#64) v20
  · repeat rw [store64_load64_disjoint _ _ _ _ (hd _ 32 (Or.inr (by omega)) (by omega) (by omega))]
    exact store64_load64_same _ (base + 32#64) v21
  · repeat rw [store64_load64_disjoint _ _ _ _ (hd _ 40 (Or.inr (by omega)) (by omega) (by omega))]
    exact store64_load64_same _ (base + 40#64) v22
  · repeat rw [store64_load64_disjoint _ _ _ _ (hd _ 48 (Or.inr (by omega)) (by omega) (by omega))]
    exact store64_load64_same _ (base + 48#64) v23
  · repeat rw [store64_load64_disjoint _ _ _ _ (hd _ 56 (Or.inr (by omega)) (by omega) (by omega))]
    exact store64_load64_same _ (base + 56#64) v24
  · repeat rw [store64_load64_disjoint _ _ _ _ (hd _ 64 (Or.inr (by omega)) (by omega) (by omega))]
    exact store64_load64_same _ (base + 64#64) v25
  · repeat rw [store64_load64_disjoint _ _ _ _ (hd _ 72 (Or.inr (by omega)) (by omega) (by omega))]
    exact store64_load64_same _ (base + 72#64) v26
  · rw [store64_load64_disjoint _ _ _ _ (hd 88 80 (Or.inr (by omega)) (by omega) (by omega))]
    exact store64_load64_same _ (base + 80#64) v27
  · exact store64_load64_same _ (base + 88#64) v28

/-- Clean helper: one `STP Xt, Xt2, [SP, #imm7*8]!` step. -/
private theorem step_stpPre64_sp (s : ArmState) (rt rt2 : Reg) (imm7 : BitVec 7)
    (htrap : s.trapped = none) (hbti : s.btiActive = false)
    (hcode : s.code s.pc = some (encStpPre64 rt rt2 SP_REG imm7)) :
    stepArch s = some { s with
      sp := s.sp + pairOff64 imm7,
      mem := store64 (store64 s.mem (s.sp + pairOff64 imm7) (readGpr s rt))
               (s.sp + pairOff64 imm7 + 8#64) (readGpr s rt2),
      pc := s.pc + 4#64 } := by
  unfold stepArch
  simp only [htrap, hcode, decode_encStpPre64, execInst, hbti, Bool.false_eq_true, ↓reduceIte,
    readGprSp, writeGprSp, SP_REG, beq_self_eq_true]

/-- Clean helper: one `STP Xt, Xt2, [SP, #imm7*8]` step. -/
private theorem step_stpOff64_sp (s : ArmState) (rt rt2 : Reg) (imm7 : BitVec 7)
    (htrap : s.trapped = none) (hbti : s.btiActive = false)
    (hcode : s.code s.pc = some (encStpOff64 rt rt2 SP_REG imm7)) :
    stepArch s = some { s with
      mem := store64 (store64 s.mem (s.sp + pairOff64 imm7) (readGpr s rt))
               (s.sp + pairOff64 imm7 + 8#64) (readGpr s rt2),
      pc := s.pc + 4#64 } := by
  unfold stepArch
  simp only [htrap, hcode, decode_encStpOff64, execInst, hbti, Bool.false_eq_true, ↓reduceIte,
    readGprSp, SP_REG, beq_self_eq_true]

/-- Clean helper: one `LDP Xt, Xt2, [SP, #imm7*8]` step updates only `rt, rt2, pc`. -/
private theorem step_ldpOff64_sp (s : ArmState) (rt rt2 : Reg) (imm7 : BitVec 7)
    (htrap : s.trapped = none) (hbti : s.btiActive = false)
    (hcode : s.code s.pc = some (encLdpOff64 rt rt2 SP_REG imm7)) :
    stepArch s = some { writeGpr (writeGpr s rt (load64 s.mem (s.sp + pairOff64 imm7)))
                          rt2 (load64 s.mem (s.sp + pairOff64 imm7 + 8#64))
                        with pc := s.pc + 4#64 } := by
  unfold stepArch
  simp only [htrap, hcode, decode_encLdpOff64, execInst, hbti, Bool.false_eq_true, ↓reduceIte,
    readGprSp, SP_REG, beq_self_eq_true]

/-- Clean helper: one `LDP Xt, Xt2, [SP], #imm7*8` step updates `rt, rt2, sp, pc`. -/
private theorem step_ldpPost64_sp (s : ArmState) (rt rt2 : Reg) (imm7 : BitVec 7)
    (htrap : s.trapped = none) (hbti : s.btiActive = false)
    (hcode : s.code s.pc = some (encLdpPost64 rt rt2 SP_REG imm7)) :
    stepArch s = some { writeGpr (writeGpr s rt (load64 s.mem s.sp))
                          rt2 (load64 s.mem (s.sp + 8#64))
                        with sp := s.sp + pairOff64 imm7, pc := s.pc + 4#64 } := by
  unfold stepArch
  simp only [htrap, hcode, decode_encLdpPost64, execInst, hbti, Bool.false_eq_true, ↓reduceIte,
    readGprSp, writeGprSp, SP_REG, beq_self_eq_true]

private theorem writeGpr_code (s : ArmState) (r : Reg) (v : BitVec 64) : (writeGpr s r v).code = s.code := by
  unfold writeGpr; split <;> rfl
private theorem writeGpr_sp (s : ArmState) (r : Reg) (v : BitVec 64) : (writeGpr s r v).sp = s.sp := by
  unfold writeGpr; split <;> rfl
private theorem writeGpr_mem (s : ArmState) (r : Reg) (v : BitVec 64) : (writeGpr s r v).mem = s.mem := by
  unfold writeGpr; split <;> rfl
private theorem writeGpr_trapped (s : ArmState) (r : Reg) (v : BitVec 64) : (writeGpr s r v).trapped = s.trapped := by
  unfold writeGpr; split <;> rfl
private theorem writeGpr_btiActive (s : ArmState) (r : Reg) (v : BitVec 64) : (writeGpr s r v).btiActive = s.btiActive := by
  unfold writeGpr; split <;> rfl

private theorem step_stpOff64_opaque (s : ArmState) (rt rt2 : Reg) (imm7 : BitVec 7) (off1 off2 : BitVec 64)
    (htrap : s.trapped = none) (hbti : s.btiActive = false)
    (hcode : s.code s.pc = some (encStpOff64 rt rt2 SP_REG imm7))
    (hoff1 : pairOff64 imm7 = off1) (hoff2 : s.sp + off1 + 8#64 = s.sp + off2) :
    ∃ s', stepArch s = some s' ∧
      s'.trapped = none ∧ s'.btiActive = false ∧ s'.code = s.code ∧
      s'.sp = s.sp ∧ s'.regs = s.regs ∧ s'.pc = s.pc + 4#64 ∧
      s'.mem = store64 (store64 s.mem (s.sp + off1) (readGpr s rt)) (s.sp + off2) (readGpr s rt2) := by
  refine ⟨{ s with
      mem := store64 (store64 s.mem (s.sp + off1) (readGpr s rt)) (s.sp + off2) (readGpr s rt2),
      pc := s.pc + 4#64 }, ?_, htrap, hbti, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_stpOff64_sp s rt rt2 imm7 htrap hbti hcode, hoff1, hoff2]

private theorem step_ldpOff64_opaque (s : ArmState) (rt rt2 : Reg) (imm7 : BitVec 7)
    (off1 off2 v1 v2 : BitVec 64)
    (hrt1 : rt ≠ XZR) (hrt2 : rt2 ≠ XZR)
    (htrap : s.trapped = none) (hbti : s.btiActive = false)
    (hcode : s.code s.pc = some (encLdpOff64 rt rt2 SP_REG imm7))
    (hoff1 : pairOff64 imm7 = off1) (hoff2 : s.sp + off1 + 8#64 = s.sp + off2)
    (hL1 : load64 s.mem (s.sp + off1) = v1) (hL2 : load64 s.mem (s.sp + off2) = v2) :
    ∃ s', stepArch s = some s' ∧
      s'.trapped = none ∧ s'.btiActive = false ∧ s'.code = s.code ∧
      s'.sp = s.sp ∧ s'.mem = s.mem ∧ s'.pc = s.pc + 4#64 ∧
      (∀ r, readGpr s' r = if r = rt2 then v2 else if r = rt then v1 else readGpr s r) := by
  refine ⟨{ writeGpr (writeGpr s rt v1) rt2 v2 with pc := s.pc + 4#64 },
    ?_, by simp only [writeGpr_trapped, htrap], by simp only [writeGpr_btiActive, hbti],
    by simp only [writeGpr_code], by simp only [writeGpr_sp], by simp only [writeGpr_mem], rfl, ?_⟩
  · rw [step_ldpOff64_sp s rt rt2 imm7 htrap hbti hcode, hoff1, hoff2, hL1, hL2]
  · intro r
    change readGpr (writeGpr (writeGpr s rt v1) rt2 v2) r = _
    by_cases h2 : r = rt2
    · subst h2; simp only [↓reduceIte, readGpr_writeGpr_same _ _ _ hrt2]
    · simp only [h2, ↓reduceIte, readGpr_writeGpr_other _ _ _ _ h2]
      by_cases h1 : r = rt
      · subst h1; simp only [↓reduceIte, readGpr_writeGpr_same _ _ _ hrt1]
      · simp only [h1, ↓reduceIte, readGpr_writeGpr_other _ _ _ _ h1]

private theorem step_ldpPost64_opaque (s : ArmState) (rt rt2 : Reg) (imm7 : BitVec 7)
    (spEnd v1 v2 : BitVec 64)
    (hrt1 : rt ≠ XZR) (hrt2 : rt2 ≠ XZR)
    (htrap : s.trapped = none) (hbti : s.btiActive = false)
    (hcode : s.code s.pc = some (encLdpPost64 rt rt2 SP_REG imm7))
    (hspR : s.sp + pairOff64 imm7 = spEnd)
    (hL1 : load64 s.mem s.sp = v1) (hL2 : load64 s.mem (s.sp + 8#64) = v2) :
    ∃ s', stepArch s = some s' ∧
      s'.sp = spEnd ∧
      (∀ r, readGpr s' r = if r = rt2 then v2 else if r = rt then v1 else readGpr s r) := by
  refine ⟨{ writeGpr (writeGpr s rt v1) rt2 v2 with sp := spEnd, pc := s.pc + 4#64 },
    ?_, rfl, ?_⟩
  · rw [step_ldpPost64_sp s rt rt2 imm7 htrap hbti hcode, hspR, hL1, hL2]
  · intro r
    change readGpr (writeGpr (writeGpr s rt v1) rt2 v2) r = _
    by_cases h2 : r = rt2
    · subst h2; simp only [↓reduceIte, readGpr_writeGpr_same _ _ _ hrt2]
    · simp only [h2, ↓reduceIte, readGpr_writeGpr_other _ _ _ _ h2]
      by_cases h1 : r = rt
      · subst h1; simp only [↓reduceIte, readGpr_writeGpr_same _ _ _ hrt1]
      · simp only [h1, ↓reduceIte, readGpr_writeGpr_other _ _ _ _ h1]

private theorem readGpr_of_regs_eq {s1 s2 : ArmState} (h : s1.regs = s2.regs) (r : Reg) :
    readGpr s1 r = readGpr s2 r := by
  unfold readGpr; rw [h]

/-- Separate lemma for the 6-word AAPCS64 prologue using opaque intermediate states. -/
private theorem aapcs64_prologue_runs (s0 : ArmState)
    (htrap0 : s0.trapped = none) (hbti0 : s0.btiActive = false)
    (hproCode : CodeMatches s0.code s0.pc aapcs64Prologue) :
    ∃ sPro, stepsArch 6 s0 = some sPro ∧
      sPro.sp = s0.sp + (-96#64) ∧
      sPro.mem = writeFrame64 s0.mem (s0.sp + (-96#64))
        (readGpr s0 FP_REG) (readGpr s0 LR_REG)
        (readGpr s0 19#5) (readGpr s0 20#5) (readGpr s0 21#5) (readGpr s0 22#5)
        (readGpr s0 23#5) (readGpr s0 24#5) (readGpr s0 25#5) (readGpr s0 26#5)
        (readGpr s0 27#5) (readGpr s0 28#5) := by
  rcases hproCode with ⟨hp0, hp1, hp2, hp3, hp4, hp5, _⟩
  let base := s0.sp + (-96#64)
  have ha1 : base + 16#64 + 8#64 = base + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : base + 32#64 + 8#64 = base + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : base + 48#64 + 8#64 = base + 56#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : base + 64#64 + 8#64 = base + 72#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : base + 80#64 + 8#64 = base + 88#64 := by rw [BitVec.add_assoc]; rfl
  have hst0 : ∃ s1, stepArch s0 = some s1 ∧
      s1.trapped = none ∧ s1.btiActive = false ∧ s1.code = s0.code ∧
      s1.sp = base ∧ s1.regs = s0.regs ∧ s1.pc = s0.pc + 4#64 ∧
      s1.mem = store64 (store64 s0.mem base (readGpr s0 FP_REG)) (base + 8#64) (readGpr s0 LR_REG) := by
    let s1 : ArmState :=
      { s0 with
        sp := base,
        mem := store64 (store64 s0.mem base (readGpr s0 FP_REG)) (base + 8#64) (readGpr s0 LR_REG),
        pc := s0.pc + 4#64 }
    refine ⟨s1, ?_, htrap0, hbti0, rfl, rfl, rfl, rfl, rfl⟩
    rw [step_stpPre64_sp s0 FP_REG LR_REG 0x74#7 htrap0 hbti0 hp0, pairOff_neg12]
  obtain ⟨s1, hs1, ht1, hb1, hc1, hsp1, hreg1, hpc1, hm1⟩ := hst0
  obtain ⟨s2, hs2, ht2, hb2, hc2, hsp2, hreg2, hpc2, hm2⟩ :=
    step_stpOff64_opaque s1 19#5 20#5 2#7 16#64 24#64 ht1 hb1
      (by rw [hc1, hpc1]; exact hp1) pairOff_2 (by rw [hsp1]; exact ha1)
  obtain ⟨s3, hs3, ht3, hb3, hc3, hsp3, hreg3, hpc3, hm3⟩ :=
    step_stpOff64_opaque s2 21#5 22#5 4#7 32#64 40#64 ht2 hb2
      (by rw [hc2, hc1, hpc2, hpc1]; exact hp2) pairOff_4 (by rw [hsp2, hsp1]; exact ha2)
  obtain ⟨s4, hs4, ht4, hb4, hc4, hsp4, hreg4, hpc4, hm4⟩ :=
    step_stpOff64_opaque s3 23#5 24#5 6#7 48#64 56#64 ht3 hb3
      (by rw [hc3, hc2, hc1, hpc3, hpc2, hpc1]; exact hp3) pairOff_6 (by rw [hsp3, hsp2, hsp1]; exact ha3)
  obtain ⟨s5, hs5, ht5, hb5, hc5, hsp5, hreg5, hpc5, hm5⟩ :=
    step_stpOff64_opaque s4 25#5 26#5 8#7 64#64 72#64 ht4 hb4
      (by rw [hc4, hc3, hc2, hc1, hpc4, hpc3, hpc2, hpc1]; exact hp4) pairOff_8
      (by rw [hsp4, hsp3, hsp2, hsp1]; exact ha4)
  obtain ⟨s6, hs6, _, _, _, hsp6, _, _, hm6⟩ :=
    step_stpOff64_opaque s5 27#5 28#5 10#7 80#64 88#64 ht5 hb5
      (by rw [hc5, hc4, hc3, hc2, hc1, hpc5, hpc4, hpc3, hpc2, hpc1]; exact hp5) pairOff_10
      (by rw [hsp5, hsp4, hsp3, hsp2, hsp1]; exact ha5)
  refine ⟨s6, ?_, ?_, ?_⟩
  · simp only [stepsArch, hs1, hs2, hs3, hs4, hs5, hs6]
  · rw [hsp6, hsp5, hsp4, hsp3, hsp2, hsp1]
  · dsimp only [writeFrame64]
    rw [hm6, hm5, hm4, hm3, hm2, hm1, hsp5, hsp4, hsp3, hsp2, hsp1]
    rw [readGpr_of_regs_eq (hreg5.trans (hreg4.trans (hreg3.trans (hreg2.trans hreg1)))),
        readGpr_of_regs_eq (hreg5.trans (hreg4.trans (hreg3.trans (hreg2.trans hreg1)))),
        readGpr_of_regs_eq (hreg4.trans (hreg3.trans (hreg2.trans hreg1))),
        readGpr_of_regs_eq (hreg4.trans (hreg3.trans (hreg2.trans hreg1))),
        readGpr_of_regs_eq (hreg3.trans (hreg2.trans hreg1)),
        readGpr_of_regs_eq (hreg3.trans (hreg2.trans hreg1)),
        readGpr_of_regs_eq (hreg2.trans hreg1),
        readGpr_of_regs_eq (hreg2.trans hreg1),
        readGpr_of_regs_eq hreg1,
        readGpr_of_regs_eq hreg1]

/-- Separate lemma for the 6-word AAPCS64 epilogue using opaque intermediate states. -/
private theorem aapcs64_epilogue_runs (sBody : ArmState) (base spEnd : BitVec 64)
    (v29 v30 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 : BitVec 64)
    (htrapB : sBody.trapped = none) (hbtiB : sBody.btiActive = false)
    (hepiCode : CodeMatches sBody.code sBody.pc aapcs64Epilogue)
    (hspB : sBody.sp = base)
    (hspR : base + 96#64 = spEnd)
    (hL29 : load64 sBody.mem base = v29)
    (hL30 : load64 sBody.mem (base + 8#64) = v30)
    (hL19 : load64 sBody.mem (base + 16#64) = v19)
    (hL20 : load64 sBody.mem (base + 24#64) = v20)
    (hL21 : load64 sBody.mem (base + 32#64) = v21)
    (hL22 : load64 sBody.mem (base + 40#64) = v22)
    (hL23 : load64 sBody.mem (base + 48#64) = v23)
    (hL24 : load64 sBody.mem (base + 56#64) = v24)
    (hL25 : load64 sBody.mem (base + 64#64) = v25)
    (hL26 : load64 sBody.mem (base + 72#64) = v26)
    (hL27 : load64 sBody.mem (base + 80#64) = v27)
    (hL28 : load64 sBody.mem (base + 88#64) = v28) :
    ∃ sEnd, stepsArch 6 sBody = some sEnd ∧
      sEnd.sp = spEnd ∧
      readGpr sEnd 19#5 = v19 ∧ readGpr sEnd 20#5 = v20 ∧
      readGpr sEnd 21#5 = v21 ∧ readGpr sEnd 22#5 = v22 ∧
      readGpr sEnd 23#5 = v23 ∧ readGpr sEnd 24#5 = v24 ∧
      readGpr sEnd 25#5 = v25 ∧ readGpr sEnd 26#5 = v26 ∧
      readGpr sEnd 27#5 = v27 ∧ readGpr sEnd 28#5 = v28 ∧
      readGpr sEnd FP_REG = v29 ∧ readGpr sEnd LR_REG = v30 := by
  rcases hepiCode with ⟨he0, he1, he2, he3, he4, he5, _⟩
  have ha1 : base + 16#64 + 8#64 = base + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : base + 32#64 + 8#64 = base + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : base + 48#64 + 8#64 = base + 56#64 := by rw [BitVec.add_assoc]; rfl
  have ha4 : base + 64#64 + 8#64 = base + 72#64 := by rw [BitVec.add_assoc]; rfl
  have ha5 : base + 80#64 + 8#64 = base + 88#64 := by rw [BitVec.add_assoc]; rfl
  obtain ⟨s1, hs1, ht1, hb1, hc1, hsp1, hm1, hpc1, hr1⟩ :=
    step_ldpOff64_opaque sBody 27#5 28#5 10#7 80#64 88#64 v27 v28
      (by decide) (by decide) htrapB hbtiB he0 pairOff_10 (by rw [hspB]; exact ha5)
      (by rw [hspB]; exact hL27) (by rw [hspB]; exact hL28)
  obtain ⟨s2, hs2, ht2, hb2, hc2, hsp2, hm2, hpc2, hr2⟩ :=
    step_ldpOff64_opaque s1 25#5 26#5 8#7 64#64 72#64 v25 v26
      (by decide) (by decide) ht1 hb1 (by rw [hc1, hpc1]; exact he1) pairOff_8
      (by rw [hsp1, hspB]; exact ha4) (by rw [hm1, hsp1, hspB]; exact hL25)
      (by rw [hm1, hsp1, hspB]; exact hL26)
  obtain ⟨s3, hs3, ht3, hb3, hc3, hsp3, hm3, hpc3, hr3⟩ :=
    step_ldpOff64_opaque s2 23#5 24#5 6#7 48#64 56#64 v23 v24
      (by decide) (by decide) ht2 hb2 (by rw [hc2, hc1, hpc2, hpc1]; exact he2) pairOff_6
      (by rw [hsp2, hsp1, hspB]; exact ha3) (by rw [hm2, hm1, hsp2, hsp1, hspB]; exact hL23)
      (by rw [hm2, hm1, hsp2, hsp1, hspB]; exact hL24)
  obtain ⟨s4, hs4, ht4, hb4, hc4, hsp4, hm4, hpc4, hr4⟩ :=
    step_ldpOff64_opaque s3 21#5 22#5 4#7 32#64 40#64 v21 v22
      (by decide) (by decide) ht3 hb3 (by rw [hc3, hc2, hc1, hpc3, hpc2, hpc1]; exact he3) pairOff_4
      (by rw [hsp3, hsp2, hsp1, hspB]; exact ha2)
      (by rw [hm3, hm2, hm1, hsp3, hsp2, hsp1, hspB]; exact hL21)
      (by rw [hm3, hm2, hm1, hsp3, hsp2, hsp1, hspB]; exact hL22)
  obtain ⟨s5, hs5, ht5, hb5, hc5, hsp5, hm5, hpc5, hr5⟩ :=
    step_ldpOff64_opaque s4 19#5 20#5 2#7 16#64 24#64 v19 v20
      (by decide) (by decide) ht4 hb4
      (by rw [hc4, hc3, hc2, hc1, hpc4, hpc3, hpc2, hpc1]; exact he4) pairOff_2
      (by rw [hsp4, hsp3, hsp2, hsp1, hspB]; exact ha1)
      (by rw [hm4, hm3, hm2, hm1, hsp4, hsp3, hsp2, hsp1, hspB]; exact hL19)
      (by rw [hm4, hm3, hm2, hm1, hsp4, hsp3, hsp2, hsp1, hspB]; exact hL20)
  obtain ⟨s6, hs6, hsp6, hr6⟩ :=
    step_ldpPost64_opaque s5 FP_REG LR_REG 12#7 spEnd v29 v30
      (by decide) (by decide) ht5 hb5
      (by rw [hc5, hc4, hc3, hc2, hc1, hpc5, hpc4, hpc3, hpc2, hpc1]; exact he5)
      (by rw [hsp5, hsp4, hsp3, hsp2, hsp1, hspB, pairOff_pos12]; exact hspR)
      (by rw [hm5, hm4, hm3, hm2, hm1, hsp5, hsp4, hsp3, hsp2, hsp1, hspB]; exact hL29)
      (by rw [hm5, hm4, hm3, hm2, hm1, hsp5, hsp4, hsp3, hsp2, hsp1, hspB]; exact hL30)
  refine ⟨s6, ?_, hsp6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [stepsArch, hs1, hs2, hs3, hs4, hs5, hs6]
  · simp [hr6, hr5, FP_REG, LR_REG]
  · simp [hr6, hr5, FP_REG, LR_REG]
  · simp [hr6, hr5, hr4, FP_REG, LR_REG]
  · simp [hr6, hr5, hr4, FP_REG, LR_REG]
  · simp [hr6, hr5, hr4, hr3, FP_REG, LR_REG]
  · simp [hr6, hr5, hr4, hr3, FP_REG, LR_REG]
  · simp [hr6, hr5, hr4, hr3, hr2, FP_REG, LR_REG]
  · simp [hr6, hr5, hr4, hr3, hr2, FP_REG, LR_REG]
  · simp [hr6, hr5, hr4, hr3, hr2, hr1, FP_REG, LR_REG]
  · simp [hr6, hr5, hr4, hr3, hr2, hr1, FP_REG, LR_REG]
  · simp [hr6, FP_REG, LR_REG]
  · simp [hr6, LR_REG]

/--
AAPCS64 Callee-Saved Register & Stack Frame Preservation:
For any initial state `s0`, executing the raw 6-word `STP` prologue (`aapcs64Prologue`) yields
state `sPro` with `sp = s0.sp - 96`. For ANY subsequent body execution ending at `sBody` that
leaves `sp = sPro.sp` and does not corrupt the 96-byte saved frame `[sPro.sp, sPro.sp + 96)`,
executing the raw 6-word `LDP` epilogue (`aapcs64Epilogue`) terminates in `sEnd` with:
- `sEnd.sp = s0.sp`, and
- `∀ r, IsCalleeSaved r → readGpr sEnd r = readGpr s0 r` (`x19..x28`, `x29`, `x30` restored identically!).
-/
theorem aapcs64_callee_saved_preserved (s0 sBody : ArmState)
    (htrap0 : s0.trapped = none) (hbti0 : s0.btiActive = false)
    (hproCode : CodeMatches s0.code s0.pc aapcs64Prologue)
    (htrapB : sBody.trapped = none) (hbtiB : sBody.btiActive = false)
    (hepiCode : CodeMatches sBody.code sBody.pc aapcs64Epilogue)
    (hspB : sBody.sp = s0.sp + (-96#64))
    (hframe : ∀ (sPro : ArmState), stepsArch 6 s0 = some sPro →
      ∀ (off : BitVec 64), off.toNat < 96 →
        sBody.mem (sPro.sp + off) = sPro.mem (sPro.sp + off)) :
    ∃ sPro sEnd,
      stepsArch 6 s0 = some sPro ∧
      stepsArch 6 sBody = some sEnd ∧
      sEnd.sp = s0.sp ∧
      (∀ r, IsCalleeSaved r → readGpr sEnd r = readGpr s0 r) := by
  obtain ⟨sPro, hsPro, hspPro, hmemPro⟩ := aapcs64_prologue_runs s0 htrap0 hbti0 hproCode
  let base := s0.sp + (-96#64)
  have hload_eq : ∀ (off : BitVec 64), off.toNat + 8 ≤ 96 →
      load64 sBody.mem (base + off) = load64 sPro.mem (base + off) := by
    intro off hoff
    have hb : ∀ (k : BitVec 64), k.toNat < 8 →
        sBody.mem (base + off + k) = sPro.mem (base + off + k) := by
      intro k hk
      have hsum : base + off + k = sPro.sp + (off + k) := by rw [hspPro, BitVec.add_assoc]
      have hlt : (off + k).toNat < 96 := by rw [BitVec.toNat_add]; omega
      rw [hsum]
      exact hframe sPro hsPro (off + k) hlt
    have hb0 : sBody.mem (base + off) = sPro.mem (base + off) := by simpa using hb 0#64 (by decide)
    simp only [load64,
      hb 7#64 (by decide), hb 6#64 (by decide), hb 5#64 (by decide), hb 4#64 (by decide),
      hb 3#64 (by decide), hb 2#64 (by decide), hb 1#64 (by decide), hb0]
  have hload0 : load64 sBody.mem base = load64 sPro.mem base := by
    simpa using hload_eq 0#64 (by decide)
  have hslots := frame_slot_load s0.mem base
    (readGpr s0 FP_REG) (readGpr s0 LR_REG)
    (readGpr s0 19#5) (readGpr s0 20#5) (readGpr s0 21#5) (readGpr s0 22#5)
    (readGpr s0 23#5) (readGpr s0 24#5) (readGpr s0 25#5) (readGpr s0 26#5)
    (readGpr s0 27#5) (readGpr s0 28#5)
  rw [← hmemPro] at hslots
  have hspR : base + 96#64 = s0.sp := by
    simp only [base, BitVec.add_assoc]
    have : (-96#64 : BitVec 64) + 96#64 = 0#64 := rfl
    rw [this, BitVec.add_zero]
  obtain ⟨sEnd, hsEnd, hspEnd, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr27, hr28, hr29, hr30⟩ :=
    aapcs64_epilogue_runs sBody base s0.sp
      (readGpr s0 FP_REG) (readGpr s0 LR_REG)
      (readGpr s0 19#5) (readGpr s0 20#5) (readGpr s0 21#5) (readGpr s0 22#5)
      (readGpr s0 23#5) (readGpr s0 24#5) (readGpr s0 25#5) (readGpr s0 26#5)
      (readGpr s0 27#5) (readGpr s0 28#5)
      htrapB hbtiB hepiCode hspB hspR
      (hload0.trans hslots.1)
      ((hload_eq 8#64 (by decide)).trans hslots.2.1)
      ((hload_eq 16#64 (by decide)).trans hslots.2.2.1)
      ((hload_eq 24#64 (by decide)).trans hslots.2.2.2.1)
      ((hload_eq 32#64 (by decide)).trans hslots.2.2.2.2.1)
      ((hload_eq 40#64 (by decide)).trans hslots.2.2.2.2.2.1)
      ((hload_eq 48#64 (by decide)).trans hslots.2.2.2.2.2.2.1)
      ((hload_eq 56#64 (by decide)).trans hslots.2.2.2.2.2.2.2.1)
      ((hload_eq 64#64 (by decide)).trans hslots.2.2.2.2.2.2.2.2.1)
      ((hload_eq 72#64 (by decide)).trans hslots.2.2.2.2.2.2.2.2.2.1)
      ((hload_eq 80#64 (by decide)).trans hslots.2.2.2.2.2.2.2.2.2.2.1)
      ((hload_eq 88#64 (by decide)).trans hslots.2.2.2.2.2.2.2.2.2.2.2)
  refine ⟨sPro, sEnd, hsPro, hsEnd, hspEnd, ?_⟩
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hr19
  · exact hr20
  · exact hr21
  · exact hr22
  · exact hr23
  · exact hr24
  · exact hr25
  · exact hr26
  · exact hr27
  · exact hr28
  · exact hr29
  · exact hr30

end BlazeAarch64
