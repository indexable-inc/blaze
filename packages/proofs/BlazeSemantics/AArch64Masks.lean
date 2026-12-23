import BlazeSemantics.AArch64

namespace BlazeSemantics.AArch64Masks

open BlazeAarch64

private theorem extract_of_mask_eq (w mask bits : BitVec 32)
    (h : (w &&& mask) = bits) (start len : Nat)
    (hmask : mask.extractLsb' start len = BitVec.allOnes len) :
    w.extractLsb' start len = bits.extractLsb' start len := by
  ext i hi
  have h1 := congrArg (fun bv : BitVec 32 => bv.getLsbD (start + i)) h
  have h2 := congrArg (fun bv : BitVec len => bv.getLsbD i) hmask
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
             BitVec.getLsbD_allOnes] at h2
  simp only [BitVec.getLsbD_and, h2, Bool.and_true] at h1
  simp only [BitVec.getElem_extractLsb']
  exact h1

/-- Any `SVC` raw 32-bit word fails `BlazeAarch64.decode` (`decode w = none`). -/
theorem decode_eq_none_of_isSvcWord (w : BitVec 32) (h : isSvcWord w = true) :
    decode w = none := by
  simp only [isSvcWord, beq_iff_eq] at h
  have h21 : w.extractLsb' 21 11 = 0b11010100000#11 :=
    extract_of_mask_eq w SVC_MASK SVC_BITS h 21 11 (by decide)
  have h22 : w.extractLsb' 22 10 = 0b1101010000#10 :=
    extract_of_mask_eq w SVC_MASK SVC_BITS h 22 10 (by decide)
  have h23 : w.extractLsb' 23 9 = 0b110101000#9 :=
    extract_of_mask_eq w SVC_MASK SVC_BITS h 23 9 (by decide)
  have h24 : w.extractLsb' 24 8 = 0b11010100#8 :=
    extract_of_mask_eq w SVC_MASK SVC_BITS h 24 8 (by decide)
  have h26 : w.extractLsb' 26 6 = 0b110101#6 :=
    extract_of_mask_eq w SVC_MASK SVC_BITS h 26 6 (by decide)
  have h0 : w.extractLsb' 0 5 = 0b00001#5 :=
    extract_of_mask_eq w SVC_MASK SVC_BITS h 0 5 (by decide)
  have hne : ∀ (c : BitVec 32), c.extractLsb' 21 11 ≠ 0b11010100000#11 → (w == c) = false := by
    intro c hc; apply beq_false_of_ne; intro heq; subst heq; exact hc h21
  simp [decode, h21, h22, h23, h24, h26, h0,
        hne 0xD503201F#32 (by decide), hne 0xD503229F#32 (by decide),
        hne 0xD50330FF#32 (by decide), hne 0xD503245F#32 (by decide),
        hne 0xD503403F#32 (by decide), hne 0xD503413F#32 (by decide)]

/-- Any `MRS` raw 32-bit word fails `BlazeAarch64.decode` (`decode w = none`). -/
theorem decode_eq_none_of_isMrsWord (w : BitVec 32) (h : isMrsWord w = true) :
    decode w = none := by
  simp only [isMrsWord, beq_iff_eq] at h
  have h20 : w.extractLsb' 20 12 = 0xD53#12 :=
    extract_of_mask_eq w MRS_MASK MRS_BITS h 20 12 (by decide)
  have h21 : w.extractLsb' 21 11 = 0b11010101001#11 :=
    extract_of_mask_eq w MRS_MASK MRS_BITS h 21 11 (by decide)
  have h22 : w.extractLsb' 22 10 = 0b1101010100#10 :=
    extract_of_mask_eq w MRS_MASK MRS_BITS h 22 10 (by decide)
  have h23 : w.extractLsb' 23 9 = 0b110101010#9 :=
    extract_of_mask_eq w MRS_MASK MRS_BITS h 23 9 (by decide)
  have h24 : w.extractLsb' 24 8 = 0b11010101#8 :=
    extract_of_mask_eq w MRS_MASK MRS_BITS h 24 8 (by decide)
  have h26 : w.extractLsb' 26 6 = 0b110101#6 :=
    extract_of_mask_eq w MRS_MASK MRS_BITS h 26 6 (by decide)
  have hne : ∀ (c : BitVec 32), c.extractLsb' 20 12 ≠ 0xD53#12 → (w == c) = false := by
    intro c hc; apply beq_false_of_ne; intro heq; subst heq; exact hc h20
  have h10 : w.extractLsb' 10 22 ≠ 0b1101011000011111000000#22 ∧
             w.extractLsb' 10 22 ≠ 0b1101011000111111000000#22 ∧
             w.extractLsb' 10 22 ≠ 0b1101011001011111000000#22 := by
    refine ⟨?_, ?_, ?_⟩ <;> (
      intro heq
      have hsub := congrArg (fun bv : BitVec 22 => bv.extractLsb' 10 12) heq
      have hcomp : (w.extractLsb' 10 22).extractLsb' 10 12 = w.extractLsb' 20 12 := by
        ext i hi
        simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
        have hlt : 10 + i < 22 := by omega
        have hsum : 10 + (10 + i) = 20 + i := by omega
        simp [hlt, hsum]
      rw [hcomp, h20] at hsub
      exact absurd hsub (by decide))
  simp [decode, h21, h22, h23, h24, h26, h10.1, h10.2.1, h10.2.2,
        hne 0xD503201F#32 (by decide), hne 0xD503229F#32 (by decide),
        hne 0xD50330FF#32 (by decide), hne 0xD503245F#32 (by decide),
        hne 0xD503403F#32 (by decide), hne 0xD503413F#32 (by decide)]

/-- Every `BlazeAarch64.ArmInst` encodes to a non-`SVC`, non-`MRS` word. -/
theorem isSvcWord_encInst (inst : AArch64.Inst) : isSvcWord (AArch64.encode inst) = false := by
  cases h : isSvcWord (AArch64.encode inst) with
  | false => rfl
  | true =>
    have hnone := decode_eq_none_of_isSvcWord (AArch64.encode inst) h
    have hdec : decode (AArch64.encode inst) = some inst := BlazeAarch64.decode_encInst inst
    rw [hdec] at hnone; cases hnone

theorem isMrsWord_encInst (inst : AArch64.Inst) : isMrsWord (AArch64.encode inst) = false := by
  cases h : isMrsWord (AArch64.encode inst) with
  | false => rfl
  | true =>
    have hnone := decode_eq_none_of_isMrsWord (AArch64.encode inst) h
    have hdec : decode (AArch64.encode inst) = some inst := BlazeAarch64.decode_encInst inst
    rw [hdec] at hnone; cases hnone

end BlazeSemantics.AArch64Masks
