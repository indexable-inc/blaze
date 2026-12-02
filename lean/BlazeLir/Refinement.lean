import BlazeLir.Semantics

/-!
# BlazeLir.Refinement — Machine-Checked Optimization Refinement Theorems (Alive2-in-Lean)

Proves the soundness of Blaze's core `blaze-lir` optimization passes against
`BlazeLir.Semantics`:
1. **`assume_bce_refinement`**: under `Op::Assume (i < len)`, eliding a slice bounds check
   refines the original semantics (100% sound!).
2. **`bce_implies_sound`**: every relational implication arm of `bce.rs::implies` is sound
   for all 64-bit bitvectors!
3. **`loop_versioning_bce_hoist_refinement`**: `bce_hoist.rs` loop versioning (`if n ≤ len`
   fast unchecked loop vs untouched slow checked loop) is observationally identical to the
   original checked loop for ALL `n`, `len`, `base`, and `mem`!
4. **`soa_disjoint_store_load_forwarding`**: storing to `Soa` column `c2` does not alter
   loading from disjoint column `c1` (`c1 ≠ c2`, within slab capacity `cap` without wrap).
5. **`pic_devirt_guard_refinement` & `pic_devirt_bimorphic_refinement`**: guarded mono/bi
   PIC devirtualization (`devirt.rs`) is observationally identical for ALL inputs whenever
   `resolve expectedVt = directFn`!
6. **Core bitvector `egraph.rs` algebraic rewrites** (`x + 0 = x`, `x ^ x = 0`,
   `(x + c1) + c2 = x + (c1 + c2)`, `(x - c1) - c2 = x - (c1 + c2)`, `x + (y - x) = y`,
   `x + (-x) = 0` including `i64::MIN`, `x * {3, 5, 9}` shift-add strength reductions,
   `rotl` equivalence, `u4` mask idempotence, `i4` sign-ext idempotence, `trunc(zext x) = x`).
7. **Formal Audit Finding (`poison_gvn_counterexample`)**: constructive proof that
   GVN-replacing flagless `add a, b` with dominating `add nuw a, b` without clearing `NUW`
   violates Alive2 refinement on `(u64::MAX, 1)` (flagged from our audit of
   `crates/blaze-lir/src/simplify/egraph.rs` lines 1366, 1723, 2183!).

Core Lean 4 only (no Mathlib, zero `sorry`, zero custom axioms).
-/

namespace BlazeLir

/-! ### 1. Bounds-Check Elimination (`bce.rs`) & Loop-Versioning (`bce_hoist.rs`) -/

/-- `Op::Assume (i <u len)` BCE Refinement (`bce.rs`):
    Under `Op::Assume (i <u len)`, replacing `checkedLoad(base, len, i)` (which traps on OOB)
    with `uncheckedLoad(base, i)` refines the original semantics (100% sound!). -/
theorem assume_bce_refinement (mem : Mem) (base len i : BitVec 64) :
    Refines (assumeThen (i.ult len) (checkedLoad mem base len i))
            (assumeThen (i.ult len) (uncheckedLoad mem base i)) := by
  intro hnotub
  cases hcmp : i.ult len with
  | false =>
    simp [assumeThen, hcmp] at hnotub
  | true =>
    simp [assumeThen, checkedLoad, uncheckedLoad, hcmp]

/-- Soundness of EVERY arm of `bce.rs::implies` (lines 133–158) over all 64-bit bitvectors! -/
theorem bce_implies_sound (known query : IntCond) (res : Bool) (a b : BitVec 64)
    (himp : condImplies known query = some res)
    (hknown : evalIntCond known a b = true) :
    evalIntCond query a b = res := by
  cases known <;> cases query <;>
    simp only [condImplies, invertCond, beq_iff_eq] at himp <;>
    try (cases himp) <;>
    simp only [evalIntCond, BitVec.ult, BitVec.ule, BitVec.slt, BitVec.sle,
      beq_iff_eq, beq_eq_false_iff_ne, bne_iff_ne, bne_eq_false_iff_eq,
      decide_eq_true_eq, decide_eq_false_iff_not] at hknown ⊢ <;>
    try (
      first
      | exact hknown
      | (subst hknown; omega)
      | (intro heq; subst heq; omega)
      | omega
    )

private theorem checkedSumLoop_eq_unchecked
    (mem : Mem) (base len : BitVec 64) :
    ∀ (k : Nat) (i acc : BitVec 64),
      i.toNat + k ≤ len.toNat →
      checkedSumLoop mem base len k i acc = uncheckedSumLoop mem base k i acc := by
  intro k
  induction k with
  | zero =>
    intro i acc _
    rfl
  | succ m ih =>
    intro i acc hbound
    have hlt_len : i.toNat < len.toNat := by omega
    have hult : i.ult len = true := by
      simp [BitVec.ult, hlt_len]
    have hlen_lt : len.toNat < 2 ^ 64 := len.isLt
    have hinc : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add]
      have h1 : (1#64).toNat = 1 := by decide
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    simp only [checkedSumLoop, checkedLoad, uncheckedSumLoop, hult, ↓reduceIte]
    exact ih (i + 1#64) (acc + mem (base + i)) (by omega)

/-- Loop-Versioning BCE Hoister Refinement (`bce_hoist.rs`):
    Replacing a bounds-checked counted loop `0..n` with
    `if n ≤ len then uncheckedSumLoop else checkedSumLoop`
    is observationally IDENTICAL for ALL `mem`, `base`, `len`, and `n`! -/
theorem loop_versioning_bce_hoist_refinement
    (mem : Mem) (base len : BitVec 64) (n : Nat) :
    versionedSumLoop mem base len n = checkedSumLoop mem base len n 0#64 0#64 := by
  unfold versionedSumLoop
  split
  · rename_i hle
    have h0 : (0#64).toNat + n ≤ len.toNat := by simpa using hle
    exact (checkedSumLoop_eq_unchecked mem base len n 0#64 0#64 h0).symm
  · rfl

/-! ### 2. Disjoint `Soa` Single-Slab Store-Load Non-Interference (`alias.rs`) -/

/-- `Soa` Disjoint Column Non-Interference (`alias.rs::provably_noalias_loop_accesses`):
    In a single-slab `Soa` layout where column `c` occupies `[base + c * cap, base + (c + 1) * cap)`
    and neither column offset wraps `2^64`, storing to column `c2` (`c1 ≠ c2`) at any in-bounds
    index `i2 < cap` leaves loading from column `c1` at any in-bounds index `i1 < cap`
    **bit-for-bit unchanged**! -/
theorem soa_disjoint_store_load_forwarding
    (mem : Mem) (base cap c1 c2 i1 i2 val : BitVec 64)
    (hdisj : c1 ≠ c2)
    (hi1 : i1.toNat < cap.toNat)
    (hi2 : i2.toNat < cap.toNat)
    (hnowrap1 : c1.toNat * cap.toNat + i1.toNat < 2 ^ 64)
    (hnowrap2 : c2.toNat * cap.toNat + i2.toNat < 2 ^ 64) :
    (storeWord mem (soaAddr base cap c2 i2) val) (soaAddr base cap c1 i1) =
    mem (soaAddr base cap c1 i1) := by
  have haddr_ne : soaAddr base cap c1 i1 ≠ soaAddr base cap c2 i2 := by
    intro heq
    unfold soaAddr at heq
    -- Cancel `base` on the left by adding `-base`
    have hneg : (-base) + base = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
      have hb := base.isLt
      omega
    have hoff_eq : c1 * cap + i1 = c2 * cap + i2 := by
      have h1 : base + (c1 * cap + i1) = base + (c2 * cap + i2) := by
        simpa [BitVec.add_assoc] using heq
      have h2 := congrArg (fun x => (-base) + x) h1
      simpa [← BitVec.add_assoc, hneg] using h2
    have hnat := congrArg BitVec.toNat hoff_eq
    have hmul1 : (c1 * cap).toNat = c1.toNat * cap.toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hmul2 : (c2 * cap).toNat = c2.toNat * cap.toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hsum1 : (c1 * cap + i1).toNat = c1.toNat * cap.toNat + i1.toNat := by
      rw [BitVec.toNat_add, hmul1, Nat.mod_eq_of_lt hnowrap1]
    have hsum2 : (c2 * cap + i2).toNat = c2.toNat * cap.toNat + i2.toNat := by
      rw [BitVec.toNat_add, hmul2, Nat.mod_eq_of_lt hnowrap2]
    rw [hsum1, hsum2] at hnat
    have hc_ne : c1.toNat ≠ c2.toNat := fun h => hdisj (BitVec.eq_of_toNat_eq h)
    -- Division uniqueness: `(c1 * cap + i1) / cap = c1` since `i1 < cap` and `0 < cap`.
    have hcap_pos : 0 < cap.toNat := by omega
    have hq1 : (c1.toNat * cap.toNat + i1.toNat) / cap.toNat = c1.toNat := by
      rw [Nat.mul_comm c1.toNat cap.toNat, Nat.mul_add_div hcap_pos, Nat.div_eq_of_lt hi1, Nat.add_zero]
    have hq2 : (c2.toNat * cap.toNat + i2.toNat) / cap.toNat = c2.toNat := by
      rw [Nat.mul_comm c2.toNat cap.toNat, Nat.mul_add_div hcap_pos, Nat.div_eq_of_lt hi2, Nat.add_zero]
    have hq_eq : c1.toNat = c2.toNat := by
      rw [← hq1, hnat, hq2]
    exact hc_ne hq_eq
  simp [storeWord, haddr_ne]

/-! ### 3. Guarded PIC Devirtualization (`devirt.rs`) -/

/-- Monomorphic PIC Devirtualization Soundness (`devirt.rs::speculative_devirt`):
    Replacing `callIndirect(vt, x)` with `if vt == expectedVt then directFn(x) else callIndirect(vt, x)`
    is observationally IDENTICAL for ALL `vt` and `x` whenever `resolve expectedVt = directFn`! -/
theorem pic_devirt_guard_refinement
    (resolve : VTableId → FnId)
    (evalFn : FnId → BitVec 64 → Outcome (BitVec 64))
    (expectedVt : VTableId) (directFn : FnId)
    (hres : resolve expectedVt = directFn)
    (vt : VTableId) (x : BitVec 64) :
    picDevirtMono resolve evalFn expectedVt directFn vt x =
    callIndirect resolve evalFn vt x := by
  unfold picDevirtMono callIndirect
  by_cases h : vt = expectedVt
  · subst h
    simp [hres]
  · have hbeq : (vt == expectedVt) = false := beq_false_of_ne h
    simp [hbeq]

/-- Bimorphic (2-target) PIC Devirtualization Soundness (`devirt.rs::IndirectTarget::bimorphic`):
    Exact observational equivalence for ALL `vt` and `x` whenever both guarded targets match
    `resolve`! -/
theorem pic_devirt_bimorphic_refinement
    (resolve : VTableId → FnId)
    (evalFn : FnId → BitVec 64 → Outcome (BitVec 64))
    (vt1 : VTableId) (fn1 : FnId) (vt2 : VTableId) (fn2 : FnId)
    (hres1 : resolve vt1 = fn1) (hres2 : resolve vt2 = fn2)
    (vt : VTableId) (x : BitVec 64) :
    picDevirtBi resolve evalFn vt1 fn1 vt2 fn2 vt x =
    callIndirect resolve evalFn vt x := by
  unfold picDevirtBi callIndirect
  by_cases h1 : vt = vt1
  · subst h1
    simp [hres1]
  · have hb1 : (vt == vt1) = false := beq_false_of_ne h1
    by_cases h2 : vt = vt2
    · subst h2
      simp [hb1, hres2]
    · have hb2 : (vt == vt2) = false := beq_false_of_ne h2
      simp [hb1, hb2]

/-! ### 4. Core `egraph.rs` Bitvector Algebraic Rewrites (BitVec 64) -/

/-- `x + 0 = x` (`egraph.rs` line 1442). -/
theorem egraph_add_zero (x : BitVec 64) : x + 0#64 = x := by
  simp

/-- `x ^ x = 0` (`egraph.rs` line 1562). -/
theorem egraph_xor_self (x : BitVec 64) : x ^^^ x = 0#64 := by
  simp

/-- `(x + c1) + c2 = x + (c1 + c2)` (`egraph.rs` line 4883). -/
theorem egraph_add_assoc_const (x c1 c2 : BitVec 64) :
    (x + c1) + c2 = x + (c1 + c2) := by
  rw [BitVec.add_assoc]

/-- `(x - c1) - c2 = x - (c1 + c2)` (`egraph.rs` line 5308). -/
theorem egraph_sub_const_reassoc (x c1 c2 : BitVec 64) :
    (x - c1) - c2 = x - (c1 + c2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  omega

/-- `x + (y - x) = y` (`egraph.rs` line 4898). -/
theorem egraph_add_sub_cancel (x y : BitVec 64) :
    x + (y - x) = y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

/-- `x + (-x) = 0` for ALL 64-bit bitvectors including `i64::MIN = 0x8000_0000_0000_0000`
    (`egraph.rs` line 1446). -/
theorem egraph_add_neg_self (x : BitVec 64) :
    x + (-x) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
  have hx := x.isLt
  omega

/-- Shift-add strength reduction for `x * 3`, `x * 5`, `x * 9` (`egraph.rs` lines 4773–4789):
    `x * 3 = x + (x <<< 1)`, `x * 5 = x + (x <<< 2)`, `x * 9 = x + (x <<< 3)`. -/
theorem egraph_mul_3_5_9_shift_add (x : BitVec 64) :
    x * 3#64 = x + (x <<< 1) ∧
    x * 5#64 = x + (x <<< 2) ∧
    x * 9#64 = x + (x <<< 3) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h3 : (3#64).toNat = 3 := by decide
    have h5 : (5#64).toNat = 5 := by decide
    have h9 : (9#64).toNat = 9 := by decide
    try rw [h3]
    try rw [h5]
    try rw [h9]
    omega

private theorem nat_add_eq_or_of_and_zero :
    ∀ a b : Nat, (a &&& b) = 0 → (a ||| b) = a + b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b hab
    cases a with
    | zero => simp
    | succ a' =>
      cases b with
      | zero => simp
      | succ b' =>
        have hdiv : ((a' + 1) / 2) &&& ((b' + 1) / 2) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro i
          have hi := congrArg (fun n => n.testBit (i + 1)) hab
          simp only [Nat.testBit_and, Nat.zero_testBit] at hi ⊢
          simpa [Nat.testBit_div_two] using hi
        have hlt : (a' + 1) / 2 < a' + 1 := Nat.div_lt_self (by omega) (by omega)
        have hih := ih ((a' + 1) / 2) hlt ((b' + 1) / 2) hdiv
        have hor_div : ((a' + 1) ||| (b' + 1)) / 2 = ((a' + 1) / 2) ||| ((b' + 1) / 2) := by
          apply Nat.eq_of_testBit_eq
          intro i
          simp [Nat.testBit_div_two, Nat.testBit_or]
        have h0_and : ((a' + 1).testBit 0 && (b' + 1).testBit 0) = false := by
          have h := congrArg (fun n => n.testBit 0) hab
          simpa [Nat.testBit_and, Nat.zero_testBit] using h
        have h0_or : ((a' + 1) ||| (b' + 1)).testBit 0 =
            ((a' + 1).testBit 0 || (b' + 1).testBit 0) := Nat.testBit_or (a' + 1) (b' + 1) 0
        simp only [Nat.testBit_zero] at h0_and h0_or
        have hmod : ((a' + 1) ||| (b' + 1)) % 2 = (a' + 1) % 2 + (b' + 1) % 2 := by
          have hx : (a' + 1) % 2 = 0 ∨ (a' + 1) % 2 = 1 := by omega
          have hy : (b' + 1) % 2 = 0 ∨ (b' + 1) % 2 = 1 := by omega
          have hz : ((a' + 1) ||| (b' + 1)) % 2 = 0 ∨ ((a' + 1) ||| (b' + 1)) % 2 = 1 := by omega
          rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> simp_all
        have hrecon : ((a' + 1) ||| (b' + 1)) =
            2 * (((a' + 1) ||| (b' + 1)) / 2) + ((a' + 1) ||| (b' + 1)) % 2 :=
          (Nat.div_add_mod _ 2).symm
        have hxrec : a' + 1 = 2 * ((a' + 1) / 2) + (a' + 1) % 2 := (Nat.div_add_mod _ 2).symm
        have hyrec : b' + 1 = 2 * ((b' + 1) / 2) + (b' + 1) % 2 := (Nat.div_add_mod _ 2).symm
        omega

/-- Bit-disjoint rotate recognition (`egraph.rs` line 4678 `try_rotate`):
    for `0 < k < 64`, `(x <<< k) ||| (x >>> (64 - k)) = (x <<< k) + (x >>> (64 - k))`
    because the shifted halves occupy disjoint bit positions! -/
theorem egraph_rotl_or_eq_add (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    (x <<< k) ||| (x >>> (64 - k)) = (x <<< k) + (x >>> (64 - k)) := by
  have hdisj : (x <<< k) &&& (x >>> (64 - k)) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_zero]
    by_cases hik : i < k
    · simp [hik]
    · have hge : 64 ≤ 64 - k + i := by omega
      have hnone : x.getLsbD (64 - k + i) = false := BitVec.getLsbD_of_ge x (64 - k + i) hge
      simp [hnone]
  apply BitVec.eq_of_toNat_eq
  have hnat_and : (x <<< k).toNat &&& (x >>> (64 - k)).toNat = 0 := by
    have h := congrArg BitVec.toNat hdisj
    simpa [BitVec.toNat_and] using h
  have hor := nat_add_eq_or_of_and_zero (x <<< k).toNat (x >>> (64 - k)).toNat hnat_and
  have hlt : ((x <<< k) ||| (x >>> (64 - k))).toNat < 2 ^ 64 := ((x <<< k) ||| (x >>> (64 - k))).isLt
  rw [BitVec.toNat_or] at hlt ⊢
  rw [BitVec.toNat_add, hor, Nat.mod_eq_of_lt (by omega)]

/-- `u4` bitmask idempotence: `mask4 (mask4 x) = mask4 x`. -/
theorem egraph_u4_mask_idempotent (x : BitVec 64) :
    mask4 (mask4 x) = mask4 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [mask4]

/-- `i4` sign-extension idempotence: `sext4 (sext4 x) = sext4 x`. -/
theorem egraph_i4_sext_idempotent (x : BitVec 64) :
    sext4 (sext4 x) = sext4 x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hnot64 : ¬ (64 ≤ i) := by omega
  simp only [sext4, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft,
    hnot64, decide_false, Bool.not_false, Bool.true_and]
  by_cases h : i < 4
  · have hlt : 60 + i < 64 := by omega
    have hnotlt : ¬ (60 + i < 60) := by omega
    have hsub : 60 + i - 60 = i := by omega
    simp [hlt, hnotlt, hsub, hi]
  · have hnotlt : ¬ (60 + i < 64) := by omega
    simp [hnotlt]

/-- `trunc(zext(x))` round-trip (`egraph.rs` line 1748):
    zero-extending an 8-bit scalar to 64 bits and truncating back to 8 bits recovers `x`. -/
theorem egraph_trunc_zext_roundtrip (x : BitVec 8) :
    (x.zeroExtend 64).truncate 8 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

/-! ### 5. Formal Audit Finding on `crates/blaze-lir/src/simplify/egraph.rs` -/

/-- **Audit Counterexample (`poison_gvn_counterexample`):**
    Constructive Alive2 refutation of GVN merging a flagless `add a, b` with a dominating
    `add nuw a, b` WITHOUT clearing `Flags::NUW` on the leader (spotted in
    `crates/blaze-lir/src/simplify/egraph.rs` lines 1366, 1723, 1907, 2183, where `ENodeKey`
    omits promise flags and `aegraph` never intersects/clears promise flags on the leader):
    on `a = u64::MAX`, `b = 1`, `evalAddPlain` returns `ok 0` while `evalAddNuw` returns `ub`,
    so `¬ Refines (evalAddPlain a b) (evalAddNuw a b)`! -/
theorem poison_gvn_counterexample :
    ∃ a b : BitVec 64, ¬ Refines (evalAddPlain a b) (evalAddNuw a b) := by
  refine ⟨~~~0#64, 1#64, ?_⟩
  intro href
  have hne : evalAddPlain (~~~0#64) 1#64 ≠ .ub := by decide
  have heq := href hne
  have hdiff : evalAddNuw (~~~0#64) 1#64 ≠ evalAddPlain (~~~0#64) 1#64 := by decide
  exact hdiff heq

end BlazeLir
