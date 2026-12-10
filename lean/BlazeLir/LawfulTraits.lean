/-!
# BlazeLir.LawfulTraits — Isolated Zero-TCB Lean 4 v4.35.0 Proof Leaf for Lawful Traits & PatternDomain

Zero external dependencies (core Lean 4 only, zero Mathlib, zero `sorry`/`admit`/`axiom`).
MIR proofs never import this leaf.

Formalizes and machine-checks:
1. `Ord` laws (`reflexive`, `antisymmetric`, `transitive`) for natural and reverse orders on `Int`
   and `Nat`, plus the generic reverse-of-any-lawful-order combinator.
2. `IntIntervalDomain` (`subset_sound`, `exhaustive_sound`, and `witness_sound`) over ALL `Int`.
3. `SemverDomain` (`subset_sound` and `exhaustive_sound`) over ALL `Nat × Nat × Nat` semantic
   versions, plus exact `^1.0.0` / `<1.0.0` / `>=2.0.0` witness proofs.
-/

set_option maxHeartbeats 200000

namespace BlazeLir.LawfulTraits

/-! ## 1. Lawful Total Orders (`Ord` Laws) -/

/-- Natural total order on `Int`. -/
def natOrdInt (a b : Int) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

/-- Reverse total order on `Int`. -/
def revOrdInt (a b : Int) : Ordering :=
  (natOrdInt a b).swap

/-- Natural total order on `Nat`. -/
def natOrdNat (a b : Nat) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

/-- Reverse total order on `Nat`. -/
def revOrdNat (a b : Nat) : Ordering :=
  (natOrdNat a b).swap

/-- Lawful total order specification (`reflexive`, `antisymmetric`, `transitive`). -/
structure LawfulOrd {α : Type} (cmp : α → α → Ordering) : Prop where
  reflexive : ∀ a, cmp a a = .eq
  antisymmetric : ∀ a b, cmp a b = (cmp b a).swap
  transitive_le : ∀ a b c, cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt
  transitive_lt : ∀ a b c, cmp a b = .lt → cmp b c ≠ .gt → cmp a c = .lt

private theorem swap_swap (o : Ordering) : o.swap.swap = o := by
  cases o <;> rfl

theorem nat_ord_refl (a : Int) : natOrdInt a a = .eq := by
  unfold natOrdInt
  have h1 : ¬ (a < a) := by omega
  simp [h1]

theorem nat_ord_antisymm (a b : Int) : natOrdInt a b = (natOrdInt b a).swap := by
  unfold natOrdInt
  by_cases hlt : a < b
  · have h1 : ¬ (b < a) := by omega
    have h2 : ¬ (b = a) := by omega
    simp [hlt, h1, h2, Ordering.swap]
  · by_cases heq : a = b
    · subst heq
      have h1 : ¬ (a < a) := by omega
      simp [h1, Ordering.swap]
    · have hgt : b < a := by omega
      simp [hlt, heq, hgt, Ordering.swap]

private theorem natOrdInt_ne_gt_iff (a b : Int) : natOrdInt a b ≠ .gt ↔ a ≤ b := by
  unfold natOrdInt
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]
    exact ⟨fun _ => by omega, fun _ => by decide⟩
  · by_cases heq : a = b
    · simp only [hlt, heq, ↓reduceIte]
      exact ⟨fun _ => by omega, fun _ => by decide⟩
    · simp only [hlt, heq, ↓reduceIte]
      exact ⟨fun h => absurd rfl h, fun hle => by omega⟩

private theorem natOrdInt_eq_lt_iff (a b : Int) : natOrdInt a b = .lt ↔ a < b := by
  unfold natOrdInt
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]
    exact ⟨fun _ => hlt, fun _ => rfl⟩
  · by_cases heq : a = b
    · simp only [hlt, heq, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h hlt⟩
    · simp only [hlt, heq, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h hlt⟩

theorem nat_ord_trans_le (a b c : Int)
    (hab : natOrdInt a b ≠ .gt) (hbc : natOrdInt b c ≠ .gt) : natOrdInt a c ≠ .gt := by
  rw [natOrdInt_ne_gt_iff] at hab hbc ⊢
  omega

theorem nat_ord_trans_lt (a b c : Int)
    (hab : natOrdInt a b = .lt) (hbc : natOrdInt b c ≠ .gt) : natOrdInt a c = .lt := by
  rw [natOrdInt_eq_lt_iff] at hab ⊢
  rw [natOrdInt_ne_gt_iff] at hbc
  omega

theorem nat_ord_lawful : LawfulOrd natOrdInt where
  reflexive := nat_ord_refl
  antisymmetric := nat_ord_antisymm
  transitive_le := nat_ord_trans_le
  transitive_lt := nat_ord_trans_lt

/-- Reversing ANY lawful total order preserves reflexivity, antisymmetry, and transitivity. -/
theorem rev_ord_lawful_generic {α : Type} {cmp : α → α → Ordering} (h : LawfulOrd cmp) :
    LawfulOrd (fun a b => (cmp a b).swap) where
  reflexive := by
    intro a
    simpa only [h.reflexive, Ordering.swap]
  antisymmetric := by
    intro a b
    rw [h.antisymmetric a b, swap_swap]
  transitive_le := by
    intro a b c hab hbc
    have hba : cmp b a ≠ .gt := by
      rw [h.antisymmetric a b] at hab
      rw [swap_swap] at hab
      cases hcmp : cmp b a with
      | lt => decide
      | eq => decide
      | gt => rw [hcmp] at hab; exact absurd rfl hab
    have hcb : cmp c b ≠ .gt := by
      rw [h.antisymmetric b c] at hbc
      rw [swap_swap] at hbc
      cases hcmp : cmp c b with
      | lt => decide
      | eq => decide
      | gt => rw [hcmp] at hbc; exact absurd rfl hbc
    have hca : cmp c a ≠ .gt := h.transitive_le c b a hcb hba
    rw [h.antisymmetric a c, swap_swap]
    exact hca
  transitive_lt := by
    intro a b c hab hbc
    have hba : cmp b a = .lt := by
      rw [h.antisymmetric a b, swap_swap] at hab
      exact hab
    have hcb : cmp c b ≠ .gt := by
      rw [h.antisymmetric b c, swap_swap] at hbc
      exact hbc
    have hca : cmp c a = .lt := by
      -- Either `cmp c b = .lt` (then `transitive_lt` directly) or `cmp c b = .eq`.
      cases hcb_val : cmp c b with
      | lt =>
        have hba_le : cmp b a ≠ .gt := by rw [hba]; decide
        exact h.transitive_lt c b a hcb_val hba_le
      | eq =>
        -- If `cmp c a` were `.gt`, then `cmp a c = .lt`, contradicting `cmp b a = .lt` & `cmp b c = .eq`.
        have hbc_eq : cmp b c = .eq := by
          simpa only [h.antisymmetric b c, hcb_val, Ordering.swap]
        have hca_le : cmp c a ≠ .gt := by
          have hba_le : cmp b a ≠ .gt := by rw [hba]; decide
          exact h.transitive_le c b a hcb hba_le
        cases hca_val : cmp c a with
        | lt => rfl
        | gt => exact absurd hca_val hca_le
        | eq =>
          have hac_eq : cmp a c = .eq := by
            simpa only [h.antisymmetric a c, hca_val, Ordering.swap]
          have hbc_le : cmp a c ≠ .gt := by rw [hac_eq]; decide
          have hbc_lt : cmp b c = .lt := h.transitive_lt b a c hba hbc_le
          rw [hbc_eq] at hbc_lt
          exact absurd hbc_lt (by decide)
      | gt => exact absurd hcb_val hcb
    rw [h.antisymmetric a c, swap_swap]
    exact hca

theorem rev_ord_refl (a : Int) : revOrdInt a a = .eq :=
  (rev_ord_lawful_generic nat_ord_lawful).reflexive a

theorem rev_ord_antisymm (a b : Int) : revOrdInt a b = (revOrdInt b a).swap :=
  (rev_ord_lawful_generic nat_ord_lawful).antisymmetric a b

theorem rev_ord_trans_le (a b c : Int)
    (hab : revOrdInt a b ≠ .gt) (hbc : revOrdInt b c ≠ .gt) : revOrdInt a c ≠ .gt :=
  (rev_ord_lawful_generic nat_ord_lawful).transitive_le a b c hab hbc

theorem nat_ord_nat_refl (a : Nat) : natOrdNat a a = .eq := by
  unfold natOrdNat
  have h1 : ¬ (a < a) := by omega
  simp [h1]

theorem nat_ord_nat_antisymm (a b : Nat) : natOrdNat a b = (natOrdNat b a).swap := by
  unfold natOrdNat
  by_cases hlt : a < b
  · have h1 : ¬ (b < a) := by omega
    have h2 : ¬ (b = a) := by omega
    simp [hlt, h1, h2, Ordering.swap]
  · by_cases heq : a = b
    · subst heq
      have h1 : ¬ (a < a) := by omega
      simp [h1, Ordering.swap]
    · have hgt : b < a := by omega
      simp [hlt, heq, hgt, Ordering.swap]

private theorem natOrdNat_ne_gt_iff (a b : Nat) : natOrdNat a b ≠ .gt ↔ a ≤ b := by
  unfold natOrdNat
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]
    exact ⟨fun _ => by omega, fun _ => by decide⟩
  · by_cases heq : a = b
    · simp only [hlt, heq, ↓reduceIte]
      exact ⟨fun _ => by omega, fun _ => by decide⟩
    · simp only [hlt, heq, ↓reduceIte]
      exact ⟨fun h => absurd rfl h, fun hle => by omega⟩

private theorem natOrdNat_eq_lt_iff (a b : Nat) : natOrdNat a b = .lt ↔ a < b := by
  unfold natOrdNat
  by_cases hlt : a < b
  · simp only [hlt, ↓reduceIte]
    exact ⟨fun _ => hlt, fun _ => rfl⟩
  · by_cases heq : a = b
    · simp only [hlt, heq, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h hlt⟩
    · simp only [hlt, heq, ↓reduceIte]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h hlt⟩

theorem nat_ord_nat_lawful : LawfulOrd natOrdNat where
  reflexive := nat_ord_nat_refl
  antisymmetric := nat_ord_nat_antisymm
  transitive_le := by
    intro a b c hab hbc
    rw [natOrdNat_ne_gt_iff] at hab hbc ⊢
    omega
  transitive_lt := by
    intro a b c hab hbc
    rw [natOrdNat_eq_lt_iff] at hab ⊢
    rw [natOrdNat_ne_gt_iff] at hbc
    omega

theorem rev_ord_nat_lawful : LawfulOrd revOrdNat :=
  rev_ord_lawful_generic nat_ord_nat_lawful

theorem rev_ord_nat_refl (a : Nat) : revOrdNat a a = .eq :=
  rev_ord_nat_lawful.reflexive a

/-! ## 2. `IntIntervalDomain` (`subset_sound` & `exhaustive_sound` over ALL `Int`) -/

/-- Closed inclusive integer interval `[lo..=hi]`. -/
structure IntInterval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Membership predicate `lo ≤ x ∧ x ≤ hi`. -/
def IntInterval.matches (iv : IntInterval) (x : Int) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

/-- Exact interval inclusion (empty intervals are subsets of everything). -/
def IntInterval.isSubset (a b : IntInterval) : Prop :=
  a.lo > a.hi ∨ (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)

/-- Law 1 (`subset_sound`) for `IntIntervalDomain` over all `Int`. -/
theorem int_interval_subset_sound (a b : IntInterval) (x : Int)
    (hsub : a.isSubset b) (hin : a.matches x) : b.matches x := by
  unfold IntInterval.isSubset at hsub
  unfold IntInterval.matches at hin ⊢
  rcases hsub with hempty | ⟨hlo, hhi⟩ <;> omega

/-- Exact interval difference `u \ c` as 0, 1, or 2 non-empty closed intervals. -/
def IntInterval.subInterval (u c : IntInterval) : List IntInterval :=
  if u.lo > u.hi then
    []
  else if c.lo > c.hi ∨ u.hi < c.lo ∨ c.hi < u.lo then
    [u]
  else
    let left := if u.lo < c.lo then [{ lo := u.lo, hi := c.lo - 1 }] else []
    let right := if c.hi < u.hi then [{ lo := c.hi + 1, hi := u.hi }] else []
    left ++ right

/-- Subtracts a single covered interval `c` from every remaining uncovered interval in `rem`. -/
def intSubAll : List IntInterval → IntInterval → List IntInterval
  | [], _ => []
  | u :: us, c => u.subInterval c ++ intSubAll us c

/-- Remaining uncovered sub-intervals of `u` after subtracting all intervals in `covered`. -/
def intUncoveredAfter (u : IntInterval) (covered : List IntInterval) : List IntInterval :=
  covered.foldl intSubAll (if u.lo ≤ u.hi then [u] else [])

/-- Exact missing-element witness over `Int`: `none` iff `covered` exhaustively covers `u`. -/
def intMissingWitness (u : IntInterval) (covered : List IntInterval) : Option Int :=
  match intUncoveredAfter u covered with
  | [] => none
  | r :: _ => some r.lo

private theorem mem_subInterval_of_not_covered (u c : IntInterval) (x : Int)
    (hu : u.matches x) (hc : ¬ c.matches x) :
    ∃ r ∈ u.subInterval c, r.matches x := by
  unfold IntInterval.matches at hu hc
  unfold IntInterval.subInterval
  have hvalid : ¬ (u.lo > u.hi) := by omega
  simp only [hvalid, ↓reduceIte]
  by_cases hdisj : c.lo > c.hi ∨ u.hi < c.lo ∨ c.hi < u.lo
  · simp only [hdisj, ↓reduceIte]
    exact ⟨u, by simp, hu⟩
  · simp only [hdisj, ↓reduceIte]
    by_cases hleft : x < c.lo
    · have hlt : u.lo < c.lo := by omega
      refine ⟨{ lo := u.lo, hi := c.lo - 1 }, ?_, ?_⟩
      · simp [hlt]
      · unfold IntInterval.matches; omega
    · have hright : c.hi < x := by omega
      have hgt : c.hi < u.hi := by omega
      refine ⟨{ lo := c.hi + 1, hi := u.hi }, ?_, ?_⟩
      · simp [hgt]
      · unfold IntInterval.matches; omega

private theorem mem_intSubAll_of_not_covered (rem : List IntInterval) (c : IntInterval) (x : Int)
    (hrem : ∃ u ∈ rem, u.matches x) (hc : ¬ c.matches x) :
    ∃ r ∈ intSubAll rem c, r.matches x := by
  induction rem with
  | nil =>
    rcases hrem with ⟨_, hmem, _⟩
    simp at hmem
  | cons u us ih =>
    rcases hrem with ⟨w, hmem, hw⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · rcases mem_subInterval_of_not_covered u c x hw hc with ⟨r, hr, hrx⟩
      exact ⟨r, by simp [intSubAll, hr], hrx⟩
    · rcases ih ⟨w, htail, hw⟩ with ⟨r, hr, hrx⟩
      exact ⟨r, by simp [intSubAll, hr], hrx⟩

private theorem mem_foldl_intSubAll_of_not_covered
    (covered : List IntInterval) (rem : List IntInterval) (x : Int)
    (hrem : ∃ u ∈ rem, u.matches x) (hcov : ∀ c ∈ covered, ¬ c.matches x) :
    ∃ r ∈ covered.foldl intSubAll rem, r.matches x := by
  induction covered generalizing rem with
  | nil =>
    simpa [List.foldl] using hrem
  | cons c cs ih =>
    simp only [List.foldl]
    have hc : ¬ c.matches x := hcov c (by simp)
    have hcs : ∀ c' ∈ cs, ¬ c'.matches x := fun c' hm => hcov c' (by simp [hm])
    exact ih (intSubAll rem c) (mem_intSubAll_of_not_covered rem c x hrem hc) hcs

/-- Law 2 (`exhaustive_sound`) for `IntIntervalDomain` over ALL `Int`:
    if `intMissingWitness u covered = none`, then EVERY `x : Int` in `u` matches some `c ∈ covered`. -/
theorem int_interval_exhaustive_sound (u : IntInterval) (covered : List IntInterval)
    (hexh : intMissingWitness u covered = none) (x : Int) (hx : u.matches x) :
    ∃ c ∈ covered, c.matches x := by
  by_cases hfound : ∃ c ∈ covered, c.matches x
  · exact hfound
  · exfalso
    have hnone : ∀ c ∈ covered, ¬ c.matches x := fun c hm hcx => hfound ⟨c, hm, hcx⟩
    have hule : u.lo ≤ u.hi := by
      unfold IntInterval.matches at hx
      omega
    have hinit : ∃ r ∈ (if u.lo ≤ u.hi then [u] else []), r.matches x := by
      simp [hule]
      exact hx
    rcases mem_foldl_intSubAll_of_not_covered covered _ x hinit hnone with ⟨r, hr, _⟩
    unfold intMissingWitness intUncoveredAfter at hexh
    cases hrem : covered.foldl intSubAll (if u.lo ≤ u.hi then [u] else []) with
    | nil =>
      rw [hrem] at hr
      simp at hr
    | cons _ _ =>
      rw [hrem] at hexh
      simp at hexh

private theorem subInterval_subset_and_disjoint (u c r : IntInterval)
    (hr : r ∈ u.subInterval c) :
    r.lo ≤ r.hi ∧ (∀ x, r.matches x → u.matches x ∧ ¬ c.matches x) := by
  unfold IntInterval.subInterval at hr
  by_cases hbad : u.lo > u.hi
  · simp [hbad] at hr
  · simp only [hbad, ↓reduceIte] at hr
    by_cases hdisj : c.lo > c.hi ∨ u.hi < c.lo ∨ c.hi < u.lo
    · simp only [hdisj, ↓reduceIte, List.mem_singleton] at hr
      subst hr
      refine ⟨by omega, fun x hx => ?_⟩
      unfold IntInterval.matches at hx ⊢
      refine ⟨hx, fun hcx => ?_⟩
      rcases hdisj with h1 | h2 | h3 <;> omega
    · simp only [hdisj, ↓reduceIte, List.mem_append] at hr
      rcases hr with hl | hrr
      · by_cases hlt : u.lo < c.lo
        · simp only [hlt, ↓reduceIte, List.mem_singleton] at hl
          subst hl
          refine ⟨by omega, fun x hx => ?_⟩
          unfold IntInterval.matches at hx ⊢
          omega
        · simp [hlt] at hl
      · by_cases hgt : c.hi < u.hi
        · simp only [hgt, ↓reduceIte, List.mem_singleton] at hrr
          subst hrr
          refine ⟨by omega, fun x hx => ?_⟩
          unfold IntInterval.matches at hx ⊢
          omega
        · simp [hgt] at hrr

private theorem intSubAll_preserves_valid (rem : List IntInterval) (c : IntInterval)
    (hvalid : ∀ u ∈ rem, u.lo ≤ u.hi) (r : IntInterval) (hr : r ∈ intSubAll rem c) :
    r.lo ≤ r.hi ∧ ∃ u ∈ rem, ∀ x, r.matches x → u.matches x ∧ ¬ c.matches x := by
  induction rem with
  | nil => simp [intSubAll] at hr
  | cons u us ih =>
    simp only [intSubAll, List.mem_append] at hr
    rcases hr with hl | htail
    · have ⟨hle, hsub⟩ := subInterval_subset_and_disjoint u c r hl
      exact ⟨hle, u, by simp, hsub⟩
    · have hus : ∀ w ∈ us, w.lo ≤ w.hi := fun w hm => hvalid w (by simp [hm])
      have ⟨hle, w, hwm, hsub⟩ := ih hus htail
      exact ⟨hle, w, by simp [hwm], hsub⟩

private theorem foldl_intSubAll_witness_valid
    (covered : List IntInterval) (rem : List IntInterval)
    (hvalid : ∀ u ∈ rem, u.lo ≤ u.hi)
    (r : IntInterval) (hr : r ∈ covered.foldl intSubAll rem) :
    r.lo ≤ r.hi ∧ (∃ u ∈ rem, ∀ x, r.matches x → u.matches x) ∧
      (∀ c ∈ covered, ∀ x, r.matches x → ¬ c.matches x) := by
  induction covered generalizing rem with
  | nil =>
    simp only [List.foldl] at hr
    exact ⟨hvalid r hr, ⟨r, hr, fun _ hx => hx⟩, fun _ hm => by simp at hm⟩
  | cons c cs ih =>
    simp only [List.foldl] at hr
    have hnext_valid : ∀ w ∈ intSubAll rem c, w.lo ≤ w.hi :=
      fun w hw => (intSubAll_preserves_valid rem c hvalid w hw).1
    have ⟨hr_le, ⟨w, hwm, hwx⟩, hcs⟩ := ih (intSubAll rem c) hnext_valid hr
    have ⟨_, u, hum, hw_sub⟩ := intSubAll_preserves_valid rem c hvalid w hwm
    refine ⟨hr_le, ⟨u, hum, fun x hx => (hw_sub x (hwx x hx)).1⟩, ?_⟩
    intro c' hc' x hx
    simp only [List.mem_cons] at hc'
    rcases hc' with rfl | htail
    · exact (hw_sub x (hwx x hx)).2
    · exact hcs c' htail x hx

/-- Witness soundness for `IntIntervalDomain`: any returned `some w` lies in `u` and matches NO `c ∈ covered`. -/
theorem int_interval_witness_sound (u : IntInterval) (covered : List IntInterval) (w : Int)
    (hw : intMissingWitness u covered = some w) :
    u.matches w ∧ ∀ c ∈ covered, ¬ c.matches w := by
  unfold intMissingWitness intUncoveredAfter at hw
  cases hrem : covered.foldl intSubAll (if u.lo ≤ u.hi then [u] else []) with
  | nil =>
    rw [hrem] at hw
    simp at hw
  | cons r rs =>
    rw [hrem] at hw
    simp only [Option.some.injEq] at hw
    subst hw
    have hinit_valid : ∀ v ∈ (if u.lo ≤ u.hi then [u] else []), v.lo ≤ v.hi := by
      intro v hv
      by_cases hle : u.lo ≤ u.hi
      · simp only [hle, ↓reduceIte, List.mem_singleton] at hv
        subst hv
        exact hle
      · simp [hle] at hv
    have hr_mem : r ∈ covered.foldl intSubAll (if u.lo ≤ u.hi then [u] else []) := by
      rw [hrem]; simp
    have ⟨hr_le, ⟨v, hvm, hvx⟩, hcov⟩ :=
      foldl_intSubAll_witness_valid covered _ hinit_valid r hr_mem
    have hrl : r.matches r.lo := ⟨by omega, hr_le⟩
    have hv_eq : v = u := by
      by_cases hle : u.lo ≤ u.hi
      · simp only [hle, ↓reduceIte, List.mem_singleton] at hvm
        exact hvm
      · simp [hle] at hvm
    subst hv_eq
    exact ⟨hvx r.lo hrl, fun c hc => hcov c hc r.lo hrl⟩

/-! ## 3. `SemverDomain` (`subset_sound` & `exhaustive_sound` over ALL `Nat × Nat × Nat`) -/

/-- Unbounded `(Nat × Nat × Nat)` semantic version. -/
structure Semver where
  major : Nat
  minor : Nat
  patch : Nat
  deriving DecidableEq, Repr

/-- Computable total lexicographic `≤` on `Semver`. -/
def Semver.ble (a b : Semver) : Bool :=
  decide (a.major < b.major) ||
    (decide (a.major = b.major) &&
      (decide (a.minor < b.minor) ||
        (decide (a.minor = b.minor) && decide (a.patch ≤ b.patch))))

/-- Computable strict lexicographic `<` on `Semver`. -/
def Semver.blt (a b : Semver) : Bool :=
  decide (a.major < b.major) ||
    (decide (a.major = b.major) &&
      (decide (a.minor < b.minor) ||
        (decide (a.minor = b.minor) && decide (a.patch < b.patch))))

/-- Propositional lexicographic `≤` on `Semver`. -/
def Semver.le (a b : Semver) : Prop :=
  a.major < b.major ∨ (a.major = b.major ∧ (a.minor < b.minor ∨ (a.minor = b.minor ∧ a.patch ≤ b.patch)))

/-- Propositional strict lexicographic `<` on `Semver`. -/
def Semver.lt (a b : Semver) : Prop :=
  a.major < b.major ∨ (a.major = b.major ∧ (a.minor < b.minor ∨ (a.minor = b.minor ∧ a.patch < b.patch)))

private theorem Semver.ble_iff (a b : Semver) : a.ble b = true ↔ a.le b := by
  simp [Semver.ble, Semver.le]

private theorem Semver.blt_iff (a b : Semver) : a.blt b = true ↔ a.lt b := by
  simp [Semver.blt, Semver.lt]

theorem Semver.le_refl (a : Semver) : a.le a := by
  unfold Semver.le; omega

theorem Semver.le_trans {a b c : Semver} (hab : a.le b) (hbc : b.le c) : a.le c := by
  unfold Semver.le at hab hbc ⊢
  rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;>
    rcases hbc with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩ <;> omega

theorem Semver.lt_of_le_of_lt {a b c : Semver} (hab : a.le b) (hbc : b.lt c) : a.lt c := by
  unfold Semver.le Semver.lt at hab hbc ⊢
  rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;>
    rcases hbc with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩ <;> omega

theorem Semver.lt_of_lt_of_le {a b c : Semver} (hab : a.lt b) (hbc : b.le c) : a.lt c := by
  unfold Semver.le Semver.lt at hab hbc ⊢
  rcases hab with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;>
    rcases hbc with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩ <;> omega

theorem Semver.le_of_lt {a b : Semver} (h : a.lt b) : a.le b := by
  unfold Semver.lt Semver.le at h ⊢
  rcases h with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;> omega

theorem Semver.not_lt_of_le {a b : Semver} (h : a.le b) : ¬ b.lt a := by
  unfold Semver.le Semver.lt at h ⊢
  intro hlt
  rcases h with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩ <;>
    rcases hlt with g1 | ⟨g1, g2 | ⟨g2, g3⟩⟩ <;> omega

theorem Semver.lt_or_ge (a b : Semver) : a.lt b ∨ b.le a := by
  unfold Semver.lt Semver.le
  by_cases hm : a.major < b.major
  · exact Or.inl (Or.inl hm)
  · by_cases hmeq : a.major = b.major
    · by_cases hn : a.minor < b.minor
      · exact Or.inl (Or.inr ⟨hmeq, Or.inl hn⟩)
      · by_cases hneq : a.minor = b.minor
        · by_cases hp : a.patch < b.patch
          · exact Or.inl (Or.inr ⟨hmeq, Or.inr ⟨hneq, hp⟩⟩)
          · exact Or.inr (Or.inr ⟨hmeq.symm, Or.inr ⟨hneq.symm, by omega⟩⟩)
        · exact Or.inr (Or.inr ⟨hmeq.symm, Or.inl (by omega)⟩)
    · exact Or.inr (Or.inl (by omega))

/-- Half-open SemVer range `[lo, hi)` (`hi = none` means unbounded `≥ lo`). -/
structure SemverRange where
  lo : Semver
  hi : Option Semver
  deriving DecidableEq, Repr

/-- Universe `*` = `[0.0.0, ∞)`. -/
def SemverRange.univ : SemverRange := { lo := ⟨0, 0, 0⟩, hi := none }

/-- Caret `^1.0.0` = `[1.0.0, 2.0.0)`. -/
def SemverRange.caret1 : SemverRange := { lo := ⟨1, 0, 0⟩, hi := some ⟨2, 0, 0⟩ }

/-- `<1.0.0` = `[0.0.0, 1.0.0)`. -/
def SemverRange.lt1 : SemverRange := { lo := ⟨0, 0, 0⟩, hi := some ⟨1, 0, 0⟩ }

/-- `>=2.0.0` = `[2.0.0, ∞)`. -/
def SemverRange.ge2 : SemverRange := { lo := ⟨2, 0, 0⟩, hi := none }

/-- Whether a half-open range `[lo, hi)` is inhabited. -/
def SemverRange.nonEmpty (r : SemverRange) : Bool :=
  match r.hi with
  | none => true
  | some h => r.lo.blt h

/-- Membership predicate `lo ≤ v ∧ (hi = some h → v < h)`. -/
def SemverRange.matches (r : SemverRange) (v : Semver) : Prop :=
  r.lo.le v ∧ match r.hi with
    | none => True
    | some h => v.lt h

/-- Upper-bound ordering `a ≤ b` in `Semver ∪ {+∞}`. -/
def hiLe (a b : Option Semver) : Bool :=
  match a, b with
  | _, none => true
  | none, some _ => false
  | some x, some y => x.ble y

/-- Exact half-open SemVer range inclusion. -/
def SemverRange.isSubset (a b : SemverRange) : Bool :=
  !a.nonEmpty || (b.lo.ble a.lo && hiLe a.hi b.hi)

/-- Law 1 (`subset_sound`) for `SemverDomain` over ALL `(Nat × Nat × Nat)` versions. -/
theorem semver_subset_sound (a b : SemverRange) (v : Semver)
    (hsub : a.isSubset b = true) (hin : a.matches v) : b.matches v := by
  unfold SemverRange.matches at hin ⊢
  rcases hin with ⟨hlo_v, hv_hi⟩
  have ha_ne : a.nonEmpty = true := by
    unfold SemverRange.nonEmpty
    cases ha : a.hi with
    | none => rfl
    | some ah =>
      rw [ha] at hv_hi
      rw [Semver.blt_iff]
      exact Semver.lt_of_le_of_lt hlo_v hv_hi
  unfold SemverRange.isSubset at hsub
  rw [ha_ne] at hsub
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hsub
  rcases hsub with ⟨hblo, hhi⟩
  rw [Semver.ble_iff] at hblo
  refine ⟨Semver.le_trans hblo hlo_v, ?_⟩
  cases hb : b.hi with
  | none => trivial
  | some bh =>
    rw [hb] at hhi
    cases ha : a.hi with
    | none =>
      rw [ha] at hhi
      simp [hiLe] at hhi
    | some ah =>
      rw [ha] at hhi hv_hi
      simp only [hiLe, Semver.ble_iff] at hhi
      exact Semver.lt_of_lt_of_le hv_hi hhi

/-- Exact half-open SemVer range difference `u \ c` as 0, 1, or 2 disjoint non-empty ranges. -/
def SemverRange.subRange (u c : SemverRange) : List SemverRange :=
  if !u.nonEmpty then
    []
  else if !c.nonEmpty then
    [u]
  else
    let cLeftOfU := match c.hi with
      | some ch => ch.ble u.lo
      | none => false
    let cRightOfU := match u.hi with
      | some uh => uh.ble c.lo
      | none => false
    if cLeftOfU || cRightOfU then
      [u]
    else
      let left := if u.lo.blt c.lo then [{ lo := u.lo, hi := some c.lo }] else []
      let right := match c.hi with
        | none => []
        | some ch => match u.hi with
          | none => [{ lo := ch, hi := none }]
          | some uh => if ch.blt uh then [{ lo := ch, hi := some uh }] else []
      left ++ right

def semverSubAll : List SemverRange → SemverRange → List SemverRange
  | [], _ => []
  | u :: us, c => u.subRange c ++ semverSubAll us c

def semverUncoveredAfter (u : SemverRange) (covered : List SemverRange) : List SemverRange :=
  covered.foldl semverSubAll (if u.nonEmpty then [u] else [])

def semverMissingWitness (u : SemverRange) (covered : List SemverRange) : Option Semver :=
  match semverUncoveredAfter u covered with
  | [] => none
  | r :: _ => some r.lo

private theorem mem_subRange_of_not_covered (u c : SemverRange) (v : Semver)
    (hu : u.matches v) (hc : ¬ c.matches v) :
    ∃ r ∈ u.subRange c, r.matches v := by
  have hu_ne : u.nonEmpty = true := by
    unfold SemverRange.nonEmpty
    cases huh : u.hi with
    | none => rfl
    | some uh =>
      rcases hu with ⟨hulo, hvuh⟩
      rw [huh] at hvuh
      rw [Semver.blt_iff]
      exact Semver.lt_of_le_of_lt hulo hvuh
  unfold SemverRange.subRange
  dsimp only
  rw [hu_ne]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hc_ne : c.nonEmpty = false
  · simp [hc_ne]
    exact hu
  · have hc_true : c.nonEmpty = true := by cases h : c.nonEmpty <;> simp_all
    simp only [hc_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hdisj :
        ((match c.hi with | some ch => ch.ble u.lo | none => false) ||
         (match u.hi with | some uh => uh.ble c.lo | none => false)) = true
    · simp only [hdisj, ↓reduceIte]
      exact ⟨u, by simp, hu⟩
    · simp only [hdisj, ↓reduceIte]
      rcases Semver.lt_or_ge v c.lo with hv_lt_clo | hclo_le_v
      · have hulo_lt_clo : u.lo.blt c.lo = true := by
          rw [Semver.blt_iff]
          exact Semver.lt_of_le_of_lt hu.1 hv_lt_clo
        refine ⟨{ lo := u.lo, hi := some c.lo }, ?_, ⟨hu.1, hv_lt_clo⟩⟩
        simp [hulo_lt_clo]
      · cases hch : c.hi with
        | none =>
          exfalso
          apply hc
          exact ⟨hclo_le_v, by rw [hch]; trivial⟩
        | some ch =>
          have hch_le_v : ch.le v := by
            rcases Semver.lt_or_ge v ch with hv_lt_ch | hch_le
            · exfalso
              apply hc
              exact ⟨hclo_le_v, by rw [hch]; exact hv_lt_ch⟩
            · exact hch_le
          cases huh : u.hi with
          | none =>
            refine ⟨{ lo := ch, hi := none }, ?_, ⟨hch_le_v, trivial⟩⟩
            simp [hch, huh]
          | some uh =>
            have hv_lt_uh : v.lt uh := by
              have := hu.2
              rw [huh] at this
              exact this
            have hch_lt_uh : ch.blt uh = true := by
              rw [Semver.blt_iff]
              exact Semver.lt_of_le_of_lt hch_le_v hv_lt_uh
            refine ⟨{ lo := ch, hi := some uh }, ?_, ⟨hch_le_v, hv_lt_uh⟩⟩
            simp [hch, huh, hch_lt_uh]

private theorem mem_semverSubAll_of_not_covered (rem : List SemverRange) (c : SemverRange) (v : Semver)
    (hrem : ∃ u ∈ rem, u.matches v) (hc : ¬ c.matches v) :
    ∃ r ∈ semverSubAll rem c, r.matches v := by
  induction rem with
  | nil =>
    rcases hrem with ⟨_, hmem, _⟩
    simp at hmem
  | cons u us ih =>
    rcases hrem with ⟨w, hmem, hw⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · rcases mem_subRange_of_not_covered u c v hw hc with ⟨r, hr, hrv⟩
      exact ⟨r, by simp [semverSubAll, hr], hrv⟩
    · rcases ih ⟨w, htail, hw⟩ with ⟨r, hr, hrv⟩
      exact ⟨r, by simp [semverSubAll, hr], hrv⟩

private theorem mem_foldl_semverSubAll_of_not_covered
    (covered : List SemverRange) (rem : List SemverRange) (v : Semver)
    (hrem : ∃ u ∈ rem, u.matches v) (hcov : ∀ c ∈ covered, ¬ c.matches v) :
    ∃ r ∈ covered.foldl semverSubAll rem, r.matches v := by
  induction covered generalizing rem with
  | nil => simpa [List.foldl] using hrem
  | cons c cs ih =>
    simp only [List.foldl]
    have hc : ¬ c.matches v := hcov c (by simp)
    have hcs : ∀ c' ∈ cs, ¬ c'.matches v := fun c' hm => hcov c' (by simp [hm])
    exact ih (semverSubAll rem c) (mem_semverSubAll_of_not_covered rem c v hrem hc) hcs

/-- Law 2 (`exhaustive_sound`) for `SemverDomain` over ALL `(Nat × Nat × Nat)` versions:
    if `semverMissingWitness u covered = none`, then EVERY `v : Semver` in `u` matches some `c ∈ covered`. -/
theorem semver_exhaustive_sound (u : SemverRange) (covered : List SemverRange)
    (hexh : semverMissingWitness u covered = none) (v : Semver) (hv : u.matches v) :
    ∃ c ∈ covered, c.matches v := by
  by_cases hfound : ∃ c ∈ covered, c.matches v
  · exact hfound
  · exfalso
    have hnone : ∀ c ∈ covered, ¬ c.matches v := fun c hm hcv => hfound ⟨c, hm, hcv⟩
    have hu_ne : u.nonEmpty = true := by
      unfold SemverRange.nonEmpty
      cases huh : u.hi with
      | none => rfl
      | some uh =>
        rcases hv with ⟨hulo, hvuh⟩
        rw [huh] at hvuh
        rw [Semver.blt_iff]
        exact Semver.lt_of_le_of_lt hulo hvuh
    have hinit : ∃ r ∈ (if u.nonEmpty then [u] else []), r.matches v := by
      simp [hu_ne]
      exact hv
    rcases mem_foldl_semverSubAll_of_not_covered covered _ v hinit hnone with ⟨r, hr, _⟩
    unfold semverMissingWitness semverUncoveredAfter at hexh
    cases hrem : covered.foldl semverSubAll (if u.nonEmpty then [u] else []) with
    | nil =>
      rw [hrem] at hr
      simp at hr
    | cons _ _ =>
      rw [hrem] at hexh
      simp at hexh

/-- Exact witness check: `^1.0.0` + `<1.0.0` without `>=2.0.0` returns `some Semver(2, 0, 0)`. -/
theorem semver_caret_missing_2_0_0 :
    semverMissingWitness SemverRange.univ [SemverRange.caret1, SemverRange.lt1] =
      some ⟨2, 0, 0⟩ := rfl

/-- Exact exhaustiveness check: `^1.0.0` + `<1.0.0` + `>=2.0.0` covers ALL `(Nat × Nat × Nat)`! -/
theorem semver_caret_exhaustive_with_ge2 :
    semverMissingWitness SemverRange.univ
      [SemverRange.caret1, SemverRange.lt1, SemverRange.ge2] = none := rfl

end BlazeLir.LawfulTraits
