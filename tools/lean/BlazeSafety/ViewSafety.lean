/-!
# ViewSafety — Machine-Checked Soundness of Blaze Partial-Borrow Views

Formalizes Blaze's zero-allocation 256-bit partial-borrow view algebra and proves
conflict symmetry, subview narrowing soundness/transitivity, and disjoint-view
non-interference (exact aliasing / data-race freedom for `&self.{a, mut b}`).

## Rust Source Correspondence
- `crates/blaze-ty/src/view_ty.rs`:
  - `FieldSet` (`[u64; 4]`, 256-bit bitmask): lines 696–847 (`EMPTY`, `ALL`, `singleton`,
    `union`, `intersect`, `difference`, `is_empty`, `is_subset_of`, `is_disjoint`, `contains`)
  - `FieldView { readable, writable }` (invariant `writable ⊆ readable`): lines 858–981
    (`new`, `can_narrow_to`, `conflict_fields`, `conflicts_with`, `union`)
- `crates/blaze-flow/src/loans.rs`:
  - `overlap` (`Proj::Fields` disjointness): lines 123–159
  - `conflicts` (XOR mutability on overlapping field masks): lines 164–217

Core Lean 4 only (no Mathlib, zero `sorry`, zero custom axioms).
-/

namespace BlazeSafety

/-- 256-bit field bitset matching `blaze_ty::view_ty::FieldSet([u64; 4])`. -/
abbrev FieldSet := BitVec 256

/-- A struct field index in `0..256`. -/
abbrev FieldIdx := Fin 256

namespace FieldSet

/-- Empty field set (`FieldSet::EMPTY`, `&self.{}`). -/
def empty : FieldSet := 0#256

/-- Full field set (`FieldSet::ALL`, `&Self` / `&mut Self`). -/
def all : FieldSet := ~~~(0#256)

/-- Singleton mask for `f : FieldIdx` (`FieldSet::singleton`). -/
def singleton (f : FieldIdx) : FieldSet := (1#256) <<< f.val

/-- Set union `a ∪ b` (`FieldSet::union`). -/
def union (a b : FieldSet) : FieldSet := a ||| b

/-- Set intersection `a ∩ b` (`FieldSet::intersect`). -/
def intersect (a b : FieldSet) : FieldSet := a &&& b

/-- Set difference `a \ b` (`FieldSet::difference`). -/
def diff (a b : FieldSet) : FieldSet := a &&& (~~~b)

/-- Membership predicate `f ∈ s` (`FieldSet::contains`). -/
def contains (s : FieldSet) (f : FieldIdx) : Bool := s.getLsbD f.val

/-- Empty test (`FieldSet::is_empty`). -/
def isEmpty (s : FieldSet) : Bool := s == 0#256

/-- Subset test `a ⊆ b` (`FieldSet::is_subset_of`: `(a & !b) == 0`). -/
def isSubsetOf (a b : FieldSet) : Bool := (a &&& (~~~b)) == 0#256

/-- Disjointness test `a ∩ b = ∅` (`FieldSet::is_disjoint`: `(a & b) == 0`). -/
def isDisjoint (a b : FieldSet) : Bool := (a &&& b) == 0#256

theorem contains_empty (f : FieldIdx) : empty.contains f = false := by
  simp [empty, contains]

theorem contains_union (a b : FieldSet) (f : FieldIdx) :
    (a.union b).contains f = (a.contains f || b.contains f) := by
  simp [union, contains]

theorem contains_intersect (a b : FieldSet) (f : FieldIdx) :
    (a.intersect b).contains f = (a.contains f && b.contains f) := by
  simp [intersect, contains]

theorem contains_diff (a b : FieldSet) (f : FieldIdx) :
    (a.diff b).contains f = (a.contains f && !b.contains f) := by
  simp [diff, contains]

theorem isEmpty_iff_forall_false (s : FieldSet) :
    s.isEmpty = true ↔ ∀ f : FieldIdx, s.contains f = false := by
  constructor
  · intro h f
    have hs : s = 0#256 := eq_of_beq h
    subst hs
    simp [contains]
  · intro h
    have hs : s = 0#256 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simpa [contains] using h ⟨i, hi⟩
    subst hs
    rfl

theorem isSubsetOf_iff (a b : FieldSet) :
    a.isSubsetOf b = true ↔ ∀ f : FieldIdx, a.contains f = true → b.contains f = true := by
  constructor
  · intro h f ha
    have hab : a &&& ~~~b = 0#256 := eq_of_beq h
    have hbit := congrArg (fun x => x.getLsbD f.val) hab
    simp only [contains] at ha ⊢
    simp [ha, f.isLt] at hbit
    exact hbit
  · intro h
    have hab : a &&& ~~~b = 0#256 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
        decide_true, Bool.true_and]
      cases ha : a.getLsbD i
      · simp
      · have hb := h ⟨i, hi⟩ (by simpa [contains] using ha)
        simp only [contains] at hb
        simp [hb]
    exact beq_iff_eq.mpr hab

theorem isSubsetOf_refl (a : FieldSet) : a.isSubsetOf a = true := by
  rw [isSubsetOf_iff]
  intro _ h
  exact h

theorem isSubsetOf_trans {a b c : FieldSet}
    (hab : a.isSubsetOf b = true) (hbc : b.isSubsetOf c = true) :
    a.isSubsetOf c = true := by
  rw [isSubsetOf_iff] at hab hbc ⊢
  intro f ha
  exact hbc f (hab f ha)

theorem union_comm (a b : FieldSet) : a.union b = b.union a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [union, Bool.or_comm]

theorem intersect_comm (a b : FieldSet) : a.intersect b = b.intersect a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [intersect, Bool.and_comm]

theorem isDisjoint_iff (a b : FieldSet) :
    a.isDisjoint b = true ↔ ∀ f : FieldIdx, !(a.contains f && b.contains f) = true := by
  constructor
  · intro h f
    have hab : a &&& b = 0#256 := eq_of_beq h
    have hbit := congrArg (fun x => x.getLsbD f.val) hab
    simp [contains] at hbit ⊢
    cases ha : a.getLsbD f.val <;> cases hb : b.getLsbD f.val <;> simp_all
  · intro h
    have hab : a &&& b = 0#256 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hf := h ⟨i, hi⟩
      simp [contains] at hf ⊢
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
    exact beq_iff_eq.mpr hab

end FieldSet

/-- Mixed-permission field view matching `blaze_ty::view_ty::FieldView` (lines 858–863).
    Invariant `wf`: every writable field is also readable (`writable ⊆ readable`). -/
structure FieldView where
  readable : FieldSet
  writable : FieldSet
  wf : writable.isSubsetOf readable = true
  deriving DecidableEq

namespace FieldView

/-- Empty view `&self.{}` (`FieldView::EMPTY`). -/
def empty : FieldView :=
  { readable := FieldSet.empty, writable := FieldSet.empty, wf := FieldSet.isSubsetOf_refl _ }

/-- Whole-struct shared view `&S` (`FieldView::WHOLE_SHARED`). -/
def wholeShared : FieldView :=
  { readable := FieldSet.all, writable := FieldSet.empty
    wf := by
      rw [FieldSet.isSubsetOf_iff]
      intro f h
      simp [FieldSet.contains_empty] at h }

/-- Whole-struct mutable view `&mut S` (`FieldView::WHOLE_MUT`). -/
def wholeMut : FieldView :=
  { readable := FieldSet.all, writable := FieldSet.all, wf := FieldSet.isSubsetOf_refl _ }

/-- Canonical constructor enforcing `writable ⊆ readable` (`FieldView::new`, line 877). -/
def mkCanon (r w : FieldSet) : FieldView :=
  { readable := r.union w
    writable := w
    wf := by
      rw [FieldSet.isSubsetOf_iff]
      intro f hw
      rw [FieldSet.contains_union, hw, Bool.or_true] }

/-- Shared-only view `&S.{fields}` (`FieldView::shared`, line 883). -/
def shared (fs : FieldSet) : FieldView :=
  { readable := fs, writable := FieldSet.empty
    wf := by
      rw [FieldSet.isSubsetOf_iff]
      intro f h
      simp [FieldSet.contains_empty] at h }

/-- Unique-only view `&mut S.{fields}` (`FieldView::unique`, line 889). -/
def unique (fs : FieldSet) : FieldView :=
  { readable := fs, writable := fs, wf := FieldSet.isSubsetOf_refl _ }

/-- Subview narrowing check (`FieldView::can_narrow_to`, line 940):
    `self` (available view) can soundly narrow to `want` (required view). -/
def canNarrowTo (v want : FieldView) : Bool :=
  want.readable.isSubsetOf v.readable && want.writable.isSubsetOf v.writable

/-- Exact conflicting field bitmask under XOR mutability (`FieldView::conflict_fields`, line 947):
    `(v1.writable ∩ v2.readable) ∪ (v2.writable ∩ v1.readable)`. -/
def conflictFields (v1 v2 : FieldView) : FieldSet :=
  (v1.writable.intersect v2.readable).union (v2.writable.intersect v1.readable)

/-- Conflict predicate (`FieldView::conflicts_with`, line 953). -/
def conflictsWith (v1 v2 : FieldView) : Bool :=
  !(v1.conflictFields v2).isEmpty

/-- Least upper bound of two views (`FieldView::union`, line 959). -/
def union (v1 v2 : FieldView) : FieldView :=
  { readable := v1.readable.union v2.readable
    writable := v1.writable.union v2.writable
    wf := by
      rw [FieldSet.isSubsetOf_iff]
      intro f hw
      rw [FieldSet.contains_union] at hw ⊢
      have h1 := (FieldSet.isSubsetOf_iff _ _).mp v1.wf f
      have h2 := (FieldSet.isSubsetOf_iff _ _).mp v2.wf f
      cases hw1 : v1.writable.contains f <;> cases hw2 : v2.writable.contains f <;> simp_all }

theorem conflictFields_symm (v1 v2 : FieldView) :
    v1.conflictFields v2 = v2.conflictFields v1 := by
  unfold conflictFields
  exact FieldSet.union_comm _ _

/-- Conflict relation on partial-borrow views is symmetric. -/
theorem conflictsWith_symm (v1 v2 : FieldView) :
    v1.conflictsWith v2 = v2.conflictsWith v1 := by
  simp [conflictsWith, conflictFields_symm]

/-- Empty view conflicts with no view. -/
theorem empty_no_conflict (v : FieldView) :
    FieldView.empty.conflictsWith v = false := by
  have h : FieldView.empty.conflictFields v = 0#256 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [conflictFields, empty, FieldSet.empty, FieldSet.union, FieldSet.intersect]
  simp [conflictsWith, FieldSet.isEmpty, h]

/-- Two shared-only views never conflict, even when they read overlapping fields. -/
theorem shared_views_never_conflict (fs1 fs2 : FieldSet) :
    (FieldView.shared fs1).conflictsWith (FieldView.shared fs2) = false := by
  have h : (FieldView.shared fs1).conflictFields (FieldView.shared fs2) = 0#256 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [conflictFields, shared, FieldSet.empty, FieldSet.union, FieldSet.intersect]
  simp [conflictsWith, FieldSet.isEmpty, h]

/-- Subview narrowing is reflexive. -/
theorem canNarrowTo_refl (v : FieldView) : v.canNarrowTo v = true := by
  simp [canNarrowTo, FieldSet.isSubsetOf_refl]

/-- Subview narrowing is transitive (`v1 ⊇ v2 ⊇ v3 → v1 ⊇ v3`). -/
theorem canNarrowTo_trans {v1 v2 v3 : FieldView}
    (h12 : v1.canNarrowTo v2 = true) (h23 : v2.canNarrowTo v3 = true) :
    v1.canNarrowTo v3 = true := by
  simp only [canNarrowTo, Bool.and_eq_true] at h12 h23 ⊢
  exact ⟨FieldSet.isSubsetOf_trans h23.1 h12.1, FieldSet.isSubsetOf_trans h23.2 h12.2⟩

/-- Narrowing soundness: narrowing `v1` to `v2` never grants any new read or write permission. -/
theorem canNarrowTo_sound {v1 v2 : FieldView} (h : v1.canNarrowTo v2 = true) :
    (∀ f : FieldIdx, v2.readable.contains f = true → v1.readable.contains f = true) ∧
    (∀ f : FieldIdx, v2.writable.contains f = true → v1.writable.contains f = true) := by
  simp only [canNarrowTo, Bool.and_eq_true] at h
  exact ⟨(FieldSet.isSubsetOf_iff _ _).mp h.1, (FieldSet.isSubsetOf_iff _ _).mp h.2⟩

/-- Non-conflict characterizes exact bitwise separation between each view's writes and the
    other view's reads. -/
theorem not_conflictsWith_iff (v1 v2 : FieldView) :
    v1.conflictsWith v2 = false ↔
      ∀ f : FieldIdx,
        (v1.writable.contains f = true → v2.readable.contains f = false) ∧
        (v2.writable.contains f = true → v1.readable.contains f = false) := by
  unfold conflictsWith
  rw [Bool.not_eq_false', FieldSet.isEmpty_iff_forall_false]
  constructor
  · intro h f
    have hf := h f
    simp only [conflictFields, FieldSet.contains_union, FieldSet.contains_intersect,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hf
    constructor
    · intro hw1
      cases hr2 : v2.readable.contains f
      · rfl
      · simp [hw1, hr2] at hf
    · intro hw2
      cases hr1 : v1.readable.contains f
      · rfl
      · simp [hw2, hr1] at hf
  · intro h f
    have ⟨h1, h2⟩ := h f
    simp only [conflictFields, FieldSet.contains_union, FieldSet.contains_intersect,
      Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    constructor
    · cases hw1 : v1.writable.contains f
      · left; rfl
      · right; exact h1 hw1
    · cases hw2 : v2.writable.contains f
      · left; rfl
      · right; exact h2 hw2

/-- Narrowing preserves non-conflict: subviews of compatible views remain compatible. -/
theorem narrow_preserves_non_conflict {v1 v2 v1' v2' : FieldView}
    (hdisj : v1.conflictsWith v2 = false)
    (hn1 : v1.canNarrowTo v1' = true)
    (hn2 : v2.canNarrowTo v2' = true) :
    v1'.conflictsWith v2' = false := by
  rw [not_conflictsWith_iff] at hdisj ⊢
  have ⟨hr1, hw1⟩ := canNarrowTo_sound hn1
  have ⟨hr2, hw2⟩ := canNarrowTo_sound hn2
  intro f
  have ⟨d1, d2⟩ := hdisj f
  constructor
  · intro h
    cases hr : v2'.readable.contains f
    · rfl
    · have := d1 (hw1 f h)
      have := hr2 f hr
      simp_all
  · intro h
    cases hr : v1'.readable.contains f
    · rfl
    · have := d2 (hw2 f h)
      have := hr1 f hr
      simp_all

end FieldView

/-- Concrete heap state of a 256-field struct holding 64-bit scalar field words. -/
structure StructHeap where
  fields : FieldIdx → BitVec 64

namespace StructHeap

/-- Read field `f` from `h`. -/
def readField (h : StructHeap) (f : FieldIdx) : BitVec 64 :=
  h.fields f

/-- Functional update of field `f` in `h` to `val`. -/
def writeField (h : StructHeap) (f : FieldIdx) (val : BitVec 64) : StructHeap :=
  { fields := fun g => if g = f then val else h.fields g }

/-- Apply a finite sequence of `(field, value)` mutations to `h`. -/
def applyWrites (h : StructHeap) : List (FieldIdx × BitVec 64) → StructHeap
  | [] => h
  | (f, val) :: rest => (h.writeField f val).applyWrites rest

end StructHeap

/-- Disjoint-View Non-Interference (single write):
    If two active views `v1`, `v2` satisfy `!v1.conflictsWith v2`, then mutating any field
    `f ∈ v2.writable` leaves every field `g ∈ v1.readable` bit-for-bit unchanged. -/
theorem disjoint_views_non_interference
    (v1 v2 : FieldView) (h : StructHeap)
    (f g : FieldIdx) (val : BitVec 64)
    (hdisj : v1.conflictsWith v2 = false)
    (hwrite : v2.writable.contains f = true)
    (hread : v1.readable.contains g = true) :
    (h.writeField f val).readField g = h.readField g := by
  have hneq : g ≠ f := by
    intro heq
    subst heq
    have hnotr := ((FieldView.not_conflictsWith_iff v1 v2).mp hdisj g).2 hwrite
    simp [hread] at hnotr
  simp [StructHeap.writeField, StructHeap.readField, hneq]

/-- Disjoint-View Non-Interference (arbitrary finite sequence of writes):
    Executing any trace of writes permitted by `v2.writable` leaves every field readable
    through any non-conflicting view `v1` bit-for-bit unchanged. -/
theorem disjoint_views_trace_non_interference
    (v1 v2 : FieldView) (h : StructHeap)
    (writes : List (FieldIdx × BitVec 64)) (g : FieldIdx)
    (hdisj : v1.conflictsWith v2 = false)
    (hperm : ∀ p ∈ writes, v2.writable.contains p.1 = true)
    (hread : v1.readable.contains g = true) :
    (h.applyWrites writes).readField g = h.readField g := by
  induction writes generalizing h with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : v2.writable.contains hd.1 = true := hperm hd (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, v2.writable.contains p.1 = true := fun p hp =>
      hperm p (List.mem_cons_of_mem hd hp)
    rw [StructHeap.applyWrites, ih (h.writeField hd.1 hd.2) htl]
    exact disjoint_views_non_interference v1 v2 h hd.1 g hd.2 hdisj hhd hread

end BlazeSafety
