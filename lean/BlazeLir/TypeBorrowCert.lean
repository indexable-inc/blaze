/-!
# BlazeLir.TypeBorrowCert — Isolated Zero-TCB Lean 4 Spec Leaf for Opt-In Certifying Compilation

Formalizes the exact soundness invariants enforced by Blaze's independent `#![no_std]`
certificate checkers:
- `crates/blaze-cert/src/type_borrow_cert.rs` (`BZTC01` `TypeBorrowCert` & `verify_type_borrow_cert`):
  1. Disjoint partial-borrow field-view mask aliasing soundness (`borrowConflicts`,
     `disjoint_masks_no_conflict`, `borrowConflicts_symm`, `mut_overlap_conflicts`),
  2. Move / drop liveness state-machine monotonicity (`no_use_after_move`, `no_double_move`,
     `no_double_free`, `no_drop_after_move`, `no_drop_while_borrowed`, `dead_state_monotone`),
  3. Lexical `region` / stack-frame outlives preorder & non-escape (`regionOutlives_refl`,
     `regionOutlives_trans`, `local_frame_cannot_escape_to_caller`,
     `inner_region_cannot_escape_to_outer`).
- `crates/blaze-cert/src/tv.rs` (Alive2-style `AIR` translation validation):
  4. Exact `AirRefines` reflexivity, transitivity, UB bottom, and trap/value preservation.

Core Lean 4 `v4.35.0` only — zero external dependencies, zero `sorry`, zero `admit`, zero custom
axioms.
-/

set_option maxHeartbeats 200000

namespace BlazeLir.TypeBorrowCert

/-! ### 1. Partial-Borrow Field-View Masks & Aliasing Conflict Freedom -/

/-- 64-bit partial-borrow field-view mask matching `type_borrow_cert::FieldViewMask(u64)`. -/
abbrev FieldViewMask := BitVec 64

/-- Shared (`&`) vs exclusive mutable (`&mut`) borrow kind matching `type_borrow_cert::BorrowKind`. -/
inductive BorrowKind where
  | shared
  | mut_
  deriving DecidableEq, Repr

/-- Disjointness test `m1 ∩ m2 = ∅` (`FieldViewMask::is_disjoint`: `(m1 & m2) == 0`). -/
def isDisjoint (m1 m2 : FieldViewMask) : Bool :=
  (m1 &&& m2) == 0#64

/-- Overlap test `m1 ∩ m2 ≠ ∅` (`FieldViewMask::overlaps`: `(m1 & m2) != 0`). -/
def overlaps (m1 m2 : FieldViewMask) : Bool :=
  !(isDisjoint m1 m2)

/-- Exact XOR-mutability + partial-borrow field-view conflict check matching
    `type_borrow_cert::BorrowKind::conflicts`. -/
def borrowConflicts (k1 : BorrowKind) (m1 : FieldViewMask) (k2 : BorrowKind) (m2 : FieldViewMask) :
    Bool :=
  let anyMut := match k1, k2 with
    | .shared, .shared => false
    | _, _ => true
  anyMut && overlaps m1 m2

private theorem mask_and_comm (m1 m2 : FieldViewMask) : (m1 &&& m2) = (m2 &&& m1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [Bool.and_comm]

theorem isDisjoint_symm (m1 m2 : FieldViewMask) : isDisjoint m1 m2 = isDisjoint m2 m1 := by
  simp [isDisjoint, mask_and_comm]

theorem overlaps_symm (m1 m2 : FieldViewMask) : overlaps m1 m2 = overlaps m2 m1 := by
  simp [overlaps, isDisjoint_symm]

/-- Conflict relation is symmetric. -/
theorem borrowConflicts_symm (k1 : BorrowKind) (m1 : FieldViewMask) (k2 : BorrowKind)
    (m2 : FieldViewMask) :
    borrowConflicts k1 m1 k2 m2 = borrowConflicts k2 m2 k1 m1 := by
  cases k1 <;> cases k2 <;> simp [borrowConflicts, overlaps_symm]

/-- Two shared borrows never conflict, regardless of field-view overlap. -/
theorem shared_shared_no_conflict (m1 m2 : FieldViewMask) :
    borrowConflicts .shared m1 .shared m2 = false := by
  rfl

/-- Soundness of disjoint partial-borrow field views: if `(m1 &&& m2) == 0`, then even two
    simultaneous `&mut` borrows (`&mut self.{a}` and `&mut self.{b}`) never alias! -/
theorem disjoint_masks_no_conflict (k1 k2 : BorrowKind) (m1 m2 : FieldViewMask)
    (h : isDisjoint m1 m2 = true) :
    borrowConflicts k1 m1 k2 m2 = false := by
  cases k1 <;> cases k2 <;> simp [borrowConflicts, overlaps, h]

/-- Any mutable borrow overlapping another borrow (shared or mutable) is rejected. -/
theorem mut_overlap_conflicts (k2 : BorrowKind) (m1 m2 : FieldViewMask)
    (h : overlaps m1 m2 = true) :
    borrowConflicts .mut_ m1 k2 m2 = true := by
  cases k2 <;> simp [borrowConflicts, h]

/-- Distinct single-field bit masks `i ≠ j` are disjoint and never conflict. -/
theorem distinct_fields_disjoint (i j : Nat) (hne : i ≠ j) :
    isDisjoint ((1#64) <<< i) ((1#64) <<< j) = true := by
  have hzero : ((1#64) <<< i) &&& ((1#64) <<< j) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, BitVec.getLsbD_zero]
    by_cases hki : k < i
    · simp [hki]
    · by_cases hkj : k < j
      · simp [hkj]
      · by_cases hsub_i : k - i = 0
        · have hsub_j : k - j ≠ 0 := by omega
          simp [hsub_j]
        · simp [hsub_i]
  exact beq_iff_eq.mpr hzero

theorem distinct_fields_no_conflict (k1 k2 : BorrowKind) (i j : Nat) (hne : i ≠ j) :
    borrowConflicts k1 ((1#64) <<< i) k2 ((1#64) <<< j) = false :=
  disjoint_masks_no_conflict k1 k2 _ _ (distinct_fields_disjoint i j hne)

/-! ### 2. Move / Drop Liveness State Machine & Monotonicity -/

/-- Per-local liveness state matching `type_borrow_cert::LocalState`. -/
inductive LocalState where
  | uninit
  | live
  | moved
  | dropped
  | expiredRef (loan : BitVec 16)
  | outOfScope
  deriving DecidableEq, Repr

/-- Terminal dead states (cannot be used, moved, or dropped without explicit re-init). -/
def isDead : LocalState → Bool
  | .moved => true
  | .dropped => true
  | .expiredRef _ => true
  | .outOfScope => true
  | .uninit => false
  | .live => false

/-- Shared/copy read transition (`CertStep::UseCopy` / `CertStep::TypingCheck`). -/
def stepUse (s : LocalState) : Option LocalState :=
  match s with
  | .live => some .live
  | _ => none

/-- Move transition for non-`Copy` / `#[blaze::linear]` locals (`CertStep::Move`). -/
def stepMove (s : LocalState) (activeLoans : Nat) : Option LocalState :=
  match s, activeLoans with
  | .live, 0 => some .moved
  | _, _ => none

/-- Drop transition (`CertStep::Drop`): requires live state AND zero active loans! -/
def stepDrop (s : LocalState) (activeLoans : Nat) : Option LocalState :=
  match s, activeLoans with
  | .live, 0 => some .dropped
  | _, _ => none

/-- Lexical region exit transition (`CertStep::EndRegion`): requires zero active loans! -/
def stepEndRegion (activeLoans : Nat) : Option LocalState :=
  match activeLoans with
  | 0 => some .outOfScope
  | _ + 1 => none

theorem no_use_after_move : stepUse .moved = none := rfl

theorem no_double_move (loans : Nat) : stepMove .moved loans = none := rfl

theorem no_double_free (loans : Nat) : stepDrop .dropped loans = none := rfl

theorem no_drop_after_move (loans : Nat) : stepDrop .moved loans = none := rfl

theorem no_drop_while_borrowed (s : LocalState) (loans : Nat) (h : loans > 0) :
    stepDrop s loans = none := by
  cases loans with
  | zero => omega
  | succ k => cases s <;> rfl

theorem no_move_while_borrowed (s : LocalState) (loans : Nat) (h : loans > 0) :
    stepMove s loans = none := by
  cases loans with
  | zero => omega
  | succ k => cases s <;> rfl

theorem no_region_exit_with_dangling_loan (loans : Nat) (h : loans > 0) :
    stepEndRegion loans = none := by
  cases loans with
  | zero => omega
  | succ k => rfl

/-- Move transitions strictly enter a dead state (`moved`). -/
theorem move_enters_dead_state (s s' : LocalState) (loans : Nat)
    (h : stepMove s loans = some s') :
    isDead s' = true := by
  cases s <;> cases loans <;> simp [stepMove] at h
  subst h
  rfl

/-- Drop transitions strictly enter a dead state (`dropped`). -/
theorem drop_enters_dead_state (s s' : LocalState) (loans : Nat)
    (h : stepDrop s loans = some s') :
    isDead s' = true := by
  cases s <;> cases loans <;> simp [stepDrop] at h
  subst h
  rfl

/-- Use, move and drop reject a dead local, including a reference whose loan ended. -/
theorem dead_state_monotone (s : LocalState) (loans : Nat) (hDead : isDead s = true) :
    stepUse s = none ∧ stepMove s loans = none ∧ stepDrop s loans = none := by
  cases s <;> simp [isDead] at hDead <;> exact ⟨rfl, rfl, rfl⟩

/-! ### 3. Lexical `region` / Stack-Frame Outlives & Non-Escape -/

/-- Root-to-region sequence of `RegionId(u16)` values in the validated region tree.
    Include the root ID so paths in distinct trees remain distinct. -/
abbrev RegionPath := List (BitVec 16)

/-- The parent walk in `region_outlives` reaches `outer` exactly when its path
    is a prefix of the path to `inner`. -/
def RegionOutlives (outer inner : RegionPath) : Prop :=
  ∃ tail : RegionPath, inner = outer ++ tail

theorem regionOutlives_refl (d : RegionPath) : RegionOutlives d d :=
  ⟨[], (List.append_nil d).symm⟩

theorem regionOutlives_trans {a b c : RegionPath}
    (hab : RegionOutlives a b) (hbc : RegionOutlives b c) :
    RegionOutlives a c := by
  obtain ⟨s, hs⟩ := hab
  obtain ⟨t, ht⟩ := hbc
  exact ⟨s ++ t, by rw [ht, hs, List.append_assoc]⟩

-- Siblings have equal depth, but the parent walk never visits the other sibling.
example : ¬ RegionOutlives [0, 1] [0, 2] := by
  rintro ⟨tail, h⟩
  change [0, 2] = 0 :: 1 :: tail at h
  have hne : (2 : BitVec 16) ≠ 1 := by decide
  exact hne (List.cons.inj (List.cons.inj h).2).1

/-- No reference to an inner lexical `region` can escape into a strictly outer `region`. -/
theorem inner_region_cannot_escape_to_outer (inner outer : RegionPath)
    (hStrict : outer.length < inner.length) :
    ¬ RegionOutlives inner outer := by
  rintro ⟨tail, h⟩
  rw [h, List.length_append] at hStrict
  omega

/-- A local stack frame nested below its caller cannot outlive that caller. -/
theorem local_frame_cannot_escape_to_caller (owner caller : RegionPath)
    (hLocal : caller.length < owner.length) : ¬ RegionOutlives owner caller :=
  inner_region_cannot_escape_to_outer owner caller hLocal

/-! ### 4. Alive2-Style `AIR` Translation Validation Refinement (`AirRefines`) -/

/-- Execution outcome matching `tv::AirOutcome`. -/
inductive AirOutcome (α : Type) where
  | ok (v : α)
  | trap
  | ub
  deriving DecidableEq, Repr

/-- Exact Alive2 refinement relation `before ⊑ after` matching `tv::air_refines`:
    whenever `before` is not `ub`, `after` MUST equal `before` (exact value or exact trap). -/
def AirRefines {α : Type} (before after : AirOutcome α) : Prop :=
  before ≠ .ub → after = before

theorem airRefines_refl {α : Type} (x : AirOutcome α) : AirRefines x x :=
  fun _ => rfl

/-- Composition of verified AIR passes preserves Alive2 refinement (`before ⊑ mid ⊑ after`). -/
theorem airRefines_trans {α : Type} {a b c : AirOutcome α}
    (hab : AirRefines a b) (hbc : AirRefines b c) :
    AirRefines a c := by
  intro ha
  have hb := hab ha
  rw [hb] at hbc
  exact hbc ha

/-- UB in `before` refines to any outcome in `after`. -/
theorem airRefines_ub_bot {α : Type} (after : AirOutcome α) : AirRefines .ub after :=
  fun h => absurd rfl h

/-- Introducing a trap where `before` returned `ok v` is NEVER a valid refinement. -/
theorem airRefines_ok_not_trap {α : Type} (v : α) : ¬ AirRefines (.ok v) .trap := by
  intro h
  have heq : AirOutcome.trap = AirOutcome.ok v := h (by intro hcontra; cases hcontra)
  cases heq

/-- If `before = ok v` and `after = ok w` refines it, then `w = v` identically. -/
theorem airRefines_ok_eq {α : Type} {v w : α} (h : AirRefines (.ok v) (.ok w)) : w = v := by
  have heq : AirOutcome.ok w = AirOutcome.ok v := h (by intro hcontra; cases hcontra)
  cases heq
  rfl

end BlazeLir.TypeBorrowCert
