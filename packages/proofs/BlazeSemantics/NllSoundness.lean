/-!
# BlazeSemantics.NllSoundness — Formal Lean 4 DTT Soundness of Rust NLL / Polonius CFG Borrow Checking

Machine-checked formalization of **Non-Lexical Lifetimes (NLL) & Polonius CFG Borrow Checking**
in pure dependent type theory (core Lean 4, zero `sorry`s, zero `native_decide`, standard kernel
axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Hierarchical Place-Path Model & Pure DTT Memory Layout**:
   - `Place` (base local `Place.base id` + field projections `Place.field p f`), exact prefix
     relation `Place.isPrefix`, and conflict predicate `placesConflict : Place → Place → Bool`.
   - `ValidLayout`: pure DTT hierarchical memory layout assigning raw `Nat` addresses to places
     with disjoint locals, field containment, and disjoint sibling fields (plus constructive
     non-vacuity witness `canonicalLayout : ValidLayout`).
   - `placesDisjoint_sound`: proves `placesConflict p q = false` implies `p` and `q` occupy
     disjoint raw `Nat` memory addresses under every `ValidLayout` (with concrete corollary
     `struct_fields_0_1_disjoint` for `s.0` vs `s.1`).

2. **Arbitrary CFG Operational Semantics (Including Loop Back-Edges)**:
   - `Stmt`: `Alloc`, `Assign`, `Read`, `Write`, `Move`, `BorrowShared`, `BorrowMut`,
     `ReserveTwoPhase`, `ActivateTwoPhase`, `ReborrowMut`, `EndLoan`, `Drop`.
   - `Terminator`: `Goto`, `Branch`, `Return (Option LoanId)`.
   - `LoansConsistent L σ`: pure DTT aliasing-XOR-mutability invariant over raw `Nat` addresses,
     reborrow stack validity (`IsAncestor`), live target locals, and unmoved target places.
   - `CfgMemSafe cfg`: full path-quantified memory safety across ALL reachable CFG paths
     (arbitrary branch choices and arbitrary loop back-edge iterations).

3. **Executable NLL / Polonius Dataflow Fixpoint Checker (`checkNll : Cfg → Bool`)**:
   - Bounded reverse-postorder (`rpoOrder`) dataflow fixpoint over abstract must-live locals,
     may-moved places, may-active loans, and must-active loans (matching `crates/ix-borrow-nll/`),
     certified by post-fixpoint verification (`verifyFixpoint`).

4. **Master Soundness Theorems & `decide`-Verified Witnesses**:
   - `checkNll_sound : ∀ cfg, checkNll cfg = true → CfgMemSafe cfg` (no use-after-move,
     no `&mut` aliasing across any CFG path including loop back-edges, no mutation while
     shared-borrowed, no dangling return, no drop-while-borrowed).
   - `disjoint_field_borrows_safe`: proves `&mut s.0` and `&mut s.1` simultaneously live
     preserve memory safety and occupy disjoint raw addresses.
   - `two_phase_borrow_sound`: proves shared reads and shared borrows during `ReserveTwoPhase`
     before `ActivateTwoPhase` preserve exclusivity.
   - `polonius_conditional_return_safe`: `decide`-verified proof that Polonius Problem Case #3
     (`if cond { return r } else { mutate x }`) passes `checkNll` and is memory safe, while a
     loop back-edge aliasing conflict and overlapping `&mut s` + `&s.0` are rejected.

Core Lean 4 only — zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace BlazeSemantics.NllSoundness

/-! ### Section 1: Hierarchical Place-Path Model & Pure DTT Memory Layout -/

abbrev LocalId := Nat
abbrev FieldId := Nat
abbrev LoanId  := Nat
abbrev BlockId := Nat

/-- Hierarchical memory place: a base stack/parameter local plus zero or more field projections. -/
inductive Place where
  | base  (id : LocalId)
  | field (p : Place) (f : FieldId)
  deriving DecidableEq, Repr

/-- Root local identifier of a place. -/
def Place.rootLocal : Place → LocalId
  | .base id   => id
  | .field p _ => p.rootLocal

/-- Projection depth (number of `.field` projections above `.base`). -/
def Place.depth : Place → Nat
  | .base _    => 0
  | .field p _ => p.depth + 1

/-- `p.isPrefix q = true` iff `p` is an ancestor of (or equal to) `q` in the place tree. -/
def Place.isPrefix (p : Place) : Place → Bool
  | .base id    => p == .base id
  | .field q' f => p == .field q' f || p.isPrefix q'

/-- Two places conflict iff one is a prefix (ancestor) of the other. -/
def placesConflict (p q : Place) : Bool :=
  p.isPrefix q || q.isPrefix p

theorem Place.isPrefix_refl (p : Place) : p.isPrefix p = true := by
  cases p <;> simp [Place.isPrefix]

theorem Place.isPrefix_field_right {p q : Place} {f : FieldId}
    (h : p.isPrefix q = true) : p.isPrefix (.field q f) = true := by
  simp [Place.isPrefix, h]

theorem Place.isPrefix_depth_le {p q : Place} (h : p.isPrefix q = true) :
    p.depth ≤ q.depth := by
  induction q with
  | base id =>
    simp [Place.isPrefix] at h
    subst h; exact Nat.le_refl _
  | field q' f ih =>
    simp [Place.isPrefix, Bool.or_eq_true] at h
    rcases h with rfl | h'
    · exact Nat.le_refl _
    · have hle := ih h'
      simp [Place.depth]
      omega

theorem Place.isPrefix_antisymm {p q : Place}
    (hpq : p.isPrefix q = true) (hqp : q.isPrefix p = true) : p = q := by
  have hd2 := Place.isPrefix_depth_le hqp
  cases q with
  | base id =>
    simp [Place.isPrefix] at hpq
    exact hpq
  | field q' f =>
    simp [Place.isPrefix, Bool.or_eq_true] at hpq
    rcases hpq with rfl | h'
    · rfl
    · have hlt := Place.isPrefix_depth_le h'
      simp [Place.depth] at hd2
      omega

theorem Place.isPrefix_trans {p q r : Place}
    (hpq : p.isPrefix q = true) (hqr : q.isPrefix r = true) : p.isPrefix r = true := by
  induction r with
  | base id =>
    simp [Place.isPrefix] at hqr
    subst hqr; exact hpq
  | field r' f ih =>
    simp [Place.isPrefix, Bool.or_eq_true] at hqr
    rcases hqr with rfl | h'
    · exact hpq
    · exact Place.isPrefix_field_right (ih h')

theorem Place.rootLocal_isPrefix (p : Place) :
    (Place.base p.rootLocal).isPrefix p = true := by
  induction p with
  | base id => simp [Place.rootLocal, Place.isPrefix]
  | field p' f ih =>
    simp only [Place.rootLocal]
    exact Place.isPrefix_field_right ih

theorem Place.isPrefix_rootLocal_eq {p q : Place}
    (h : p.isPrefix q = true) : p.rootLocal = q.rootLocal := by
  induction q with
  | base id =>
    simp [Place.isPrefix] at h
    subst h; rfl
  | field q' f ih =>
    simp [Place.isPrefix, Bool.or_eq_true] at h
    rcases h with rfl | h'
    · rfl
    · simpa [Place.rootLocal] using ih h'

theorem Place.isPrefix_field_inv {p q : Place} {f : FieldId}
    (h : p.isPrefix (.field q f) = true) (hne : p ≠ .field q f) :
    p.isPrefix q = true := by
  simp [Place.isPrefix, hne] at h
  exact h

theorem Place.isPrefix_field_left {p q : Place} {f : FieldId}
    (h : (Place.field p f).isPrefix q = true) : p.isPrefix q = true :=
  Place.isPrefix_trans (Place.isPrefix_field_right (Place.isPrefix_refl p)) h

theorem placesConflict_refl (p : Place) : placesConflict p p = true := by
  simp [placesConflict, Place.isPrefix_refl]

theorem placesConflict_symm (p q : Place) : placesConflict p q = placesConflict q p := by
  simp [placesConflict, Bool.or_comm]

theorem placesConflict_of_isPrefix_left {p q : Place} (h : p.isPrefix q = true) :
    placesConflict p q = true := by
  simp [placesConflict, h]

theorem placesConflict_of_isPrefix_right {p q : Place} (h : q.isPrefix p = true) :
    placesConflict p q = true := by
  simp [placesConflict, h]

theorem placesConflict_false_ne {p q : Place} (h : placesConflict p q = false) : p ≠ q := by
  intro heq
  subst heq
  rw [placesConflict_refl] at h
  cases h

/-- Pure DTT hierarchical memory layout assigning each `Place` a nonempty set of raw `Nat`
    memory addresses satisfying Rust's structural layout axioms:
    1. Distinct base locals occupy disjoint raw addresses.
    2. Every field `p.f` is contained within its parent `p`'s address footprint.
    3. Distinct sibling fields `p.f` and `p.g` (`f ≠ g`) occupy disjoint raw addresses. -/
structure ValidLayout where
  ownsAddr        : Place → Nat → Prop
  nonempty        : ∀ p, ∃ a, ownsAddr p a
  locals_disjoint : ∀ i j a, i ≠ j → ¬ (ownsAddr (.base i) a ∧ ownsAddr (.base j) a)
  field_subset    : ∀ p f a, ownsAddr (.field p f) a → ownsAddr p a
  fields_disjoint : ∀ p f g a, f ≠ g → ¬ (ownsAddr (.field p f) a ∧ ownsAddr (.field p g) a)

theorem ValidLayout.isPrefix_subset (L : ValidLayout) {p q : Place}
    (h : p.isPrefix q = true) : ∀ a, L.ownsAddr q a → L.ownsAddr p a := by
  induction q with
  | base id =>
    simp [Place.isPrefix] at h
    subst h; intro _ ha; exact ha
  | field q' f ih =>
    simp [Place.isPrefix, Bool.or_eq_true] at h
    rcases h with rfl | h'
    · intro _ ha; exact ha
    · intro a ha
      exact ih h' a (L.field_subset q' f a ha)

/-- Helper: strong induction on combined place depth for `placesDisjoint_sound`. -/
private theorem placesDisjoint_sound_aux (L : ValidLayout) :
    ∀ n p q, p.depth + q.depth ≤ n →
      placesConflict p q = false →
      ∀ a : Nat, ¬ (L.ownsAddr p a ∧ L.ownsAddr q a) := by
  intro n
  induction n with
  | zero =>
    intro p q hdep hdisj a
    cases p with
    | field p' f => simp [Place.depth] at hdep
    | base i =>
      cases q with
      | field q' g => simp [Place.depth] at hdep
      | base j =>
        have hne : i ≠ j := by
          intro hij
          subst hij
          have := placesConflict_false_ne hdisj
          exact this rfl
        exact L.locals_disjoint i j a hne
  | succ n ih =>
    intro p q hdep hdisj a
    cases p with
    | base i =>
      cases q with
      | base j =>
        have hne : i ≠ j := by
          intro hij
          subst hij
          exact placesConflict_false_ne hdisj rfl
        exact L.locals_disjoint i j a hne
      | field q' g =>
        have hdisj' : placesConflict (.base i) q' = false := by
          cases hc : placesConflict (.base i) q' with
          | false => rfl
          | true =>
            simp [placesConflict, Bool.or_eq_true] at hc
            rcases hc with h1 | h2
            · have := placesConflict_of_isPrefix_left (Place.isPrefix_field_right (f := g) h1)
              rw [this] at hdisj; cases hdisj
            · have heq : q' = .base i := by
                simpa [Place.isPrefix] using h2
              subst heq
              have := placesConflict_of_isPrefix_left (Place.isPrefix_field_right (f := g) (Place.isPrefix_refl (.base i)))
              rw [this] at hdisj; cases hdisj
        intro ⟨hp, hq⟩
        have hdep' : (Place.base i).depth + q'.depth ≤ n := by
          simp [Place.depth] at hdep ⊢; omega
        exact ih (.base i) q' hdep' hdisj' a ⟨hp, L.field_subset q' g a hq⟩
    | field p' f =>
      cases q with
      | base j =>
        have hdisj' : placesConflict p' (.base j) = false := by
          cases hc : placesConflict p' (.base j) with
          | false => rfl
          | true =>
            simp [placesConflict, Bool.or_eq_true] at hc
            rcases hc with h1 | h2
            · have heq : p' = .base j := by
                simpa [Place.isPrefix] using h1
              subst heq
              have := placesConflict_of_isPrefix_right (Place.isPrefix_field_right (f := f) (Place.isPrefix_refl (.base j)))
              rw [this] at hdisj; cases hdisj
            · have := placesConflict_of_isPrefix_right (Place.isPrefix_field_right (f := f) h2)
              rw [this] at hdisj; cases hdisj
        intro ⟨hp, hq⟩
        have hdep' : p'.depth + (Place.base j).depth ≤ n := by
          simp [Place.depth] at hdep ⊢; omega
        exact ih p' (.base j) hdep' hdisj' a ⟨L.field_subset p' f a hp, hq⟩
      | field q' g =>
        by_cases h1 : placesConflict p' (.field q' g) = false
        · intro ⟨hp, hq⟩
          have hdep' : p'.depth + (Place.field q' g).depth ≤ n := by
            simp [Place.depth] at hdep ⊢; omega
          exact ih p' (.field q' g) hdep' h1 a ⟨L.field_subset p' f a hp, hq⟩
        · by_cases h2 : placesConflict (.field p' f) q' = false
          · intro ⟨hp, hq⟩
            have hdep' : (Place.field p' f).depth + q'.depth ≤ n := by
              simp [Place.depth] at hdep ⊢; omega
            exact ih (.field p' f) q' hdep' h2 a ⟨hp, L.field_subset q' g a hq⟩
          · -- Both `p'` conflicts with `q'.g` AND `p'.f` conflicts with `q'` -> must have `p' = q'`!
            have hc1 : placesConflict p' (.field q' g) = true := by
              cases h : placesConflict p' (.field q' g) <;> simp_all
            have hc2 : placesConflict (.field p' f) q' = true := by
              cases h : placesConflict (.field p' f) q' <;> simp_all
            simp [placesConflict, Bool.or_eq_true] at hc1 hc2
            have hp'_pre_q : p'.isPrefix (.field q' g) = true := by
              rcases hc1 with hpre | hpre
              · exact hpre
              · have := placesConflict_of_isPrefix_right (Place.isPrefix_field_right (f := f) hpre)
                rw [this] at hdisj; cases hdisj
            have hq'_pre_p : q'.isPrefix (.field p' f) = true := by
              rcases hc2 with hpre | hpre
              · have := placesConflict_of_isPrefix_left (Place.isPrefix_field_right (f := g) hpre)
                rw [this] at hdisj; cases hdisj
              · exact hpre
            have hp'_ne_q : p' ≠ .field q' g := by
              intro heq
              rw [← heq] at hdisj
              have := placesConflict_of_isPrefix_right (Place.isPrefix_field_right (f := f) (Place.isPrefix_refl p'))
              rw [this] at hdisj; cases hdisj
            have hq'_ne_p : q' ≠ .field p' f := by
              intro heq
              rw [← heq] at hdisj
              have := placesConflict_of_isPrefix_left (Place.isPrefix_field_right (f := g) (Place.isPrefix_refl q'))
              rw [this] at hdisj; cases hdisj
            have hpq' : p'.isPrefix q' = true := Place.isPrefix_field_inv hp'_pre_q hp'_ne_q
            have hqp' : q'.isPrefix p' = true := Place.isPrefix_field_inv hq'_pre_p hq'_ne_p
            have hpq_eq : p' = q' := Place.isPrefix_antisymm hpq' hqp'
            subst hpq_eq
            have hfg : f ≠ g := by
              intro hfg_eq
              subst hfg_eq
              exact placesConflict_false_ne hdisj rfl
            exact L.fields_disjoint p' f g a hfg

/-- **Master Place Disjointness Theorem**:
    If `placesConflict p q = false`, then `p` and `q` occupy completely disjoint sets of raw
    `Nat` memory addresses under EVERY valid hierarchical memory layout `L : ValidLayout`. -/
theorem placesDisjoint_sound (L : ValidLayout) (p q : Place)
    (hdisj : placesConflict p q = false) :
    ∀ a : Nat, ¬ (L.ownsAddr p a ∧ L.ownsAddr q a) :=
  placesDisjoint_sound_aux L (p.depth + q.depth) p q (Nat.le_refl _) hdisj

/-- Corollary: distinct fields `s.f1` and `s.f2` (`f1 ≠ f2`) of any struct `s` occupy disjoint
    raw memory addresses under every `ValidLayout`. -/
theorem struct_fields_disjoint (L : ValidLayout) (s : LocalId) (f1 f2 : FieldId) (hne : f1 ≠ f2) :
    ∀ a : Nat, ¬ (L.ownsAddr (.field (.base s) f1) a ∧ L.ownsAddr (.field (.base s) f2) a) := by
  apply placesDisjoint_sound L
  simp [placesConflict, Place.isPrefix, hne, Ne.symm hne]

/-- Concrete corollary: struct fields `s.0` and `s.1` occupy disjoint raw memory addresses. -/
theorem struct_fields_0_1_disjoint (L : ValidLayout) (s : LocalId) :
    ∀ a : Nat, ¬ (L.ownsAddr (.field (.base s) 0) a ∧ L.ownsAddr (.field (.base s) 1) a) :=
  struct_fields_disjoint L s 0 1 (by decide)

/-! #### Constructive Non-Vacuity Witness (`canonicalLayout : ValidLayout`) -/

/-- Standard Cantor pairing function `Nat × Nat → Nat` (injective, pure arithmetic). -/
def cantorPair (x y : Nat) : Nat :=
  (x + y) * (x + y + 1) / 2 + y

private theorem cantorPair_inj {x1 y1 x2 y2 : Nat}
    (h : cantorPair x1 y1 = cantorPair x2 y2) : x1 = x2 ∧ y1 = y2 := by
  unfold cantorPair at h
  have tri_step : ∀ s, (s + 1) * (s + 2) / 2 = s * (s + 1) / 2 + (s + 1) := by
    intro s
    have hmul : (s + 1) * (s + 2) = s * (s + 1) + 2 * (s + 1) := by
      have : (s + 1) * (s + 2) = (s + 1) * s + (s + 1) * 2 := Nat.mul_add (s + 1) s 2
      rw [this, Nat.mul_comm (s + 1) s, Nat.mul_comm (s + 1) 2]
    rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  have tri_mono : ∀ s1 s2, s1 < s2 → s1 * (s1 + 1) / 2 + s1 < s2 * (s2 + 1) / 2 := by
    intro s1 s2 hlt
    induction hlt with
    | refl =>
      rw [tri_step]
      omega
    | @step m _ ih =>
      rw [tri_step m]
      omega
  have hsum : x1 + y1 = x2 + y2 := by
    by_cases hlt : x1 + y1 < x2 + y2
    · have := tri_mono (x1 + y1) (x2 + y2) hlt
      omega
    · by_cases hgt : x2 + y2 < x1 + y1
      · have := tri_mono (x2 + y2) (x1 + y1) hgt
        omega
      · omega
  rw [hsum] at h
  constructor <;> omega

/-- Injective encoding of hierarchical `Place` trees into raw `Nat` addresses. -/
def encodePlace : Place → Nat
  | .base id   => 2 * id
  | .field p f => 2 * cantorPair (encodePlace p) f + 1

private theorem encodePlace_inj {p q : Place} (h : encodePlace p = encodePlace q) : p = q := by
  induction p generalizing q with
  | base i =>
    cases q with
    | base j =>
      simp [encodePlace] at h
      exact congrArg Place.base (Nat.mul_left_cancel (by decide : 0 < 2) h)
    | field q' g =>
      simp [encodePlace] at h
      omega
  | field p' f ih =>
    cases q with
    | base j =>
      simp [encodePlace] at h
      omega
    | field q' g =>
      simp [encodePlace] at h
      have hpair : cantorPair (encodePlace p') f = cantorPair (encodePlace q') g := by omega
      have ⟨hp, hf⟩ := cantorPair_inj hpair
      rw [ih hp, hf]

/-- Tree-consistency lemma: if two sibling fields `p.f` and `p.g` are both prefixes of the
    same place `q`, then `f = g`. -/
private theorem Place.sibling_common_descendant {p q : Place} {f g : FieldId}
    (hf : (Place.field p f).isPrefix q = true)
    (hg : (Place.field p g).isPrefix q = true) : f = g := by
  induction q with
  | base id =>
    simp [Place.isPrefix] at hf
  | field q' k ih =>
    by_cases h1 : Place.field p f = Place.field q' k
    · injection h1 with hp hk
      subst hp; subst hk
      by_cases h2 : Place.field p g = Place.field p f
      · injection h2 with _ hgf; exact hgf.symm
      · have hpg := Place.isPrefix_field_inv hg h2
        have hd := Place.isPrefix_depth_le hpg
        simp [Place.depth] at hd
        omega
    · by_cases h2 : Place.field p g = Place.field q' k
      · injection h2 with hp hk
        subst hp; subst hk
        have hpf := Place.isPrefix_field_inv hf h1
        have hd := Place.isPrefix_depth_le hpf
        simp [Place.depth] at hd
        omega
      · exact ih (Place.isPrefix_field_inv hf h1) (Place.isPrefix_field_inv hg h2)

/-- Concrete constructive `ValidLayout` proving the layout specification is inhabited and
    non-vacuous (zero axioms). -/
def canonicalLayout : ValidLayout where
  ownsAddr p a := ∃ q : Place, p.isPrefix q = true ∧ encodePlace q = a
  nonempty p := ⟨encodePlace p, p, Place.isPrefix_refl p, rfl⟩
  locals_disjoint i j a hij := by
    rintro ⟨⟨q1, h1, he1⟩, ⟨q2, h2, he2⟩⟩
    have hq : q1 = q2 := encodePlace_inj (he1.trans he2.symm)
    subst hq
    have hr1 := Place.isPrefix_rootLocal_eq h1
    have hr2 := Place.isPrefix_rootLocal_eq h2
    simp [Place.rootLocal] at hr1 hr2
    exact hij (hr1.trans hr2.symm)
  field_subset p f a := by
    rintro ⟨q, hq, he⟩
    exact ⟨q, Place.isPrefix_field_left hq, he⟩
  fields_disjoint p f g a hfg := by
    rintro ⟨⟨q1, h1, he1⟩, ⟨q2, h2, he2⟩⟩
    have hq : q1 = q2 := encodePlace_inj (he1.trans he2.symm)
    subst hq
    exact hfg (Place.sibling_common_descendant h1 h2)

theorem canonicalLayout_exists : Nonempty ValidLayout := ⟨canonicalLayout⟩

/-! ### Section 2: CFG Syntax, Concrete Operational State & Safety Semantics -/

/-- Statements inside a basic block, covering Rust ownership, moves, shared/mutable borrows,
    two-phase borrows (`ReserveTwoPhase` / `ActivateTwoPhase`), mutable reborrow stacks
    (`ReborrowMut`), NLL/Polonius non-lexical loan ends (`EndLoan`), and drops (`Drop`). -/
inductive Stmt where
  | Alloc            (loc : LocalId)
  | Assign           (dst : Place)
  | Read             (place : Place)
  | Write            (place : Place)
  | Move             (src : Place) (dst : Place)
  | BorrowShared     (loan : LoanId) (place : Place)
  | BorrowMut        (loan : LoanId) (place : Place)
  | ReserveTwoPhase  (loan : LoanId) (place : Place)
  | ActivateTwoPhase (loan : LoanId)
  | ReborrowMut      (childLoan : LoanId) (parentLoan : LoanId) (place : Place)
  | EndLoan          (loan : LoanId)
  | Drop             (loc : LocalId)
  deriving DecidableEq, Repr

/-- Basic block terminator supporting arbitrary control flow (including loop back-edges)
    and optional reference returns (`Return (some loan)`). -/
inductive Terminator where
  | Goto   (target : BlockId)
  | Branch (thenTarget : BlockId) (elseTarget : BlockId)
  | Return (retLoan : Option LoanId)
  deriving DecidableEq, Repr

/-- A CFG basic block: sequential statements followed by a terminator. -/
structure BasicBlock where
  stmts : List Stmt
  term  : Terminator
  deriving DecidableEq, Repr

/-- A control-flow graph with caller-owned input parameters (`params` outlive the function call),
    an entry block ID, and an indexed array/list of basic blocks. -/
structure Cfg where
  params : List LocalId
  entry  : BlockId
  blocks : List BasicBlock
  deriving DecidableEq, Repr

/-- Successor block IDs of a terminator. -/
def termSuccessors : Terminator → List BlockId
  | .Goto t       => [t]
  | .Branch t1 t2 => [t1, t2]
  | .Return _     => []

/-- Runtime/borrow-checker kind of a loan. -/
inductive LoanKind where
  | shared       -- `&T` shared read-only loan
  | mutReserved  -- two-phase `&mut T` in reserved state (allows shared reads/borrows)
  | mutActive    -- active exclusive `&mut T` loan
  deriving DecidableEq, Repr

/-- An active or reserved loan tracked by NLL / Polonius, including optional reborrow parent. -/
structure ActiveLoan where
  id     : LoanId
  place  : Place
  kind   : LoanKind
  parent : Option LoanId
  deriving DecidableEq, Repr

/-- Concrete operational state of live locals, moved-out places, and active/reserved loans. -/
structure ConcreteState where
  liveLocals  : List LocalId
  movedPlaces : List Place
  loans       : List ActiveLoan
  deriving DecidableEq, Repr

/-- Initial concrete state at function entry: caller parameters are live, nothing moved or borrowed. -/
def initConcreteState (params : List LocalId) : ConcreteState :=
  { liveLocals := params, movedPlaces := [], loans := [] }

/-- Reborrow-stack ancestry relation: `IsAncestor loans anc cur` holds iff `anc` lies strictly
    above `cur` on the active reborrow parent chain in `loans`. -/
inductive IsAncestor (loans : List ActiveLoan) : LoanId → LoanId → Prop where
  | direct {c : ActiveLoan} (hc : c ∈ loans) (p : LoanId) (hp : c.parent = some p) :
      IsAncestor loans p c.id
  | step {c : ActiveLoan} (hc : c ∈ loans) {mid anc : LoanId}
      (hp : c.parent = some mid) (h : IsAncestor loans anc mid) :
      IsAncestor loans anc c.id

theorem IsAncestor.mono {l1 l2 : List ActiveLoan} (hsub : ∀ x, x ∈ l1 → x ∈ l2)
    {a b : LoanId} (h : IsAncestor l1 a b) : IsAncestor l2 a b := by
  induction h with
  | direct hc p hp => exact IsAncestor.direct (hsub _ hc) p hp
  | step hc hp _ ih => exact IsAncestor.step (hsub _ hc) hp ih

/-- Executable bounded reborrow-stack ancestry check. -/
def isAncestorBool : Nat → List ActiveLoan → LoanId → LoanId → Bool
  | 0, _, _, _ => false
  | fuel + 1, loans, anc, cur =>
    loans.any fun c =>
      c.id == cur &&
      match c.parent with
      | none => false
      | some p => p == anc || isAncestorBool fuel loans anc p

theorem isAncestorBool_sound : ∀ fuel loans anc cur,
    isAncestorBool fuel loans anc cur = true → IsAncestor loans anc cur := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [isAncestorBool] at h
  | succ fuel ih =>
    intro loans anc cur h
    simp only [isAncestorBool, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨c, hc_mem, hc_id, hpar⟩
    subst hc_id
    cases hp : c.parent with
    | none => simp [hp] at hpar
    | some p =>
      simp only [hp, Bool.or_eq_true, beq_iff_eq] at hpar
      rcases hpar with rfl | hrec
      · exact IsAncestor.direct hc_mem p hp
      · exact IsAncestor.step hc_mem hp (ih loans anc p hrec)

/-- Removing a loan `x` that has NO active child preserves all ancestor relations among
    remaining loans. -/
theorem IsAncestor.filter_preserved {loans : List ActiveLoan} {x : LoanId}
    (hnochild : ∀ c ∈ loans, c.parent ≠ some x)
    {a b : LoanId} (h : IsAncestor loans a b) (ha : a ≠ x) (hb : b ≠ x) :
    IsAncestor (loans.filter (fun l => l.id != x)) a b := by
  induction h with
  | @direct c hc p hp =>
    have hc' : c ∈ loans.filter (fun l => l.id != x) := by
      simp [List.mem_filter, hc, hb]
    exact IsAncestor.direct hc' p hp
  | @step c hc mid anc hp _ ih =>
    have hc' : c ∈ loans.filter (fun l => l.id != x) := by
      simp [List.mem_filter, hc, hb]
    have hmid_ne : mid ≠ x := by
      intro hmx
      subst hmx
      exact hnochild c hc hp
    exact IsAncestor.step hc' hp (ih ha hmid_ne)

/-- Mapping `kind` while preserving `id` and `parent` preserves `IsAncestor` in both directions. -/
private theorem IsAncestor.map_kind_iff {loans : List ActiveLoan}
    (f : ActiveLoan → ActiveLoan)
    (hid : ∀ l, (f l).id = l.id) (hpar : ∀ l, (f l).parent = l.parent)
    {a b : LoanId} :
    IsAncestor (loans.map f) a b ↔ IsAncestor loans a b := by
  constructor
  · intro h
    induction h with
    | @direct c hc p hp =>
      rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
      rw [hid c0]
      rw [hpar c0] at hp
      exact IsAncestor.direct hc0 p hp
    | @step c hc mid anc hp _ ih =>
      rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
      rw [hid c0]
      rw [hpar c0] at hp
      exact IsAncestor.step hc0 hp ih
  · intro h
    induction h with
    | @direct c hc p hp =>
      have hfc : f c ∈ loans.map f := List.mem_map_of_mem hc
      have h1 := IsAncestor.direct hfc p (by rw [hpar c]; exact hp)
      simpa [hid c] using h1
    | @step c hc mid anc hp _ ih =>
      have hfc : f c ∈ loans.map f := List.mem_map_of_mem hc
      have h1 := IsAncestor.step hfc (by rw [hpar c]; exact hp) ih
      simpa [hid c] using h1

/-- Two loans are related iff they are identical or one is a reborrow ancestor of the other. -/
def LoanRelated (loans : List ActiveLoan) (id1 id2 : LoanId) : Prop :=
  id1 = id2 ∨ IsAncestor loans id1 id2 ∨ IsAncestor loans id2 id1

/-- Two loan kinds conflict when they overlap on raw memory addresses:
    - `.mutActive` conflicts with ANY loan (shared, reserved, or mutable);
    - `.mutReserved` conflicts with `.mutReserved` and `.mutActive` (but NOT `.shared`);
    - `.shared` is compatible with `.shared` and `.mutReserved`. -/
def KindConflicts : LoanKind → LoanKind → Prop
  | .mutActive, _ => True
  | _, .mutActive => True
  | .mutReserved, .mutReserved => True
  | _, _ => False

/-- Pure DTT memory & aliasing safety invariant for a concrete state `σ` under layout `L`. -/
structure LoansConsistent (L : ValidLayout) (σ : ConcreteState) : Prop where
  uniqueIds     : ∀ l1 ∈ σ.loans, ∀ l2 ∈ σ.loans, l1.id = l2.id → l1 = l2
  liveTarget    : ∀ l ∈ σ.loans, l.place.rootLocal ∈ σ.liveLocals
  unmovedTarget : ∀ l ∈ σ.loans, ∀ mp ∈ σ.movedPlaces, placesConflict mp l.place = false
  reborrowValid : ∀ l ∈ σ.loans, ∀ pid, l.parent = some pid →
    ∃ p ∈ σ.loans, p.id = pid ∧ p.kind = .mutActive ∧
      p.place.isPrefix l.place = true ∧ pid ≠ l.id
  noAliasing    : ∀ l1 ∈ σ.loans, ∀ l2 ∈ σ.loans,
    ¬ LoanRelated σ.loans l1.id l2.id →
    KindConflicts l1.kind l2.kind →
    ∀ a : Nat, ¬ (L.ownsAddr l1.place a ∧ L.ownsAddr l2.place a)

/-! #### Conflict Helper Predicates (Prop & Bool) -/

def noMovedConflict (moved : List Place) (p : Place) : Prop :=
  ∀ mp ∈ moved, placesConflict mp p = false

def noLoanId (loans : List ActiveLoan) (id : LoanId) : Prop :=
  ∀ l ∈ loans, l.id ≠ id

def noAnyLoanConflict (loans : List ActiveLoan) (p : Place) : Prop :=
  ∀ l ∈ loans, placesConflict l.place p = false

def noActiveMutConflict (loans : List ActiveLoan) (p : Place) : Prop :=
  ∀ l ∈ loans, l.kind = .mutActive → placesConflict l.place p = false

def noMutOrReservedConflict (loans : List ActiveLoan) (p : Place) : Prop :=
  ∀ l ∈ loans, (l.kind = .mutActive ∨ l.kind = .mutReserved) → placesConflict l.place p = false

/-- Upgrade a reserved two-phase loan to active exclusive mutable access. -/
def activateLoanList (loan : LoanId) (ls : List ActiveLoan) : List ActiveLoan :=
  ls.map fun l => if l.id == loan then { l with kind := .mutActive } else l

/-- Exact concrete dynamic safety precondition `stmtSafe σ s` for every `Stmt`. -/
def stmtSafe (σ : ConcreteState) : Stmt → Prop
  | .Alloc loc =>
      noAnyLoanConflict σ.loans (.base loc)
  | .Assign dst =>
      dst.rootLocal ∈ σ.liveLocals ∧
      noAnyLoanConflict σ.loans dst
  | .Read p =>
      p.rootLocal ∈ σ.liveLocals ∧
      noMovedConflict σ.movedPlaces p ∧
      noActiveMutConflict σ.loans p
  | .Write p =>
      p.rootLocal ∈ σ.liveLocals ∧
      noMovedConflict σ.movedPlaces p ∧
      noAnyLoanConflict σ.loans p
  | .Move src dst =>
      src.rootLocal ∈ σ.liveLocals ∧
      dst.rootLocal ∈ σ.liveLocals ∧
      noMovedConflict σ.movedPlaces src ∧
      noAnyLoanConflict σ.loans src ∧
      noAnyLoanConflict σ.loans dst
  | .BorrowShared loan p =>
      p.rootLocal ∈ σ.liveLocals ∧
      noMovedConflict σ.movedPlaces p ∧
      noLoanId σ.loans loan ∧
      noActiveMutConflict σ.loans p
  | .BorrowMut loan p =>
      p.rootLocal ∈ σ.liveLocals ∧
      noMovedConflict σ.movedPlaces p ∧
      noLoanId σ.loans loan ∧
      noAnyLoanConflict σ.loans p
  | .ReserveTwoPhase loan p =>
      p.rootLocal ∈ σ.liveLocals ∧
      noMovedConflict σ.movedPlaces p ∧
      noLoanId σ.loans loan ∧
      noMutOrReservedConflict σ.loans p
  | .ActivateTwoPhase loan =>
      ∃ l ∈ σ.loans, l.id = loan ∧ l.kind = .mutReserved ∧
        ∀ l' ∈ σ.loans, l'.id ≠ loan → placesConflict l'.place l.place = false
  | .ReborrowMut child parent p =>
      p.rootLocal ∈ σ.liveLocals ∧
      noMovedConflict σ.movedPlaces p ∧
      noLoanId σ.loans child ∧
      (∃ par ∈ σ.loans, par.id = parent ∧ par.kind = .mutActive ∧
        par.place.isPrefix p = true) ∧
      (∀ l ∈ σ.loans, placesConflict l.place p = true →
        l.id = parent ∨ IsAncestor σ.loans l.id parent)
  | .EndLoan loan =>
      ∀ c ∈ σ.loans, c.parent ≠ some loan
  | .Drop loc =>
      loc ∈ σ.liveLocals ∧
      noAnyLoanConflict σ.loans (.base loc)

/-- Concrete state transition for a single statement. -/
def stepStmt (σ : ConcreteState) : Stmt → ConcreteState
  | .Alloc loc =>
      { liveLocals  := loc :: σ.liveLocals
      , movedPlaces := σ.movedPlaces.filter (fun mp => mp.rootLocal != loc)
      , loans       := σ.loans }
  | .Assign dst =>
      { σ with movedPlaces := σ.movedPlaces.filter (fun mp => !dst.isPrefix mp) }
  | .Read _ => σ
  | .Write _ => σ
  | .Move src dst =>
      { σ with movedPlaces := (src :: σ.movedPlaces).filter (fun mp => !dst.isPrefix mp) }
  | .BorrowShared loan p =>
      { σ with loans := ⟨loan, p, .shared, none⟩ :: σ.loans }
  | .BorrowMut loan p =>
      { σ with loans := ⟨loan, p, .mutActive, none⟩ :: σ.loans }
  | .ReserveTwoPhase loan p =>
      { σ with loans := ⟨loan, p, .mutReserved, none⟩ :: σ.loans }
  | .ActivateTwoPhase loan =>
      { σ with loans := activateLoanList loan σ.loans }
  | .ReborrowMut child parent p =>
      { σ with loans := ⟨child, p, .mutActive, some parent⟩ :: σ.loans }
  | .EndLoan loan =>
      { σ with loans := σ.loans.filter (fun l => l.id != loan) }
  | .Drop loc =>
      { liveLocals  := σ.liveLocals.filter (fun x => x != loc)
      , movedPlaces := σ.movedPlaces.filter (fun mp => mp.rootLocal != loc)
      , loans       := σ.loans }

/-- Concrete execution of a basic block's statement list. -/
def runStmts (σ : ConcreteState) (stmts : List Stmt) : ConcreteState :=
  stmts.foldl stepStmt σ

/-- Concrete terminator safety precondition:
    - `Goto` / `Branch` targets are in bounds.
    - `Return (some loan)` returns an active (non-reserved), non-suspended loan whose root
      local is a caller parameter in `cfg.params` (NO dangling return of stack locals!), live,
      and unmoved. -/
def termSafe (cfg : Cfg) (σ : ConcreteState) : Terminator → Prop
  | .Goto t => t < cfg.blocks.length
  | .Branch t1 t2 => t1 < cfg.blocks.length ∧ t2 < cfg.blocks.length
  | .Return none => True
  | .Return (some loan) =>
      (∃ l ∈ σ.loans, l.id = loan ∧ l.kind ≠ .mutReserved ∧
        l.place.rootLocal ∈ cfg.params ∧
        l.place.rootLocal ∈ σ.liveLocals ∧
        noMovedConflict σ.movedPlaces l.place) ∧
      (∀ c ∈ σ.loans, c.parent ≠ some loan)

/-- Every statement in `stmts` is dynamically safe and preserves `LoansConsistent L` at every
    intermediate step under every `ValidLayout`. -/
def StmtsAllSafe : List Stmt → ConcreteState → Prop
  | [], _ => True
  | s :: rest, σ =>
      stmtSafe σ s ∧
      (∀ L : ValidLayout, LoansConsistent L (stepStmt σ s)) ∧
      StmtsAllSafe rest (stepStmt σ s)

/-- `Reachable cfg bid σ` holds iff block `bid` is reachable in concrete state `σ` along
    some finite CFG execution path (arbitrary branch choices and arbitrary loop iterations). -/
inductive Reachable (cfg : Cfg) : BlockId → ConcreteState → Prop where
  | entry :
      Reachable cfg cfg.entry (initConcreteState cfg.params)
  | step {bid : BlockId} {blk : BasicBlock} {σ σ_out : ConcreteState} {succ : BlockId} :
      Reachable cfg bid σ →
      cfg.blocks[bid]? = some blk →
      runStmts σ blk.stmts = σ_out →
      succ ∈ termSuccessors blk.term →
      Reachable cfg succ σ_out

/-- **Full Pure-DTT Memory Safety of a CFG (`CfgMemSafe cfg`)**:
    Along EVERY reachable execution path from `cfg.entry` (including arbitrary branch choices
    and arbitrary loop back-edge traversals):
    1. Every reachable block exists in `cfg.blocks`.
    2. For every `ValidLayout`, `LoansConsistent L σ` holds at block entry (no `&mut` aliasing
       on raw `Nat` addresses, all loans target live unmoved places, valid reborrow stacks).
    3. Every statement satisfies `stmtSafe` (no use-after-move, no mutation while borrowed,
       no read during active `&mut`, no drop-while-borrowed) and preserves `LoansConsistent`
       at every intermediate point.
    4. Every block terminator satisfies `termSafe` (valid CFG edges and no dangling return). -/
def CfgMemSafe (cfg : Cfg) : Prop :=
  ∀ bid σ, Reachable cfg bid σ →
    ∃ blk, cfg.blocks[bid]? = some blk ∧
      (∀ L : ValidLayout, LoansConsistent L σ) ∧
      StmtsAllSafe blk.stmts σ ∧
      termSafe cfg (runStmts σ blk.stmts) blk.term

/-! #### Preservation of `LoansConsistent` by Concrete Safe Steps -/

theorem initConcreteState_consistent (L : ValidLayout) (params : List LocalId) :
    LoansConsistent L (initConcreteState params) where
  uniqueIds _ h := by simp [initConcreteState] at h
  liveTarget _ h := by simp [initConcreteState] at h
  unmovedTarget _ h := by simp [initConcreteState] at h
  reborrowValid _ h := by simp [initConcreteState] at h
  noAliasing _ h := by simp [initConcreteState] at h

/-- Key preservation lemma: every safe statement preserves `LoansConsistent L`. -/
theorem stmtSafe_preserves_consistent (L : ValidLayout) (σ : ConcreteState) (s : Stmt)
    (hcons : LoansConsistent L σ) (hsafe : stmtSafe σ s) :
    LoansConsistent L (stepStmt σ s) := by
  cases s with
  | Alloc loc =>
    refine ⟨hcons.uniqueIds, ?_, ?_, hcons.reborrowValid, hcons.noAliasing⟩
    · intro l hl
      exact List.mem_cons_of_mem loc (hcons.liveTarget l hl)
    · intro l hl mp hmp
      simp [stepStmt, List.mem_filter] at hmp
      exact hcons.unmovedTarget l hl mp hmp.1
  | Assign dst =>
    refine ⟨hcons.uniqueIds, hcons.liveTarget, ?_, hcons.reborrowValid, hcons.noAliasing⟩
    intro l hl mp hmp
    simp [stepStmt, List.mem_filter] at hmp
    exact hcons.unmovedTarget l hl mp hmp.1
  | Read _ => exact hcons
  | Write _ => exact hcons
  | Move src dst =>
    rcases hsafe with ⟨_, _, _, hno_src, _⟩
    refine ⟨hcons.uniqueIds, hcons.liveTarget, ?_, hcons.reborrowValid, hcons.noAliasing⟩
    intro l hl mp hmp
    simp [stepStmt, List.mem_filter] at hmp
    rcases hmp.1 with rfl | hmp_old
    · rw [placesConflict_symm]; exact hno_src l hl
    · exact hcons.unmovedTarget l hl mp hmp_old
  | BorrowShared loan p =>
    rcases hsafe with ⟨hlive, hunm, hfresh, hnomut⟩
    let nl : ActiveLoan := ⟨loan, p, .shared, none⟩
    have hsub : ∀ x, x ∈ σ.loans → x ∈ nl :: σ.loans := fun _ hx => List.mem_cons_of_mem nl hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l1 h1 l2 h2 hid
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact False.elim (hfresh l2 h2' hid.symm)
      · exact False.elim (hfresh l1 h1' hid)
      · exact hcons.uniqueIds l1 h1' l2 h2' hid
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact hlive
      · exact hcons.liveTarget l hl'
    · intro l hl mp hmp
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact hunm mp hmp
      · exact hcons.unmovedTarget l hl' mp hmp
    · intro l hl pid hpar
      rcases List.mem_cons.mp hl with rfl | hl'
      · cases hpar
      · rcases hcons.reborrowValid l hl' pid hpar with ⟨par, hpmem, rest⟩
        exact ⟨par, List.mem_cons_of_mem nl hpmem, rest⟩
    · intro l1 h1 l2 h2 hnotrel hkind a
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · exact False.elim (hnotrel (Or.inl rfl))
      · cases hk : l2.kind with
        | shared => simp [KindConflicts, hk] at hkind
        | mutReserved => simp [KindConflicts, hk] at hkind
        | mutActive =>
          have hdisj := hnomut l2 h2' hk
          rw [placesConflict_symm] at hdisj
          exact placesDisjoint_sound L p l2.place hdisj a
      · cases hk : l1.kind with
        | shared => simp [KindConflicts, hk] at hkind
        | mutReserved => simp [KindConflicts, hk] at hkind
        | mutActive =>
          have hdisj := hnomut l1 h1' hk
          exact placesDisjoint_sound L l1.place p hdisj a
      · have hnotrel' : ¬ LoanRelated σ.loans l1.id l2.id := by
          intro hr
          apply hnotrel
          rcases hr with heq | hanc1 | hanc2
          · exact Or.inl heq
          · exact Or.inr (Or.inl (IsAncestor.mono hsub hanc1))
          · exact Or.inr (Or.inr (IsAncestor.mono hsub hanc2))
        exact hcons.noAliasing l1 h1' l2 h2' hnotrel' hkind a
  | BorrowMut loan p =>
    rcases hsafe with ⟨hlive, hunm, hfresh, hnoany⟩
    let nl : ActiveLoan := ⟨loan, p, .mutActive, none⟩
    have hsub : ∀ x, x ∈ σ.loans → x ∈ nl :: σ.loans := fun _ hx => List.mem_cons_of_mem nl hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l1 h1 l2 h2 hid
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact False.elim (hfresh l2 h2' hid.symm)
      · exact False.elim (hfresh l1 h1' hid)
      · exact hcons.uniqueIds l1 h1' l2 h2' hid
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact hlive
      · exact hcons.liveTarget l hl'
    · intro l hl mp hmp
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact hunm mp hmp
      · exact hcons.unmovedTarget l hl' mp hmp
    · intro l hl pid hpar
      rcases List.mem_cons.mp hl with rfl | hl'
      · cases hpar
      · rcases hcons.reborrowValid l hl' pid hpar with ⟨par, hpmem, rest⟩
        exact ⟨par, List.mem_cons_of_mem nl hpmem, rest⟩
    · intro l1 h1 l2 h2 hnotrel hkind a
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · exact False.elim (hnotrel (Or.inl rfl))
      · have hdisj := hnoany l2 h2'
        rw [placesConflict_symm] at hdisj
        exact placesDisjoint_sound L p l2.place hdisj a
      · have hdisj := hnoany l1 h1'
        exact placesDisjoint_sound L l1.place p hdisj a
      · have hnotrel' : ¬ LoanRelated σ.loans l1.id l2.id := by
          intro hr
          apply hnotrel
          rcases hr with heq | hanc1 | hanc2
          · exact Or.inl heq
          · exact Or.inr (Or.inl (IsAncestor.mono hsub hanc1))
          · exact Or.inr (Or.inr (IsAncestor.mono hsub hanc2))
        exact hcons.noAliasing l1 h1' l2 h2' hnotrel' hkind a
  | ReserveTwoPhase loan p =>
    rcases hsafe with ⟨hlive, hunm, hfresh, hnomr⟩
    let nl : ActiveLoan := ⟨loan, p, .mutReserved, none⟩
    have hsub : ∀ x, x ∈ σ.loans → x ∈ nl :: σ.loans := fun _ hx => List.mem_cons_of_mem nl hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l1 h1 l2 h2 hid
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact False.elim (hfresh l2 h2' hid.symm)
      · exact False.elim (hfresh l1 h1' hid)
      · exact hcons.uniqueIds l1 h1' l2 h2' hid
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact hlive
      · exact hcons.liveTarget l hl'
    · intro l hl mp hmp
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact hunm mp hmp
      · exact hcons.unmovedTarget l hl' mp hmp
    · intro l hl pid hpar
      rcases List.mem_cons.mp hl with rfl | hl'
      · cases hpar
      · rcases hcons.reborrowValid l hl' pid hpar with ⟨par, hpmem, rest⟩
        exact ⟨par, List.mem_cons_of_mem nl hpmem, rest⟩
    · intro l1 h1 l2 h2 hnotrel hkind a
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · exact False.elim (hnotrel (Or.inl rfl))
      · cases hk : l2.kind with
        | shared => simp [KindConflicts, hk] at hkind
        | mutReserved =>
          have hdisj := hnomr l2 h2' (Or.inr hk)
          rw [placesConflict_symm] at hdisj
          exact placesDisjoint_sound L p l2.place hdisj a
        | mutActive =>
          have hdisj := hnomr l2 h2' (Or.inl hk)
          rw [placesConflict_symm] at hdisj
          exact placesDisjoint_sound L p l2.place hdisj a
      · cases hk : l1.kind with
        | shared => simp [KindConflicts, hk] at hkind
        | mutReserved =>
          have hdisj := hnomr l1 h1' (Or.inr hk)
          exact placesDisjoint_sound L l1.place p hdisj a
        | mutActive =>
          have hdisj := hnomr l1 h1' (Or.inl hk)
          exact placesDisjoint_sound L l1.place p hdisj a
      · have hnotrel' : ¬ LoanRelated σ.loans l1.id l2.id := by
          intro hr
          apply hnotrel
          rcases hr with heq | hanc1 | hanc2
          · exact Or.inl heq
          · exact Or.inr (Or.inl (IsAncestor.mono hsub hanc1))
          · exact Or.inr (Or.inr (IsAncestor.mono hsub hanc2))
        exact hcons.noAliasing l1 h1' l2 h2' hnotrel' hkind a
  | ActivateTwoPhase loan =>
    rcases hsafe with ⟨l0, hl0_mem, hl0_id, hl0_kind, hdisj_all⟩
    let f : ActiveLoan → ActiveLoan :=
      fun l => if l.id == loan then { l with kind := .mutActive } else l
    have hfid : ∀ l, (f l).id = l.id := by
      intro l; dsimp [f]; split <;> rfl
    have hfpar : ∀ l, (f l).parent = l.parent := by
      intro l; dsimp [f]; split <;> rfl
    have hfplace : ∀ l, (f l).place = l.place := by
      intro l; dsimp [f]; split <;> rfl
    have hanc_iff : ∀ a b, IsAncestor (σ.loans.map f) a b ↔ IsAncestor σ.loans a b :=
      fun _ _ => IsAncestor.map_kind_iff f hfid hfpar
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l1 h1 l2 h2 hid
      rcases List.mem_map.mp h1 with ⟨a1, ha1, rfl⟩
      rcases List.mem_map.mp h2 with ⟨a2, ha2, rfl⟩
      rw [hfid, hfid] at hid
      rw [hcons.uniqueIds a1 ha1 a2 ha2 hid]
    · intro l hl
      rcases List.mem_map.mp hl with ⟨a0, ha0, rfl⟩
      rw [hfplace]
      exact hcons.liveTarget a0 ha0
    · intro l hl mp hmp
      rcases List.mem_map.mp hl with ⟨a0, ha0, rfl⟩
      rw [hfplace]
      exact hcons.unmovedTarget a0 ha0 mp hmp
    · intro l hl pid hpar
      rcases List.mem_map.mp hl with ⟨a0, ha0, rfl⟩
      rw [hfpar] at hpar
      rcases hcons.reborrowValid a0 ha0 pid hpar with ⟨par, hpmem, hpid, hpkind, hppre, hpne⟩
      refine ⟨f par, List.mem_map_of_mem hpmem, ?_, ?_, ?_, ?_⟩
      · rw [hfid]; exact hpid
      · dsimp [f]; split
        · rfl
        · exact hpkind
      · rw [hfplace, hfplace]; exact hppre
      · rw [hfid]; exact hpne
    · intro l1 h1 l2 h2 hnotrel hkind a
      rcases List.mem_map.mp h1 with ⟨a1, ha1, rfl⟩
      rcases List.mem_map.mp h2 with ⟨a2, ha2, rfl⟩
      rw [hfplace, hfplace]
      by_cases h1eq : a1.id = loan
      · by_cases h2eq : a2.id = loan
        · apply False.elim
          apply hnotrel
          left
          rw [hfid, hfid, h1eq, h2eq]
        · have ha1_eq : a1 = l0 := hcons.uniqueIds a1 ha1 l0 hl0_mem (h1eq.trans hl0_id.symm)
          subst ha1_eq
          have hdisj := hdisj_all a2 ha2 h2eq
          rw [placesConflict_symm] at hdisj
          exact placesDisjoint_sound L a1.place a2.place hdisj a
      · by_cases h2eq : a2.id = loan
        · have ha2_eq : a2 = l0 := hcons.uniqueIds a2 ha2 l0 hl0_mem (h2eq.trans hl0_id.symm)
          subst ha2_eq
          have hdisj := hdisj_all a1 ha1 h1eq
          exact placesDisjoint_sound L a1.place a2.place hdisj a
        · simp only [h1eq, h2eq, beq_iff_eq, ↓reduceIte] at hkind
          have hnotrel' : ¬ LoanRelated σ.loans a1.id a2.id := by
            intro hr
            apply hnotrel
            rw [hfid, hfid]
            rcases hr with heq | hanc1 | hanc2
            · exact Or.inl heq
            · exact Or.inr (Or.inl ((hanc_iff _ _).mpr hanc1))
            · exact Or.inr (Or.inr ((hanc_iff _ _).mpr hanc2))
          exact hcons.noAliasing a1 ha1 a2 ha2 hnotrel' hkind a
  | ReborrowMut child parent p =>
    rcases hsafe with ⟨hlive, hunm, hfresh, ⟨par, hpmem, hpid, hpkind, hppre⟩, hconf⟩
    let nl : ActiveLoan := ⟨child, p, .mutActive, some parent⟩
    have hsub : ∀ x, x ∈ σ.loans → x ∈ nl :: σ.loans := fun _ hx => List.mem_cons_of_mem nl hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l1 h1 l2 h2 hid
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · rfl
      · exact False.elim (hfresh l2 h2' hid.symm)
      · exact False.elim (hfresh l1 h1' hid)
      · exact hcons.uniqueIds l1 h1' l2 h2' hid
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact hlive
      · exact hcons.liveTarget l hl'
    · intro l hl mp hmp
      rcases List.mem_cons.mp hl with rfl | hl'
      · exact hunm mp hmp
      · exact hcons.unmovedTarget l hl' mp hmp
    · intro l hl pid hpar
      rcases List.mem_cons.mp hl with rfl | hl'
      · injection hpar with hpeq
        subst hpeq
        refine ⟨par, List.mem_cons_of_mem nl hpmem, hpid, hpkind, hppre, ?_⟩
        intro hpc
        exact hfresh par hpmem (hpid.trans hpc)
      · rcases hcons.reborrowValid l hl' pid hpar with ⟨par', hp'mem, rest⟩
        exact ⟨par', List.mem_cons_of_mem nl hp'mem, rest⟩
    · intro l1 h1 l2 h2 hnotrel hkind a
      rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
      · exact False.elim (hnotrel (Or.inl rfl))
      · have hdisj : placesConflict l2.place p = false := by
          cases hc : placesConflict l2.place p with
          | false => rfl
          | true =>
            exfalso
            apply hnotrel
            right; right
            rcases hconf l2 h2' hc with heq | hanc
            · rw [heq]
              exact IsAncestor.direct (List.mem_cons_self ..) parent rfl
            · exact IsAncestor.step (List.mem_cons_self ..) rfl (IsAncestor.mono hsub hanc)
        rw [placesConflict_symm] at hdisj
        exact placesDisjoint_sound L p l2.place hdisj a
      · have hdisj : placesConflict l1.place p = false := by
          cases hc : placesConflict l1.place p with
          | false => rfl
          | true =>
            exfalso
            apply hnotrel
            right; left
            rcases hconf l1 h1' hc with heq | hanc
            · rw [heq]
              exact IsAncestor.direct (List.mem_cons_self ..) parent rfl
            · exact IsAncestor.step (List.mem_cons_self ..) rfl (IsAncestor.mono hsub hanc)
        exact placesDisjoint_sound L l1.place p hdisj a
      · have hnotrel' : ¬ LoanRelated σ.loans l1.id l2.id := by
          intro hr
          apply hnotrel
          rcases hr with heq | hanc1 | hanc2
          · exact Or.inl heq
          · exact Or.inr (Or.inl (IsAncestor.mono hsub hanc1))
          · exact Or.inr (Or.inr (IsAncestor.mono hsub hanc2))
        exact hcons.noAliasing l1 h1' l2 h2' hnotrel' hkind a
  | EndLoan loan =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro l1 h1 l2 h2 hid
      simp [stepStmt, List.mem_filter] at h1 h2
      exact hcons.uniqueIds l1 h1.1 l2 h2.1 hid
    · intro l hl
      simp [stepStmt, List.mem_filter] at hl
      exact hcons.liveTarget l hl.1
    · intro l hl mp hmp
      simp [stepStmt, List.mem_filter] at hl
      exact hcons.unmovedTarget l hl.1 mp hmp
    · intro l hl pid hpar
      simp [stepStmt, List.mem_filter] at hl
      rcases hcons.reborrowValid l hl.1 pid hpar with ⟨par, hpmem, hpid, rest⟩
      have hpid_ne : pid ≠ loan := by
        intro heq; subst heq; exact hsafe l hl.1 hpar
      refine ⟨par, ?_, hpid, rest⟩
      simp [stepStmt, List.mem_filter, hpmem, hpid, hpid_ne]
    · intro l1 h1 l2 h2 hnotrel hkind a
      simp [stepStmt, List.mem_filter] at h1 h2
      have hnotrel' : ¬ LoanRelated σ.loans l1.id l2.id := by
        intro hr
        apply hnotrel
        rcases hr with heq | hanc1 | hanc2
        · exact Or.inl heq
        · exact Or.inr (Or.inl (IsAncestor.filter_preserved hsafe hanc1 h1.2 h2.2))
        · exact Or.inr (Or.inr (IsAncestor.filter_preserved hsafe hanc2 h2.2 h1.2))
      exact hcons.noAliasing l1 h1.1 l2 h2.1 hnotrel' hkind a
  | Drop loc =>
    rcases hsafe with ⟨_, hnoany⟩
    refine ⟨hcons.uniqueIds, ?_, ?_, hcons.reborrowValid, hcons.noAliasing⟩
    · intro l hl
      have hlive := hcons.liveTarget l hl
      have hne : l.place.rootLocal ≠ loc := by
        intro heq
        have hpre : (Place.base loc).isPrefix l.place = true := by
          rw [← heq]; exact Place.rootLocal_isPrefix l.place
        have hconf := placesConflict_of_isPrefix_right hpre
        have hdisj := hnoany l hl
        rw [hconf] at hdisj
        cases hdisj
      simp [stepStmt, List.mem_filter, hlive, hne]
    · intro l hl mp hmp
      simp [stepStmt, List.mem_filter] at hmp
      exact hcons.unmovedTarget l hl mp hmp.1

/-! ### Section 3: Abstract Domain, Transfer Functions & RPO Dataflow Fixpoint Checker -/

/-- Abstract NLL/Polonius dataflow state combining sound under- and over-approximations:
    - `mustLive`  (MUST, intersected at CFG joins): locals guaranteed allocated & not dropped.
    - `mayMoved`  (MAY, unioned at CFG joins): places that may have been moved out.
    - `mayLoans`  (MAY, unioned at CFG joins): loans that may currently be active/reserved.
    - `mustLoans` (MUST, intersected at CFG joins): loans guaranteed active/reserved. -/
structure AbsState where
  mustLive  : List LocalId
  mayMoved  : List Place
  mayLoans  : List ActiveLoan
  mustLoans : List ActiveLoan
  deriving DecidableEq, Repr

/-- Initial abstract state at function entry. -/
def initAbsState (params : List LocalId) : AbsState :=
  { mustLive := params, mayMoved := [], mayLoans := [], mustLoans := [] }

/-- Deduplicating list union. -/
def listUnion [DecidableEq α] (xs ys : List α) : List α :=
  ys.foldl (fun acc y => if acc.contains y then acc else y :: acc) xs

/-- Deduplicating list intersection. -/
def listInter [DecidableEq α] (xs ys : List α) : List α :=
  xs.filter (fun x => ys.contains x)

/-- Executable subset test (`xs ⊆ ys`). -/
def listSubset [DecidableEq α] (xs ys : List α) : Bool :=
  xs.all (fun x => ys.contains x)

theorem listSubset_sound [DecidableEq α] {xs ys : List α}
    (h : listSubset xs ys = true) : ∀ x ∈ xs, x ∈ ys := by
  intro x hx
  simp only [listSubset, List.all_eq_true, List.contains_iff_mem] at h
  exact h x hx

/-- Lattice join `a ⊔ b` at CFG merge points (intersects MUST sets, unions MAY sets). -/
def joinAbs (a b : AbsState) : AbsState :=
  { mustLive  := listInter a.mustLive b.mustLive
  , mayMoved  := listUnion a.mayMoved b.mayMoved
  , mayLoans  := listUnion a.mayLoans b.mayLoans
  , mustLoans := listInter a.mustLoans b.mustLoans }

/-- Executable lattice order check `a ⊑ b` (`b` soundly over-approximates `a`). -/
def AbsLeBool (a b : AbsState) : Bool :=
  listSubset b.mustLive a.mustLive &&
  listSubset a.mayMoved b.mayMoved &&
  listSubset a.mayLoans b.mayLoans &&
  listSubset b.mustLoans a.mustLoans

/-- Propositional lattice order `a ⊑ b`. -/
structure AbsLe (a b : AbsState) : Prop where
  mustLive_sub  : ∀ x ∈ b.mustLive, x ∈ a.mustLive
  mayMoved_sub  : ∀ p ∈ a.mayMoved, p ∈ b.mayMoved
  mayLoans_sub  : ∀ l ∈ a.mayLoans, l ∈ b.mayLoans
  mustLoans_sub : ∀ l ∈ b.mustLoans, l ∈ a.mustLoans

theorem AbsLeBool_sound {a b : AbsState} (h : AbsLeBool a b = true) : AbsLe a b := by
  simp only [AbsLeBool, Bool.and_eq_true] at h
  exact ⟨listSubset_sound h.1.1.1, listSubset_sound h.1.1.2,
         listSubset_sound h.1.2, listSubset_sound h.2⟩

/-- Galois concretization relation: concrete state `σ` is soundly represented by abstract state `a`. -/
structure Concretizes (σ : ConcreteState) (a : AbsState) : Prop where
  live_ok      : ∀ x ∈ a.mustLive, x ∈ σ.liveLocals
  moved_ok     : ∀ p ∈ σ.movedPlaces, p ∈ a.mayMoved
  mayLoans_ok  : ∀ l ∈ σ.loans, l ∈ a.mayLoans
  mustLoans_ok : ∀ l ∈ a.mustLoans, l ∈ σ.loans

theorem Concretizes.mono {σ : ConcreteState} {a b : AbsState}
    (hc : Concretizes σ a) (hle : AbsLe a b) : Concretizes σ b where
  live_ok x hx      := hc.live_ok x (hle.mustLive_sub x hx)
  moved_ok p hp     := hle.mayMoved_sub p (hc.moved_ok p hp)
  mayLoans_ok l hl  := hle.mayLoans_sub l (hc.mayLoans_ok l hl)
  mustLoans_ok l hl := hc.mustLoans_ok l (hle.mustLoans_sub l hl)

theorem initConcretizes (params : List LocalId) :
    Concretizes (initConcreteState params) (initAbsState params) where
  live_ok _ hx      := hx
  moved_ok _ hp     := hp
  mayLoans_ok _ hl  := hl
  mustLoans_ok _ hl := hl

/-! #### Executable Abstract Transfer Functions -/

def noMovedConflictBool (moved : List Place) (p : Place) : Bool :=
  moved.all (fun mp => !placesConflict mp p)

def noLoanIdBool (loans : List ActiveLoan) (id : LoanId) : Bool :=
  loans.all (fun l => l.id != id)

def noAnyLoanConflictBool (loans : List ActiveLoan) (p : Place) : Bool :=
  loans.all (fun l => !placesConflict l.place p)

def noActiveMutConflictBool (loans : List ActiveLoan) (p : Place) : Bool :=
  loans.all (fun l => l.kind != .mutActive || !placesConflict l.place p)

def noMutOrReservedConflictBool (loans : List ActiveLoan) (p : Place) : Bool :=
  loans.all (fun l => l.kind == .shared || !placesConflict l.place p)

/-- Executable abstract transfer function for a single statement. Returns `none` on any
    potential borrow/move/drop/aliasing/reborrow violation. -/
def checkStmtAbs (st : AbsState) : Stmt → Option AbsState
  | .Alloc loc =>
    if noAnyLoanConflictBool st.mayLoans (.base loc) then
      some { mustLive  := if st.mustLive.contains loc then st.mustLive else loc :: st.mustLive
           , mayMoved  := st.mayMoved.filter (fun mp => mp.rootLocal != loc)
           , mayLoans  := st.mayLoans
           , mustLoans := st.mustLoans }
    else none
  | .Assign dst =>
    if st.mustLive.contains dst.rootLocal &&
       noAnyLoanConflictBool st.mayLoans dst then
      some { st with mayMoved := st.mayMoved.filter (fun mp => !dst.isPrefix mp) }
    else none
  | .Read p =>
    if st.mustLive.contains p.rootLocal &&
       noMovedConflictBool st.mayMoved p &&
       noActiveMutConflictBool st.mayLoans p then
      some st
    else none
  | .Write p =>
    if st.mustLive.contains p.rootLocal &&
       noMovedConflictBool st.mayMoved p &&
       noAnyLoanConflictBool st.mayLoans p then
      some st
    else none
  | .Move src dst =>
    if st.mustLive.contains src.rootLocal &&
       st.mustLive.contains dst.rootLocal &&
       noMovedConflictBool st.mayMoved src &&
       noAnyLoanConflictBool st.mayLoans src &&
       noAnyLoanConflictBool st.mayLoans dst then
      some { st with mayMoved := (src :: st.mayMoved).filter (fun mp => !dst.isPrefix mp) }
    else none
  | .BorrowShared loan p =>
    if st.mustLive.contains p.rootLocal &&
       noMovedConflictBool st.mayMoved p &&
       noLoanIdBool st.mayLoans loan &&
       noActiveMutConflictBool st.mayLoans p then
      let nl : ActiveLoan := ⟨loan, p, .shared, none⟩
      some { st with mayLoans := nl :: st.mayLoans, mustLoans := nl :: st.mustLoans }
    else none
  | .BorrowMut loan p =>
    if st.mustLive.contains p.rootLocal &&
       noMovedConflictBool st.mayMoved p &&
       noLoanIdBool st.mayLoans loan &&
       noAnyLoanConflictBool st.mayLoans p then
      let nl : ActiveLoan := ⟨loan, p, .mutActive, none⟩
      some { st with mayLoans := nl :: st.mayLoans, mustLoans := nl :: st.mustLoans }
    else none
  | .ReserveTwoPhase loan p =>
    if st.mustLive.contains p.rootLocal &&
       noMovedConflictBool st.mayMoved p &&
       noLoanIdBool st.mayLoans loan &&
       noMutOrReservedConflictBool st.mayLoans p then
      let nl : ActiveLoan := ⟨loan, p, .mutReserved, none⟩
      some { st with mayLoans := nl :: st.mayLoans, mustLoans := nl :: st.mustLoans }
    else none
  | .ActivateTwoPhase loan =>
    match st.mustLoans.find? (fun l => l.id == loan && l.kind == .mutReserved) with
    | none => none
    | some l =>
      if st.mayLoans.all (fun l' => l'.id == loan || !placesConflict l'.place l.place) then
        some { st with
               mayLoans  := activateLoanList loan st.mayLoans
             , mustLoans := activateLoanList loan st.mustLoans }
      else none
  | .ReborrowMut child parent p =>
    if st.mustLive.contains p.rootLocal &&
       noMovedConflictBool st.mayMoved p &&
       noLoanIdBool st.mayLoans child &&
       st.mustLoans.any (fun par =>
         par.id == parent && par.kind == .mutActive && par.place.isPrefix p) &&
       st.mayLoans.all (fun l =>
         !placesConflict l.place p ||
         l.id == parent ||
         isAncestorBool st.mustLoans.length st.mustLoans l.id parent) then
      let nl : ActiveLoan := ⟨child, p, .mutActive, some parent⟩
      some { st with mayLoans := nl :: st.mayLoans, mustLoans := nl :: st.mustLoans }
    else none
  | .EndLoan loan =>
    if st.mayLoans.all (fun c => c.parent != some loan) then
      some { st with
             mayLoans  := st.mayLoans.filter (fun l => l.id != loan)
           , mustLoans := st.mustLoans.filter (fun l => l.id != loan) }
    else none
  | .Drop loc =>
    if st.mustLive.contains loc &&
       noAnyLoanConflictBool st.mayLoans (.base loc) then
      some { mustLive  := st.mustLive.filter (fun x => x != loc)
           , mayMoved  := st.mayMoved.filter (fun mp => mp.rootLocal != loc)
           , mayLoans  := st.mayLoans
           , mustLoans := st.mustLoans }
    else none

/-- Execute abstract transfer across all statements in a basic block. -/
def checkAndStepBlock (st : AbsState) : List Stmt → Option AbsState
  | [] => some st
  | s :: rest =>
    match checkStmtAbs st s with
    | none => none
    | some st' => checkAndStepBlock st' rest

/-- Executable abstract terminator check (bounds + non-dangling return). -/
def checkTerminator (cfg : Cfg) (st : AbsState) : Terminator → Bool
  | .Goto t => decide (t < cfg.blocks.length)
  | .Branch t1 t2 => decide (t1 < cfg.blocks.length) && decide (t2 < cfg.blocks.length)
  | .Return none => true
  | .Return (some loan) =>
    st.mustLoans.any (fun l =>
      l.id == loan &&
      l.kind != .mutReserved &&
      cfg.params.contains l.place.rootLocal &&
      st.mustLive.contains l.place.rootLocal &&
      noMovedConflictBool st.mayMoved l.place) &&
    st.mayLoans.all (fun c => c.parent != some loan)

/-! #### Soundness of Abstract Transfer Functions -/

private theorem noMovedConflictBool_sound {moved : List Place} {p : Place}
    (h : noMovedConflictBool moved p = true) : noMovedConflict moved p := by
  intro mp hmp
  simp only [noMovedConflictBool, List.all_eq_true, Bool.not_eq_true'] at h
  exact h mp hmp

private theorem noLoanIdBool_sound {loans : List ActiveLoan} {id : LoanId}
    (h : noLoanIdBool loans id = true) : noLoanId loans id := by
  intro l hl
  simp only [noLoanIdBool, List.all_eq_true, bne_iff_ne] at h
  exact h l hl

private theorem noAnyLoanConflictBool_sound {loans : List ActiveLoan} {p : Place}
    (h : noAnyLoanConflictBool loans p = true) : noAnyLoanConflict loans p := by
  intro l hl
  simp only [noAnyLoanConflictBool, List.all_eq_true, Bool.not_eq_true'] at h
  exact h l hl

private theorem noActiveMutConflictBool_sound {loans : List ActiveLoan} {p : Place}
    (h : noActiveMutConflictBool loans p = true) : noActiveMutConflict loans p := by
  intro l hl hkind
  simp only [noActiveMutConflictBool, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    Bool.not_eq_true'] at h
  rcases h l hl with hne | hdisj
  · exact False.elim (hne hkind)
  · exact hdisj

private theorem noMutOrReservedConflictBool_sound {loans : List ActiveLoan} {p : Place}
    (h : noMutOrReservedConflictBool loans p = true) : noMutOrReservedConflict loans p := by
  intro l hl hkind
  simp only [noMutOrReservedConflictBool, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  rcases h l hl with hsh | hdisj
  · rcases hkind with hm | hr
    · rw [hsh] at hm; cases hm
    · rw [hsh] at hr; cases hr
  · exact hdisj

/-- Every successful abstract statement transfer guarantees concrete safety AND preserves
    the Galois concretization relation `Concretizes`. -/
theorem checkStmtAbs_sound (σ : ConcreteState) (st st' : AbsState) (s : Stmt)
    (hc : Concretizes σ st) (hchk : checkStmtAbs st s = some st') :
    stmtSafe σ s ∧ Concretizes (stepStmt σ s) st' := by
  cases s with
  | Alloc loc =>
    simp only [checkStmtAbs] at hchk
    split at hchk
    · rename_i hcond
      injection hchk with hst'; subst hst'
      have hno := noAnyLoanConflictBool_sound hcond
      constructor
      · intro l hl; exact hno l (hc.mayLoans_ok l hl)
      · refine ⟨?_, ?_, hc.mayLoans_ok, hc.mustLoans_ok⟩
        · intro x hx
          split at hx
          · exact List.mem_cons_of_mem loc (hc.live_ok x hx)
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem loc (hc.live_ok x hx')
        · intro mp hmp
          simp only [stepStmt, List.mem_filter] at hmp ⊢
          exact ⟨hc.moved_ok mp hmp.1, hmp.2⟩
    · cases hchk
  | Assign dst =>
    simp only [checkStmtAbs] at hchk
    split at hchk
    · rename_i hcond
      injection hchk with hst'; subst hst'
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
      have hno := noAnyLoanConflictBool_sound hcond.2
      constructor
      · exact ⟨hc.live_ok _ hcond.1, fun l hl => hno l (hc.mayLoans_ok l hl)⟩
      · refine ⟨hc.live_ok, ?_, hc.mayLoans_ok, hc.mustLoans_ok⟩
        intro mp hmp
        simp only [stepStmt, List.mem_filter] at hmp ⊢
        exact ⟨hc.moved_ok mp hmp.1, hmp.2⟩
    · cases hchk
  | Read p =>
    simp only [checkStmtAbs] at hchk
    split at hchk
    · rename_i hcond
      injection hchk with hst'; subst hst'
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
      have hunm := noMovedConflictBool_sound hcond.1.2
      have hnomut := noActiveMutConflictBool_sound hcond.2
      exact ⟨⟨hc.live_ok _ hcond.1.1,
              fun mp hmp => hunm mp (hc.moved_ok mp hmp),
              fun l hl hk => hnomut l (hc.mayLoans_ok l hl) hk⟩, hc⟩
    · cases hchk
  | Write p =>
    simp only [checkStmtAbs] at hchk
    split at hchk
    · rename_i hcond
      injection hchk with hst'; subst hst'
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
      have hunm := noMovedConflictBool_sound hcond.1.2
      have hnoany := noAnyLoanConflictBool_sound hcond.2
      exact ⟨⟨hc.live_ok _ hcond.1.1,
              fun mp hmp => hunm mp (hc.moved_ok mp hmp),
              fun l hl => hnoany l (hc.mayLoans_ok l hl)⟩, hc⟩
    · cases hchk
  | Move src dst =>
    simp only [checkStmtAbs] at hchk
    split at hchk
    · rename_i hcond
      injection hchk with hst'; subst hst'
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
      have hunm := noMovedConflictBool_sound hcond.1.1.2
      have hno_src := noAnyLoanConflictBool_sound hcond.1.2
      have hno_dst := noAnyLoanConflictBool_sound hcond.2
      constructor
      · exact ⟨hc.live_ok _ hcond.1.1.1.1,
               hc.live_ok _ hcond.1.1.1.2,
               fun mp hmp => hunm mp (hc.moved_ok mp hmp),
               fun l hl => hno_src l (hc.mayLoans_ok l hl),
               fun l hl => hno_dst l (hc.mayLoans_ok l hl)⟩
      · refine ⟨hc.live_ok, ?_, hc.mayLoans_ok, hc.mustLoans_ok⟩
        intro mp hmp
        simp only [stepStmt, List.mem_filter, List.mem_cons] at hmp ⊢
        rcases hmp.1 with rfl | hmp'
        · exact ⟨Or.inl rfl, hmp.2⟩
        · exact ⟨Or.inr (hc.moved_ok mp hmp'), hmp.2⟩
    · cases hchk
  | BorrowShared loan p =>
    simp only [checkStmtAbs] at hchk
    split at hchk
    · rename_i hcond
      injection hchk with hst'; subst hst'
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
      have hunm := noMovedConflictBool_sound hcond.1.1.2
      have hfresh := noLoanIdBool_sound hcond.1.2
      have hnomut := noActiveMutConflictBool_sound hcond.2
      constructor
      · exact ⟨hc.live_ok _ hcond.1.1.1,
               fun mp hmp => hunm mp (hc.moved_ok mp hmp),
               fun l hl => hfresh l (hc.mayLoans_ok l hl),
               fun l hl hk => hnomut l (hc.mayLoans_ok l hl) hk⟩
      · refine ⟨hc.live_ok, hc.moved_ok, ?_, ?_⟩
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hc.mayLoans_ok l hl')
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hc.mustLoans_ok l hl')
    · cases hchk
  | BorrowMut loan p =>
    simp only [checkStmtAbs] at hchk
    split at hchk
    · rename_i hcond
      injection hchk with hst'; subst hst'
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
      have hunm := noMovedConflictBool_sound hcond.1.1.2
      have hfresh := noLoanIdBool_sound hcond.1.2
      have hnoany := noAnyLoanConflictBool_sound hcond.2
      constructor
      · exact ⟨hc.live_ok _ hcond.1.1.1,
               fun mp hmp => hunm mp (hc.moved_ok mp hmp),
               fun l hl => hfresh l (hc.mayLoans_ok l hl),
               fun l hl => hnoany l (hc.mayLoans_ok l hl)⟩
      · refine ⟨hc.live_ok, hc.moved_ok, ?_, ?_⟩
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hc.mayLoans_ok l hl')
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hc.mustLoans_ok l hl')
    · cases hchk
  | ReserveTwoPhase loan p =>
    simp only [checkStmtAbs] at hchk
    split at hchk
    · rename_i hcond
      injection hchk with hst'; subst hst'
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
      have hunm := noMovedConflictBool_sound hcond.1.1.2
      have hfresh := noLoanIdBool_sound hcond.1.2
      have hnomr := noMutOrReservedConflictBool_sound hcond.2
      constructor
      · exact ⟨hc.live_ok _ hcond.1.1.1,
               fun mp hmp => hunm mp (hc.moved_ok mp hmp),
               fun l hl => hfresh l (hc.mayLoans_ok l hl),
               fun l hl hk => hnomr l (hc.mayLoans_ok l hl) hk⟩
      · refine ⟨hc.live_ok, hc.moved_ok, ?_, ?_⟩
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hc.mayLoans_ok l hl')
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hc.mustLoans_ok l hl')
    · cases hchk
  | ActivateTwoPhase loan =>
    simp only [checkStmtAbs] at hchk
    cases hfind : st.mustLoans.find? (fun l => l.id == loan && l.kind == .mutReserved) with
    | none => simp [hfind] at hchk
    | some l =>
      simp only [hfind] at hchk
      split at hchk
      · rename_i hall
        injection hchk with hst'; subst hst'
        have hl_mem : l ∈ st.mustLoans := List.mem_of_find?_eq_some hfind
        have hl_pred := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hl_pred
        simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hall
        constructor
        · refine ⟨l, hc.mustLoans_ok l hl_mem, hl_pred.1, hl_pred.2, ?_⟩
          intro l' hl' hne
          rcases hall l' (hc.mayLoans_ok l' hl') with heq | hdisj
          · exact False.elim (hne heq)
          · exact hdisj
        · refine ⟨hc.live_ok, hc.moved_ok, ?_, ?_⟩
          · intro x hx
            rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
            exact List.mem_map_of_mem (hc.mayLoans_ok x0 hx0)
          · intro x hx
            rcases List.mem_map.mp hx with ⟨x0, hx0, rfl⟩
            exact List.mem_map_of_mem (hc.mustLoans_ok x0 hx0)
      · cases hchk
  | ReborrowMut child parent p =>
    simp only [checkStmtAbs] at hchk
    split at hchk
    · rename_i hcond
      injection hchk with hst'; subst hst'
      simp only [Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
      have hlive := hc.live_ok _ hcond.1.1.1.1
      have hunm := noMovedConflictBool_sound hcond.1.1.1.2
      have hfresh := noLoanIdBool_sound hcond.1.1.2
      rcases hcond.1.2 with ⟨par, hpmem, ⟨hpid, hpkind⟩, hppre⟩
      have hall := hcond.2
      constructor
      · refine ⟨hlive, fun mp hmp => hunm mp (hc.moved_ok mp hmp),
                fun l hl => hfresh l (hc.mayLoans_ok l hl),
                ⟨par, hc.mustLoans_ok par hpmem, hpid, hpkind, hppre⟩, ?_⟩
        intro l hl hpc
        rcases hall l (hc.mayLoans_ok l hl) with (hnot | heq) | hanc
        · rw [hpc] at hnot; cases hnot
        · exact Or.inl heq
        · right
          exact IsAncestor.mono hc.mustLoans_ok (isAncestorBool_sound _ _ _ _ hanc)
      · refine ⟨hc.live_ok, hc.moved_ok, ?_, ?_⟩
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hc.mayLoans_ok l hl')
        · intro l hl
          rcases List.mem_cons.mp hl with rfl | hl'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hc.mustLoans_ok l hl')
    · cases hchk
  | EndLoan loan =>
    simp only [checkStmtAbs] at hchk
    split at hchk
    · rename_i hall
      injection hchk with hst'; subst hst'
      simp only [List.all_eq_true, bne_iff_ne] at hall
      constructor
      · intro c hc_mem
        exact hall c (hc.mayLoans_ok c hc_mem)
      · refine ⟨hc.live_ok, hc.moved_ok, ?_, ?_⟩
        · intro l hl
          simp only [stepStmt, List.mem_filter] at hl ⊢
          exact ⟨hc.mayLoans_ok l hl.1, hl.2⟩
        · intro l hl
          simp only [stepStmt, List.mem_filter] at hl ⊢
          exact ⟨hc.mustLoans_ok l hl.1, hl.2⟩
    · cases hchk
  | Drop loc =>
    simp only [checkStmtAbs] at hchk
    split at hchk
    · rename_i hcond
      injection hchk with hst'; subst hst'
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hcond
      have hno := noAnyLoanConflictBool_sound hcond.2
      constructor
      · exact ⟨hc.live_ok _ hcond.1, fun l hl => hno l (hc.mayLoans_ok l hl)⟩
      · refine ⟨?_, ?_, hc.mayLoans_ok, hc.mustLoans_ok⟩
        · intro x hx
          simp only [stepStmt, List.mem_filter] at hx ⊢
          exact ⟨hc.live_ok x hx.1, hx.2⟩
        · intro mp hmp
          simp only [stepStmt, List.mem_filter] at hmp ⊢
          exact ⟨hc.moved_ok mp hmp.1, hmp.2⟩
    · cases hchk

/-- Soundness of checking a whole basic block's statement list. -/
theorem checkAndStepBlock_sound (stmts : List Stmt) (σ : ConcreteState) (st stOut : AbsState)
    (hc : Concretizes σ st)
    (hcons : ∀ L : ValidLayout, LoansConsistent L σ)
    (hblk : checkAndStepBlock st stmts = some stOut) :
    StmtsAllSafe stmts σ ∧
    Concretizes (runStmts σ stmts) stOut ∧
    (∀ L : ValidLayout, LoansConsistent L (runStmts σ stmts)) := by
  induction stmts generalizing σ st with
  | nil =>
    simp [checkAndStepBlock] at hblk
    subst hblk
    exact ⟨trivial, hc, hcons⟩
  | cons s rest ih =>
    simp only [checkAndStepBlock] at hblk
    cases hs : checkStmtAbs st s with
    | none => simp [hs] at hblk
    | some st1 =>
      simp only [hs] at hblk
      have ⟨hsafe, hc1⟩ := checkStmtAbs_sound σ st st1 s hc hs
      have hcons1 : ∀ L : ValidLayout, LoansConsistent L (stepStmt σ s) :=
        fun L => stmtSafe_preserves_consistent L σ s (hcons L) hsafe
      have ⟨hrest_safe, hc_out, hcons_out⟩ := ih (stepStmt σ s) st1 hc1 hcons1 hblk
      exact ⟨⟨hsafe, hcons1, hrest_safe⟩, hc_out, hcons_out⟩

/-- Soundness of checking a block terminator. -/
theorem checkTerminator_sound (cfg : Cfg) (σ : ConcreteState) (st : AbsState) (term : Terminator)
    (hc : Concretizes σ st) (hchk : checkTerminator cfg st term = true) :
    termSafe cfg σ term := by
  cases term with
  | Goto t =>
    simp [checkTerminator] at hchk
    exact hchk
  | Branch t1 t2 =>
    simp [checkTerminator] at hchk
    exact hchk
  | Return r =>
    cases r with
    | none => trivial
    | some loan =>
      simp only [checkTerminator, Bool.and_eq_true, List.any_eq_true, List.all_eq_true,
        beq_iff_eq, bne_iff_ne, List.contains_iff_mem] at hchk
      rcases hchk with ⟨⟨l, hl_mem, ⟨⟨⟨⟨hl_id, hl_kind⟩, hl_param⟩, hl_live⟩, hl_unm⟩⟩, hnochild⟩
      refine ⟨⟨l, hc.mustLoans_ok l hl_mem, hl_id, hl_kind, hl_param,
               hc.live_ok _ hl_live, fun mp hmp => noMovedConflictBool_sound hl_unm mp (hc.moved_ok mp hmp)⟩,
              fun c hc_mem => hnochild c (hc.mayLoans_ok c hc_mem)⟩

/-! ### Section 4: Bounded Reverse-Postorder (RPO) Dataflow Fixpoint & Certified Checker -/

/-- Bounded DFS postorder traversal of `cfg` starting at `bid`. -/
def dfsPostorder (cfg : Cfg) : Nat → BlockId → List BlockId → List BlockId × List BlockId
  | 0, _, visited => (visited, [])
  | fuel + 1, bid, visited =>
    if visited.contains bid then (visited, [])
    else
      match cfg.blocks[bid]? with
      | none => (bid :: visited, [])
      | some blk =>
        let visited1 := bid :: visited
        let (visited2, postChildren) :=
          (termSuccessors blk.term).foldl
            (fun (acc : List BlockId × List BlockId) succ =>
              let (vis, post) := acc
              let (vis', post') := dfsPostorder cfg fuel succ vis
              (vis', post ++ post'))
            (visited1, [])
        (visited2, postChildren ++ [bid])

/-- Reverse-postorder (RPO) traversal order of reachable basic blocks in `cfg`. -/
def rpoOrder (cfg : Cfg) : List BlockId :=
  let (_, post) := dfsPostorder cfg (cfg.blocks.length + 1) cfg.entry []
  post.reverse

/-- Propagate an abstract out-state `stOut` along a CFG edge into `inMap[succ]`. -/
def joinIntoBlock (inMap : List (Option AbsState)) (succ : BlockId) (stOut : AbsState) :
    List (Option AbsState) × Bool :=
  match inMap[succ]? with
  | none => (inMap, false)
  | some none => (inMap.set succ (some stOut), true)
  | some (some old) =>
    if AbsLeBool stOut old then (inMap, false)
    else (inMap.set succ (some (joinAbs old stOut)), true)

/-- One reverse-postorder sweep updating `inMap` across all blocks in `order`. -/
def fixpointPass (cfg : Cfg) (order : List BlockId) (inMap : List (Option AbsState)) :
    Option (List (Option AbsState) × Bool) :=
  order.foldlM (fun (acc : List (Option AbsState) × Bool) bid =>
    let (curMap, changed) := acc
    match curMap[bid]?, cfg.blocks[bid]? with
    | some (some stIn), some blk =>
      match checkAndStepBlock stIn blk.stmts with
      | none => none
      | some stOut =>
        if !checkTerminator cfg stOut blk.term then none
        else
          let (nextMap, edgeChanged) :=
            (termSuccessors blk.term).foldl
              (fun (m : List (Option AbsState) × Bool) succ =>
                let (m', c') := joinIntoBlock m.1 succ stOut
                (m', m.2 || c'))
              (curMap, changed)
          some (nextMap, edgeChanged)
    | some none, some _ => some (curMap, changed)
    | _, _ => none) (inMap, false)

/-- Bounded RPO dataflow fixpoint loop with early termination on convergence. -/
def fixpointLoop (cfg : Cfg) (order : List BlockId) :
    Nat → List (Option AbsState) → Option (List (Option AbsState))
  | 0, inMap => some inMap
  | fuel + 1, inMap =>
    match fixpointPass cfg order inMap with
    | none => none
    | some (nextMap, changed) =>
      if !changed then some nextMap
      else fixpointLoop cfg order fuel nextMap

/-- Compute the NLL / Polonius RPO dataflow fixpoint map `inMap` for `cfg`. -/
def computeFixpoint (cfg : Cfg) : Option (List (Option AbsState)) :=
  if cfg.entry >= cfg.blocks.length then none
  else
    let initMap := (List.replicate cfg.blocks.length none).set cfg.entry (some (initAbsState cfg.params))
    let order := rpoOrder cfg
    let maxIters := cfg.blocks.length * 4 + 8
    fixpointLoop cfg order maxIters initMap

/-- Certifying post-fixpoint verifier: checks that `inMap` is a valid inductive invariant
    covering `cfg.entry` and closed under all reachable basic blocks and CFG edges (including
    all loop back-edges). -/
def verifyBlock (cfg : Cfg) (inMap : List (Option AbsState)) (bid : BlockId) : Bool :=
  match inMap[bid]? with
  | none => false
  | some none => true
  | some (some stIn) =>
    match cfg.blocks[bid]? with
    | none => false
    | some blk =>
      match checkAndStepBlock stIn blk.stmts with
      | none => false
      | some stOut =>
        checkTerminator cfg stOut blk.term &&
        (termSuccessors blk.term).all fun succ =>
          match inMap[succ]? with
          | some (some stSucc) => AbsLeBool stOut stSucc
          | _ => false

def verifyFixpoint (cfg : Cfg) (inMap : List (Option AbsState)) : Bool :=
  decide (cfg.entry < cfg.blocks.length) &&
  (match inMap[cfg.entry]? with
   | some (some stEntry) => AbsLeBool (initAbsState cfg.params) stEntry
   | _ => false) &&
  (List.range cfg.blocks.length).all (verifyBlock cfg inMap)

/-- **Executable NLL / Polonius CFG Borrow Checker (`checkNll : Cfg → Bool`)**:
    Computes the bounded RPO dataflow fixpoint over active loans, reserved two-phase borrows,
    moved places, live locals, and reborrow stacks, then certifies the resulting fixpoint. -/
def checkNll (cfg : Cfg) : Bool :=
  match computeFixpoint cfg with
  | none => false
  | some inMap => verifyFixpoint cfg inMap

/-! ### Section 5: Master Soundness Theorem (`checkNll_sound`) -/

private theorem verifyFixpoint_entry {cfg : Cfg} {inMap : List (Option AbsState)}
    (hv : verifyFixpoint cfg inMap = true) :
    cfg.entry < cfg.blocks.length ∧
    ∃ stEntry, inMap[cfg.entry]? = some (some stEntry) ∧
      AbsLe (initAbsState cfg.params) stEntry := by
  simp only [verifyFixpoint, Bool.and_eq_true, decide_eq_true_eq] at hv
  refine ⟨hv.1.1, ?_⟩
  cases hget : inMap[cfg.entry]? with
  | none => simp [hget] at hv
  | some opt =>
    cases opt with
    | none => simp [hget] at hv
    | some stEntry =>
      simp [hget] at hv
      exact ⟨stEntry, rfl, AbsLeBool_sound hv.1.2⟩

private theorem verifyFixpoint_block {cfg : Cfg} {inMap : List (Option AbsState)}
    (hv : verifyFixpoint cfg inMap = true) {bid : BlockId} {stIn : AbsState}
    (hlt : bid < cfg.blocks.length) (hget : inMap[bid]? = some (some stIn)) :
    ∃ blk stOut,
      cfg.blocks[bid]? = some blk ∧
      checkAndStepBlock stIn blk.stmts = some stOut ∧
      checkTerminator cfg stOut blk.term = true ∧
      ∀ succ ∈ termSuccessors blk.term,
        succ < cfg.blocks.length ∧
        ∃ stSucc, inMap[succ]? = some (some stSucc) ∧ AbsLe stOut stSucc := by
  simp only [verifyFixpoint, Bool.and_eq_true, List.all_eq_true] at hv
  have hvb := hv.2 bid (List.mem_range.mpr hlt)
  simp only [verifyBlock, hget] at hvb
  cases hblk : cfg.blocks[bid]? with
  | none => simp [hblk] at hvb
  | some blk =>
    simp only [hblk] at hvb
    cases hstep : checkAndStepBlock stIn blk.stmts with
    | none => simp [hstep] at hvb
    | some stOut =>
      simp only [hstep, Bool.and_eq_true, List.all_eq_true] at hvb
      refine ⟨blk, stOut, rfl, hstep, hvb.1, ?_⟩
      intro succ hsucc
      have hs := hvb.2 succ hsucc
      have hsucc_lt : succ < cfg.blocks.length := by
        cases hterm : blk.term with
        | Goto t =>
          rw [hterm] at hsucc hvb
          simp [termSuccessors] at hsucc
          subst hsucc
          simpa [checkTerminator] using hvb.1
        | Branch t1 t2 =>
          rw [hterm] at hsucc hvb
          simp [termSuccessors] at hsucc
          simp [checkTerminator] at hvb
          rcases hsucc with rfl | rfl
          · exact hvb.1.1
          · exact hvb.1.2
        | Return _ =>
          rw [hterm] at hsucc
          simp [termSuccessors] at hsucc
      refine ⟨hsucc_lt, ?_⟩
      cases hgs : inMap[succ]? with
      | none => simp [hgs] at hs
      | some opt =>
        cases opt with
        | none => simp [hgs] at hs
        | some stSucc =>
          simp only [hgs] at hs
          exact ⟨stSucc, rfl, AbsLeBool_sound hs⟩

private theorem reachable_invariant {cfg : Cfg} {inMap : List (Option AbsState)}
    (hv : verifyFixpoint cfg inMap = true) :
    ∀ bid σ, Reachable cfg bid σ →
      bid < cfg.blocks.length ∧
      (∃ stIn, inMap[bid]? = some (some stIn) ∧ Concretizes σ stIn) ∧
      (∀ L : ValidLayout, LoansConsistent L σ) := by
  intro bid σ hreach
  induction hreach with
  | entry =>
    have ⟨hlt, stEntry, hget, hle⟩ := verifyFixpoint_entry hv
    exact ⟨hlt, ⟨stEntry, hget, (initConcretizes cfg.params).mono hle⟩,
           fun L => initConcreteState_consistent L cfg.params⟩
  | @step bid blk σ σ_out succ _ hblk_eq hrun hsucc ih =>
    rcases ih with ⟨hlt, ⟨stIn, hget, hc⟩, hcons⟩
    have ⟨blk', stOut, hblk', hstep, _, hsuccs⟩ := verifyFixpoint_block hv hlt hget
    rw [hblk_eq] at hblk'
    injection hblk' with hbeq; subst hbeq
    have ⟨_, hc_out, hcons_out⟩ := checkAndStepBlock_sound blk.stmts σ stIn stOut hc hcons hstep
    rw [hrun] at hc_out hcons_out
    have ⟨hsucc_lt, stSucc, hget_s, hle_s⟩ := hsuccs succ hsucc
    exact ⟨hsucc_lt, ⟨stSucc, hget_s, hc_out.mono hle_s⟩, hcons_out⟩

/-- **Master Soundness Theorem of NLL / Polonius CFG Borrow Checking**:
    Any CFG accepted by `checkNll` is fully memory safe across ALL reachable CFG paths
    (arbitrary branch choices and arbitrary loop back-edge iterations) under EVERY valid
    hierarchical memory layout `ValidLayout`:
    - No use-after-move
    - No `&mut` aliasing across any CFG path (including loop back-edges)
    - No mutation while shared-borrowed or reserved
    - No dangling return of stack-allocated locals
    - No drop-while-borrowed -/
theorem checkNll_sound : ∀ cfg : Cfg, checkNll cfg = true → CfgMemSafe cfg := by
  intro cfg hchk bid σ hreach
  unfold checkNll at hchk
  cases hfp : computeFixpoint cfg with
  | none => simp [hfp] at hchk
  | some inMap =>
    simp only [hfp] at hchk
    have ⟨hlt, ⟨stIn, hget, hc⟩, hcons⟩ := reachable_invariant hchk bid σ hreach
    have ⟨blk, stOut, hblk, hstep, hterm, _⟩ := verifyFixpoint_block hchk hlt hget
    have ⟨hstmts_safe, hc_out, _⟩ := checkAndStepBlock_sound blk.stmts σ stIn stOut hc hcons hstep
    have hterm_safe := checkTerminator_sound cfg (runStmts σ blk.stmts) stOut blk.term hc_out hterm
    exact ⟨blk, hblk, hcons, hstmts_safe, hterm_safe⟩

/-- Corollary: no `&mut` aliasing on raw `Nat` addresses at any reachable point in a checked CFG. -/
theorem checkNll_no_mut_aliasing (cfg : Cfg) (h : checkNll cfg = true)
    (L : ValidLayout) (bid : BlockId) (σ : ConcreteState) (hr : Reachable cfg bid σ)
    (l1 l2 : ActiveLoan) (h1 : l1 ∈ σ.loans) (h2 : l2 ∈ σ.loans)
    (hnotrel : ¬ LoanRelated σ.loans l1.id l2.id) (hmut : l1.kind = .mutActive) :
    ∀ a : Nat, ¬ (L.ownsAddr l1.place a ∧ L.ownsAddr l2.place a) := by
  have ⟨_, _, hcons, _, _⟩ := checkNll_sound cfg h bid σ hr
  have hk : KindConflicts l1.kind l2.kind := by simp [KindConflicts, hmut]
  exact (hcons L).noAliasing l1 h1 l2 h2 hnotrel hk

/-- Corollary: no dangling return — any reachable `Return (some loan)` returns an active,
    non-reserved loan targeting a caller-owned parameter in `cfg.params`. -/
theorem checkNll_no_dangling_return (cfg : Cfg) (h : checkNll cfg = true)
    (bid : BlockId) (blk : BasicBlock) (σ : ConcreteState) (loan : LoanId)
    (hr : Reachable cfg bid σ) (hblk : cfg.blocks[bid]? = some blk)
    (hret : blk.term = .Return (some loan)) :
    ∃ l ∈ (runStmts σ blk.stmts).loans,
      l.id = loan ∧ l.kind ≠ .mutReserved ∧ l.place.rootLocal ∈ cfg.params := by
  have ⟨blk', hblk', _, _, hterm⟩ := checkNll_sound cfg h bid σ hr
  rw [hblk] at hblk'; injection hblk' with heq; subst heq
  rw [hret] at hterm
  rcases hterm.1 with ⟨l, hl_mem, hl_id, hl_kind, hl_param, _, _⟩
  exact ⟨l, hl_mem, hl_id, hl_kind, hl_param⟩

/-- Corollary: no drop-while-borrowed — if the first statement of any reachable block is
    `Drop loc`, zero active/reserved loans target `loc` or any field of `loc`. -/
theorem checkNll_no_drop_while_borrowed (cfg : Cfg) (h : checkNll cfg = true)
    (bid : BlockId) (σ : ConcreteState) (loc : LocalId) (rest : List Stmt) (term : Terminator)
    (hr : Reachable cfg bid σ)
    (hblk : cfg.blocks[bid]? = some ⟨.Drop loc :: rest, term⟩) :
    ∀ l ∈ σ.loans, placesConflict l.place (.base loc) = false := by
  have ⟨blk', hblk', _, hstmts, _⟩ := checkNll_sound cfg h bid σ hr
  rw [hblk] at hblk'; injection hblk' with heq; subst heq
  exact hstmts.1.2

/-! ### Section 6: Disjoint Field Borrows & Two-Phase Borrow Soundness Theorems -/

/-- CFG demonstrating simultaneous mutable borrows `&mut s.0` and `&mut s.1` of disjoint struct
    fields, followed by `EndLoan` and `Drop s`. -/
def disjointFieldBorrowsCfg : Cfg :=
  { params := []
  , entry  := 0
  , blocks :=
      [ { stmts :=
            [ .Alloc 0
            , .BorrowMut 1 (.field (.base 0) 0)   -- `&mut s.0`
            , .BorrowMut 2 (.field (.base 0) 1)   -- `&mut s.1` (simultaneously live!)
            , .EndLoan 1
            , .EndLoan 2
            , .Write (.base 0)
            , .Drop 0
            ]
        , term := .Return none } ] }

theorem disjointFieldBorrowsCfg_checked : checkNll disjointFieldBorrowsCfg = true := by
  decide

/-- **Disjoint Field Borrows Soundness Theorem**:
    1. Simultaneously live `&mut s.0` and `&mut s.1` pass `checkNll` and satisfy `CfgMemSafe`.
    2. Under EVERY `ValidLayout`, `s.0` and `s.1` occupy completely disjoint raw `Nat` memory
       addresses (zero aliasing between the two active mutable borrows).
    3. For ANY concrete state `σ` where struct `s` is live, unmoved, and unborrowed, taking
       `&mut s.f1` (`loan1`) and `&mut s.f2` (`loan2`) with `f1 ≠ f2` and `loan1 ≠ loan2`
       is safe and preserves `LoansConsistent L`. -/
theorem disjoint_field_borrows_safe :
    checkNll disjointFieldBorrowsCfg = true ∧
    CfgMemSafe disjointFieldBorrowsCfg ∧
    (∀ (L : ValidLayout) (s : LocalId) (a : Nat),
      ¬ (L.ownsAddr (.field (.base s) 0) a ∧ L.ownsAddr (.field (.base s) 1) a)) ∧
    (∀ (L : ValidLayout) (s : LocalId) (f1 f2 : FieldId) (l1 l2 : LoanId),
      f1 ≠ f2 → l1 ≠ l2 →
      let σ0 := stepStmt (initConcreteState []) (.Alloc s)
      let σ1 := stepStmt σ0 (.BorrowMut l1 (.field (.base s) f1))
      let σ2 := stepStmt σ1 (.BorrowMut l2 (.field (.base s) f2))
      stmtSafe σ0 (.BorrowMut l1 (.field (.base s) f1)) ∧
      stmtSafe σ1 (.BorrowMut l2 (.field (.base s) f2)) ∧
      LoansConsistent L σ2) := by
  refine ⟨disjointFieldBorrowsCfg_checked,
          checkNll_sound disjointFieldBorrowsCfg disjointFieldBorrowsCfg_checked,
          fun L s => struct_fields_0_1_disjoint L s, ?_⟩
  intro L s f1 f2 l1 l2 hfne hlne
  have hcons0 : LoansConsistent L (stepStmt (initConcreteState []) (.Alloc s)) := by
    apply stmtSafe_preserves_consistent L _ _ (initConcreteState_consistent L [])
    intro l hl; simp [initConcreteState] at hl
  have hsafe1 : stmtSafe (stepStmt (initConcreteState []) (.Alloc s))
      (.BorrowMut l1 (.field (.base s) f1)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [stepStmt, initConcreteState, Place.rootLocal]
    · intro mp hmp; simp [stepStmt, initConcreteState] at hmp
    · intro l hl; simp [stepStmt, initConcreteState] at hl
    · intro l hl; simp [stepStmt, initConcreteState] at hl
  have hcons1 := stmtSafe_preserves_consistent L _ _ hcons0 hsafe1
  have hdisj_f : placesConflict (.field (.base s) f1) (.field (.base s) f2) = false := by
    simp [placesConflict, Place.isPrefix, hfne, Ne.symm hfne]
  have hsafe2 : stmtSafe (stepStmt (stepStmt (initConcreteState []) (.Alloc s))
      (.BorrowMut l1 (.field (.base s) f1)))
      (.BorrowMut l2 (.field (.base s) f2)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [stepStmt, initConcreteState, Place.rootLocal]
    · intro mp hmp; simp [stepStmt, initConcreteState] at hmp
    · intro l hl
      simp [stepStmt, initConcreteState] at hl
      subst hl; exact hlne
    · intro l hl
      simp [stepStmt, initConcreteState] at hl
      subst hl; exact hdisj_f
  have hcons2 := stmtSafe_preserves_consistent L _ _ hcons1 hsafe2
  exact ⟨hsafe1, hsafe2, hcons2⟩

/-- CFG demonstrating Rust two-phase borrow (`vec.push(vec.len())`):
    1. `ReserveTwoPhase 1 v` reserves `&mut v`
    2. `Read v` and `BorrowShared 2 v` read `v` during reservation (ALLOWED!)
    3. `EndLoan 2` ends the shared borrow
    4. `ActivateTwoPhase 1` activates exclusive `&mut v`
    5. `EndLoan 1` and `Drop 0` clean up. -/
def twoPhaseBorrowCfg : Cfg :=
  { params := []
  , entry  := 0
  , blocks :=
      [ { stmts :=
            [ .Alloc 0
            , .ReserveTwoPhase 1 (.base 0)  -- reserve `&mut vec`
            , .Read (.base 0)               -- shared read during reservation
            , .BorrowShared 2 (.base 0)     -- shared borrow `&vec` (e.g. `vec.len()`)
            , .Read (.base 0)               -- read while both reserved + shared
            , .EndLoan 2                    -- shared borrow ends before activation
            , .ActivateTwoPhase 1           -- activate exclusive `&mut vec`!
            , .EndLoan 1
            , .Drop 0
            ]
        , term := .Return none } ] }

/-- Negative two-phase borrow CFG: attempting `ActivateTwoPhase 1` while shared borrow `2`
    is STILL active MUST be rejected (`checkNll = false`). -/
def twoPhaseActivateConflictCfg : Cfg :=
  { params := []
  , entry  := 0
  , blocks :=
      [ { stmts :=
            [ .Alloc 0
            , .ReserveTwoPhase 1 (.base 0)
            , .BorrowShared 2 (.base 0)
            , .ActivateTwoPhase 1           -- ERROR: shared loan 2 still active!
            , .EndLoan 2
            , .EndLoan 1
            ]
        , term := .Return none } ] }

theorem twoPhaseBorrowCfg_checked : checkNll twoPhaseBorrowCfg = true := by
  decide

theorem twoPhaseActivateConflictCfg_rejected : checkNll twoPhaseActivateConflictCfg = false := by
  decide

/-- **Two-Phase Borrow Soundness Theorem**:
    1. Shared reads and shared borrows during `ReserveTwoPhase` before `ActivateTwoPhase`
       pass `checkNll` and satisfy `CfgMemSafe`.
    2. Attempting `ActivateTwoPhase` while a conflicting shared borrow is still active is
       rejected (`checkNll = false`).
    3. Generically, for ANY local `x`, distinct loans `l_mut ≠ l_sh`, the sequence
       `ReserveTwoPhase l_mut x; Read x; BorrowShared l_sh x; EndLoan l_sh; ActivateTwoPhase l_mut`
       is safe at every step and preserves `LoansConsistent L`, achieving exclusive `.mutActive`
       access upon activation. -/
theorem two_phase_borrow_sound :
    checkNll twoPhaseBorrowCfg = true ∧
    CfgMemSafe twoPhaseBorrowCfg ∧
    checkNll twoPhaseActivateConflictCfg = false ∧
    (∀ (L : ValidLayout) (x : LocalId) (lMut lSh : LoanId),
      lMut ≠ lSh →
      let σ0 := stepStmt (initConcreteState []) (.Alloc x)
      let σ1 := stepStmt σ0 (.ReserveTwoPhase lMut (.base x))
      let σ2 := stepStmt σ1 (.Read (.base x))
      let σ3 := stepStmt σ2 (.BorrowShared lSh (.base x))
      let σ4 := stepStmt σ3 (.EndLoan lSh)
      let σ5 := stepStmt σ4 (.ActivateTwoPhase lMut)
      stmtSafe σ0 (.ReserveTwoPhase lMut (.base x)) ∧
      stmtSafe σ1 (.Read (.base x)) ∧
      stmtSafe σ2 (.BorrowShared lSh (.base x)) ∧
      stmtSafe σ3 (.EndLoan lSh) ∧
      stmtSafe σ4 (.ActivateTwoPhase lMut) ∧
      LoansConsistent L σ5 ∧
      ⟨lMut, .base x, .mutActive, none⟩ ∈ σ5.loans) := by
  refine ⟨twoPhaseBorrowCfg_checked,
          checkNll_sound twoPhaseBorrowCfg twoPhaseBorrowCfg_checked,
          twoPhaseActivateConflictCfg_rejected, ?_⟩
  intro L x lMut lSh hne
  let σ0 := stepStmt (initConcreteState []) (.Alloc x)
  let σ1 := stepStmt σ0 (.ReserveTwoPhase lMut (.base x))
  let σ2 := stepStmt σ1 (.Read (.base x))
  let σ3 := stepStmt σ2 (.BorrowShared lSh (.base x))
  let σ4 := stepStmt σ3 (.EndLoan lSh)
  let σ5 := stepStmt σ4 (.ActivateTwoPhase lMut)
  have hcons0 : LoansConsistent L σ0 := by
    apply stmtSafe_preserves_consistent L _ _ (initConcreteState_consistent L [])
    intro l hl; simp [initConcreteState] at hl
  have hs0 : stmtSafe σ0 (.ReserveTwoPhase lMut (.base x)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [σ0, stepStmt, initConcreteState, Place.rootLocal]
    · intro mp hmp; simp [σ0, stepStmt, initConcreteState] at hmp
    · intro l hl; simp [σ0, stepStmt, initConcreteState] at hl
    · intro l hl _; simp [σ0, stepStmt, initConcreteState] at hl
  have hcons1 : LoansConsistent L σ1 := stmtSafe_preserves_consistent L σ0 _ hcons0 hs0
  have hs1 : stmtSafe σ1 (.Read (.base x)) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [σ1, σ0, stepStmt, initConcreteState, Place.rootLocal]
    · intro mp hmp; simp [σ1, σ0, stepStmt, initConcreteState] at hmp
    · intro l hl hk
      simp [σ1, σ0, stepStmt, initConcreteState] at hl
      subst hl; cases hk
  have hcons2 : LoansConsistent L σ2 := stmtSafe_preserves_consistent L σ1 _ hcons1 hs1
  have hs2 : stmtSafe σ2 (.BorrowShared lSh (.base x)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [σ2, σ1, σ0, stepStmt, initConcreteState, Place.rootLocal]
    · intro mp hmp; simp [σ2, σ1, σ0, stepStmt, initConcreteState] at hmp
    · intro l hl
      simp [σ2, σ1, σ0, stepStmt, initConcreteState] at hl
      subst hl; exact hne
    · intro l hl hk
      simp [σ2, σ1, σ0, stepStmt, initConcreteState] at hl
      subst hl; cases hk
  have hcons3 : LoansConsistent L σ3 := stmtSafe_preserves_consistent L σ2 _ hcons2 hs2
  have hs3 : stmtSafe σ3 (.EndLoan lSh) := by
    intro c hc
    simp [σ3, σ2, σ1, σ0, stepStmt, initConcreteState] at hc
    rcases hc with rfl | rfl <;> simp
  have hcons4 : LoansConsistent L σ4 := stmtSafe_preserves_consistent L σ3 _ hcons3 hs3
  have hs4 : stmtSafe σ4 (.ActivateTwoPhase lMut) := by
    refine ⟨⟨lMut, .base x, .mutReserved, none⟩, ?_, rfl, rfl, ?_⟩
    · simp [σ4, σ3, σ2, σ1, σ0, stepStmt, initConcreteState, hne]
    · intro l' hl' hl'ne
      simp [σ4, σ3, σ2, σ1, σ0, stepStmt, initConcreteState, hne] at hl'
      subst hl'; exact False.elim (hl'ne rfl)
  have hcons5 : LoansConsistent L σ5 := stmtSafe_preserves_consistent L σ4 _ hcons4 hs4
  have hmem5 : ⟨lMut, .base x, .mutActive, none⟩ ∈ σ5.loans := by
    simp [σ5, σ4, σ3, σ2, σ1, σ0, stepStmt, initConcreteState, activateLoanList, hne]
  exact ⟨hs0, hs1, hs2, hs3, hs4, hcons5, hmem5⟩

/-! ### Section 7: Polonius Problem Case #3 & Concrete `decide`-Verified CFG Witnesses -/

/-- **Polonius Problem Case #3 (`get_default`)**:
    ```rust
    fn get_default<'r>(x: &'r mut Map) -> &'r mut Val {
        let r = &mut *x;       // block 0: BorrowMut 1 x; Branch 1 2
        if cond {
            return r;          // block 1: Return (some 1) — returns loan 1!
        } else {
            // loan 1 dead on else path -> EndLoan 1!
            mutate(x);         // block 2: Write x; BorrowMut 2 x; Return (some 2)
            return &mut *x;
        }
    }
    ```
    Classic lexical/early NLL rejected `Write x` on block 2 because returning `r` on block 1
    forced `r` to outlive the whole function; flow-sensitive Polonius kills loan 1 along the
    `else` path and accepts safely! -/
def poloniusCase3Cfg : Cfg :=
  { params := [0]
  , entry  := 0
  , blocks :=
      [ -- Block 0: borrow `x` (`local 0`) as loan 1, then branch
        { stmts := [.BorrowMut 1 (.base 0)]
        , term  := .Branch 1 2 }
      , -- Block 1 (`then`): return loan 1 directly
        { stmts := []
        , term  := .Return (some 1) }
      , -- Block 2 (`else`): loan 1 dies, mutate `x`, re-borrow as loan 2, return loan 2
        { stmts := [.EndLoan 1, .Write (.base 0), .BorrowMut 2 (.base 0)]
        , term  := .Return (some 2) }
      ] }

/-- **Negative Witness 1 — Loop Back-Edge `&mut` Aliasing Conflict**:
    Block 1 borrows `&mut x` (`loan 1`) and loops back to Block 1 WITHOUT calling `EndLoan 1`.
    On iteration 2 via back-edge `1 → 1`, `loan 1` is still live, causing aliased `&mut x`! -/
def loopBackedgeAliasingCfg : Cfg :=
  { params := []
  , entry  := 0
  , blocks :=
      [ -- Block 0: allocate local 0, enter loop header 1
        { stmts := [.Alloc 0]
        , term  := .Goto 1 }
      , -- Block 1 (loop header): borrow `&mut x` and jump back to 1 without ending loan!
        { stmts := [.BorrowMut 1 (.base 0)]
        , term  := .Branch 1 2 }
      , -- Block 2 (exit)
        { stmts := [.EndLoan 1, .Drop 0]
        , term  := .Return none }
      ] }

/-- **Negative Witness 2 — Overlapping `&mut s` + `&s.0` Conflict**:
    Borrowing `&s.0` while `&mut s` is active MUST be rejected because `s` is a prefix of `s.0`. -/
def overlappingMutFieldCfg : Cfg :=
  { params := []
  , entry  := 0
  , blocks :=
      [ { stmts :=
            [ .Alloc 0
            , .BorrowMut 1 (.base 0)               -- `&mut s`
            , .BorrowShared 2 (.field (.base 0) 0) -- ERROR: `&s.0` overlaps `&mut s`!
            , .EndLoan 2
            , .EndLoan 1
            ]
        , term := .Return none } ] }

theorem polonius_case3_accepted : checkNll poloniusCase3Cfg = true := by
  decide

theorem loop_backedge_aliasing_rejected : checkNll loopBackedgeAliasingCfg = false := by
  decide

theorem overlapping_mut_field_rejected : checkNll overlappingMutFieldCfg = false := by
  decide

/-- **Master Polonius & Conflict Rejection Theorem**:
    `decide`-verified proof that:
    1. Polonius Problem Case #3 (`if cond { return r } else { mutate x }`) passes `checkNll`
       and satisfies `CfgMemSafe`.
    2. A loop back-edge `&mut` aliasing conflict is rejected (`checkNll = false`).
    3. Overlapping `&mut s` + `&s.0` is rejected (`checkNll = false`). -/
theorem polonius_conditional_return_safe :
    checkNll poloniusCase3Cfg = true ∧
    CfgMemSafe poloniusCase3Cfg ∧
    checkNll loopBackedgeAliasingCfg = false ∧
    checkNll overlappingMutFieldCfg = false :=
  ⟨polonius_case3_accepted,
   checkNll_sound poloniusCase3Cfg polonius_case3_accepted,
   loop_backedge_aliasing_rejected,
   overlapping_mut_field_rejected⟩

/-! ### Section 8: Additional Positive & Negative End-to-End Witnesses -/

/-- Valid loop with `EndLoan` before back-edge `1 → 1`: passes `checkNll` and is `CfgMemSafe`. -/
def validLoopCfg : Cfg :=
  { params := []
  , entry  := 0
  , blocks :=
      [ { stmts := [.Alloc 0]
        , term  := .Goto 1 }
      , { stmts := [.BorrowMut 1 (.base 0), .EndLoan 1, .Write (.base 0)]
        , term  := .Branch 1 2 }
      , { stmts := [.Drop 0]
        , term  := .Return none }
      ] }

/-- Valid reborrow stack: borrow `&mut s` (`loan 1`), then simultaneously reborrow disjoint
    fields `&mut (*r).0` (`loan 2`) and `&mut (*r).1` (`loan 3`), unwind LIFO, then return. -/
def disjointReborrowStackCfg : Cfg :=
  { params := [0]
  , entry  := 0
  , blocks :=
      [ { stmts :=
            [ .BorrowMut 1 (.base 0)
            , .ReborrowMut 2 1 (.field (.base 0) 0)
            , .ReborrowMut 3 1 (.field (.base 0) 1)
            , .EndLoan 3
            , .EndLoan 2
            ]
        , term := .Return (some 1) } ] }

/-- Negative: use-after-move (`Move x y; Read x`). -/
def useAfterMoveCfg : Cfg :=
  { params := []
  , entry  := 0
  , blocks :=
      [ { stmts := [.Alloc 0, .Alloc 1, .Move (.base 0) (.base 1), .Read (.base 0)]
        , term  := .Return none } ] }

/-- Negative: mutation while shared-borrowed (`BorrowShared 1 x; Write x`). -/
def writeWhileSharedBorrowedCfg : Cfg :=
  { params := []
  , entry  := 0
  , blocks :=
      [ { stmts := [.Alloc 0, .BorrowShared 1 (.base 0), .Write (.base 0), .EndLoan 1]
        , term  := .Return none } ] }

/-- Negative: dangling return of a stack-allocated local (`Alloc 0; BorrowMut 1 0; Return (some 1)`). -/
def danglingReturnCfg : Cfg :=
  { params := []
  , entry  := 0
  , blocks :=
      [ { stmts := [.Alloc 0, .BorrowMut 1 (.base 0)]
        , term  := .Return (some 1) } ] }

/-- Negative: drop-while-borrowed (`Alloc 0; BorrowShared 1 0; Drop 0`). -/
def dropWhileBorrowedCfg : Cfg :=
  { params := []
  , entry  := 0
  , blocks :=
      [ { stmts := [.Alloc 0, .BorrowShared 1 (.base 0), .Drop 0]
        , term  := .Return none } ] }

/-- Negative: ending parent loan while child reborrow is still active on the reborrow stack. -/
def reborrowParentEndedEarlyCfg : Cfg :=
  { params := [0]
  , entry  := 0
  , blocks :=
      [ { stmts :=
            [ .BorrowMut 1 (.base 0)
            , .ReborrowMut 2 1 (.field (.base 0) 0)
            , .EndLoan 1   -- ERROR: child reborrow 2 still active!
            ]
        , term := .Return (some 2) } ] }

/-- Negative: mutating a place during `ReserveTwoPhase` before activation. -/
def twoPhaseWriteWhileReservedCfg : Cfg :=
  { params := []
  , entry  := 0
  , blocks :=
      [ { stmts :=
            [ .Alloc 0
            , .ReserveTwoPhase 1 (.base 0)
            , .Write (.base 0)   -- ERROR: direct write while reserved!
            , .ActivateTwoPhase 1
            , .EndLoan 1
            ]
        , term := .Return none } ] }

/-- Negative: overlapping sibling reborrows (`&mut (*r).0` twice from same parent `r`). -/
def overlappingSiblingReborrowCfg : Cfg :=
  { params := [0]
  , entry  := 0
  , blocks :=
      [ { stmts :=
            [ .BorrowMut 1 (.base 0)
            , .ReborrowMut 2 1 (.field (.base 0) 0)
            , .ReborrowMut 3 1 (.field (.base 0) 0)  -- ERROR: overlaps sibling reborrow 2!
            , .EndLoan 3
            , .EndLoan 2
            ]
        , term := .Return (some 1) } ] }

/-- Negative: reading a local after `Drop`. -/
def useAfterDropCfg : Cfg :=
  { params := []
  , entry  := 0
  , blocks :=
      [ { stmts := [.Alloc 0, .Drop 0, .Read (.base 0)]
        , term  := .Return none } ] }

theorem valid_loop_safe : checkNll validLoopCfg = true ∧ CfgMemSafe validLoopCfg := by
  have h : checkNll validLoopCfg = true := by decide
  exact ⟨h, checkNll_sound validLoopCfg h⟩

theorem disjoint_reborrow_stack_safe :
    checkNll disjointReborrowStackCfg = true ∧ CfgMemSafe disjointReborrowStackCfg := by
  have h : checkNll disjointReborrowStackCfg = true := by decide
  exact ⟨h, checkNll_sound disjointReborrowStackCfg h⟩

theorem use_after_move_rejected : checkNll useAfterMoveCfg = false := by decide

theorem write_while_shared_borrowed_rejected :
    checkNll writeWhileSharedBorrowedCfg = false := by decide

theorem dangling_return_rejected : checkNll danglingReturnCfg = false := by decide

theorem drop_while_borrowed_rejected : checkNll dropWhileBorrowedCfg = false := by decide

theorem reborrow_parent_ended_early_rejected :
    checkNll reborrowParentEndedEarlyCfg = false := by decide

theorem two_phase_write_while_reserved_rejected :
    checkNll twoPhaseWriteWhileReservedCfg = false := by decide

theorem overlapping_sibling_reborrow_rejected :
    checkNll overlappingSiblingReborrowCfg = false := by decide

theorem use_after_drop_rejected : checkNll useAfterDropCfg = false := by decide

end BlazeSemantics.NllSoundness
