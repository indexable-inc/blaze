/-!
# OutRefSafety — Machine-Checked Definite-Initialization Soundness for `&out T`

Formalizes whole-slot `&out T` definite initialization, exact live-branch
joins, and concrete slot semantics. Moved-out slots count as uninitialized.
Partial fields and slice prefixes are outside this model.

Proves that whenever `out_init` accepts a function body:
1. Every load (`read`) reads an initialized `Slot.val v` (no uninitialized reads).
2. Every raw first-write (`writeFull`, which elides `drop_in_place`) targets `Slot.uninit`
   (so skipping `drop_in_place` never leaks a live value!).
3. Every normal return or fallthrough exit leaves the `&out T` slot in `Slot.val v`
   (definite-initialization postcondition!).

## Rust Source Correspondence
- `crates/blaze-ty/src/out_ref_ty.rs`:
  - `InitState`, `join_states`, `transition_write_full`, `transition_assign`
  - `check_read`, `transition_move_out`, `transition_drop_in_place`, `check_exit_state`
- `crates/blaze-typeck/src/rules/out_init.rs`:
  - `OutFlowOp`, `check_out_ref_flow`, `FlowFrame::AfterElse`
- `crates/blaze-flow/src/moves.rs` (`OutTargets`, tracking when calls initialize `&out` targets)
- `crates/blaze-build/src/drop_lower.rs` (AIR projection into move analysis)

Core Lean 4 only (no Mathlib, zero `sorry`, zero custom axioms).
-/

namespace BlazeSafety

/-- Abstract definite-initialization lattice for an `&out T` parameter. -/
inductive AbsInit where
  | uninit
  | init
  | maybeInit
  deriving DecidableEq, Repr

/-- Abstract meet. The checker rejects disagreeing live paths before merging,
    even when the subsequent code diverges. -/
def AbsInit.meet : AbsInit → AbsInit → AbsInit
  | .uninit, .uninit => .uninit
  | .init, .init => .init
  | _, _ => .maybeInit

/-- Concrete runtime slot backing an `&out T` reference. -/
inductive OutSlot where
  | uninit
  | val (v : BitVec 64)
  deriving DecidableEq, Repr

/-- Abstraction relation `Agrees abs slot`: `abs` soundly over-approximates `slot`. -/
def Agrees : AbsInit → OutSlot → Prop
  | .uninit, .uninit => True
  | .uninit, .val _ => False
  | .init, .uninit => False
  | .init, .val _ => True
  | .maybeInit, _ => True

theorem agrees_meet_left {a b : AbsInit} {s : OutSlot} (ha : Agrees a s) :
    Agrees (a.meet b) s := by
  cases a <;> cases b <;> cases s <;> simp [AbsInit.meet, Agrees] at ha ⊢

theorem agrees_meet_right {a b : AbsInit} {s : OutSlot} (hb : Agrees b s) :
    Agrees (a.meet b) s := by
  cases a <;> cases b <;> cases s <;> simp [AbsInit.meet, Agrees] at hb ⊢

/-- Structured control-flow statements over a single `&out T` parameter, matching
    `OutFlowOp` in `crates/blaze-typeck/src/rules/out_init.rs`. -/
inductive OutStmt where
  /-- Raw initializing write (`*dst = v` without `drop_in_place`): requires `uninit`. -/
  | writeFull (v : BitVec 64)
  /-- Overwrite (`drop_in_place` old value then write `v`): requires `init`. -/
  | overwrite (v : BitVec 64)
  /-- Read / borrow `*dst`: requires `init`. -/
  | read
  /-- Move value out of `*dst` (`init → uninit`). -/
  | moveOut
  /-- Explicitly drop `*dst` in place (`init → uninit`). -/
  | dropInPlace
  /-- Early normal return: requires `init`. -/
  | earlyReturn
  /-- Unwinding diverge (`panic!`): terminates path without normal return. -/
  | divergeUnwind
  /-- Sequential composition. -/
  | seq (s1 s2 : OutStmt)
  /-- Conditional branch controlled by runtime condition oracle. -/
  | ite (thenBranch elseBranch : OutStmt)
  deriving DecidableEq, Repr

/-- Static definite-initialization transfer function modeling `check_out_ref_flow`.
    Returns:
    - `none` if rejected (ill-typed),
    - `some none` if the path unconditionally diverged or returned early (all returns checked!),
    - `some (some st')` if the path can fall through with abstract state `st'`. -/
def checkOutStmt (st : AbsInit) : OutStmt → Option (Option AbsInit)
  | .writeFull _ =>
    match st with
    | .uninit => some (some .init)
    | .init | .maybeInit => none
  | .overwrite _ =>
    match st with
    | .init => some (some .init)
    | .uninit | .maybeInit => none
  | .read =>
    match st with
    | .init => some (some .init)
    | .uninit | .maybeInit => none
  | .moveOut =>
    match st with
    | .init => some (some .uninit)
    | .uninit | .maybeInit => none
  | .dropInPlace =>
    match st with
    | .init => some (some .uninit)
    | .uninit | .maybeInit => none
  | .earlyReturn =>
    match st with
    | .init => some none
    | .uninit | .maybeInit => none
  | .divergeUnwind =>
    some none
  | .seq s1 s2 =>
    match checkOutStmt st s1 with
    | none => none
    | some none => some none
    | some (some mid) => checkOutStmt mid s2
  | .ite t e =>
    match checkOutStmt st t, checkOutStmt st e with
    | none, _ | _, none => none
    | some none, some none => some none
    | some (some st1), some none => some (some st1)
    | some none, some (some st2) => some (some st2)
    | some (some st1), some (some st2) =>
      if st1 = st2 then some (some (st1.meet st2)) else none

/-- Whole-function acceptance predicate (`check_out_ref_flow` entry `uninit` + normal exit `init`). -/
def checkOutFn (body : OutStmt) : Bool :=
  match checkOutStmt .uninit body with
  | none => false
  | some none => true
  | some (some finalSt) => finalSt == .init

/-- Concrete execution outcome of an `OutStmt`. -/
inductive OutOutcome where
  /-- Normal fallthrough with resulting slot. -/
  | cont (slot : OutSlot)
  /-- Normal `return` with resulting slot. -/
  | returned (slot : OutSlot)
  /-- Unwinding divergence (cleanup handled by `UnwindDropPlan`). -/
  | unwound (slot : OutSlot)
  /-- Runtime safety fault: read uninit slot, leaked live value on raw first-write,
      or dropped/moved uninit slot. -/
  | faultUninitRead
  | faultFirstWriteLeak
  | faultInvalidDropOrMove
  deriving DecidableEq, Repr

/-- Big-step concrete operational semantics parameterized by a branch decision stream
    `oracle : List Bool`. Explicitly faults on ANY uninitialized read or first-write leak! -/
def evalOutStmt (slot : OutSlot) (oracle : List Bool) : OutStmt → (OutOutcome × List Bool)
  | .writeFull v =>
    match slot with
    | .uninit => (.cont (.val v), oracle)
    | .val _ => (.faultFirstWriteLeak, oracle)
  | .overwrite v =>
    match slot with
    | .val _ => (.cont (.val v), oracle)
    | .uninit => (.faultInvalidDropOrMove, oracle)
  | .read =>
    match slot with
    | .val v => (.cont (.val v), oracle)
    | .uninit => (.faultUninitRead, oracle)
  | .moveOut =>
    match slot with
    | .val _ => (.cont .uninit, oracle)
    | .uninit => (.faultInvalidDropOrMove, oracle)
  | .dropInPlace =>
    match slot with
    | .val _ => (.cont .uninit, oracle)
    | .uninit => (.faultInvalidDropOrMove, oracle)
  | .earlyReturn =>
    (.returned slot, oracle)
  | .divergeUnwind =>
    (.unwound slot, oracle)
  | .seq s1 s2 =>
    let (out1, oracle1) := evalOutStmt slot oracle s1
    match out1 with
    | .cont slot1 => evalOutStmt slot1 oracle1 s2
    | other => (other, oracle1)
  | .ite t e =>
    match oracle with
    | true :: rest => evalOutStmt slot rest t
    | false :: rest => evalOutStmt slot rest e
    | [] => evalOutStmt slot [] e

/-- Core inductive soundness theorem for `checkOutStmt`:
    from any abstract state agreeing with the concrete `OutSlot`, an accepted statement
    NEVER faults (`faultUninitRead`, `faultFirstWriteLeak`, `faultInvalidDropOrMove`),
    every early return leaves `OutSlot.val v`, and every fallthrough agrees with the
    post-abstract state `st'`. -/
theorem checkOutStmt_sound
    (stmt : OutStmt) (abs : AbsInit) (res : Option AbsInit)
    (slot : OutSlot) (oracle : List Bool)
    (hcheck : checkOutStmt abs stmt = some res)
    (hagree : Agrees abs slot) :
    let out := (evalOutStmt slot oracle stmt).1
    out ≠ .faultUninitRead ∧
    out ≠ .faultFirstWriteLeak ∧
    out ≠ .faultInvalidDropOrMove ∧
    (∀ s', out = .returned s' → ∃ v, s' = .val v) ∧
    (∀ s', out = .cont s' → ∃ abs', res = some abs' ∧ Agrees abs' s') := by
  induction stmt generalizing abs res slot oracle with
  | writeFull v =>
    cases abs <;> simp [checkOutStmt] at hcheck
    subst hcheck
    cases slot with
    | uninit =>
      simp [evalOutStmt, Agrees]
    | val _ =>
      simp [Agrees] at hagree
  | overwrite v =>
    cases abs <;> simp [checkOutStmt] at hcheck
    subst hcheck
    cases slot with
    | uninit =>
      simp [Agrees] at hagree
    | val _ =>
      simp [evalOutStmt, Agrees]
  | read =>
    cases abs <;> simp [checkOutStmt] at hcheck
    subst hcheck
    cases slot with
    | uninit =>
      simp [Agrees] at hagree
    | val _ =>
      simp [evalOutStmt, Agrees]
  | moveOut =>
    cases abs <;> simp [checkOutStmt] at hcheck
    subst hcheck
    cases slot with
    | uninit =>
      simp [Agrees] at hagree
    | val _ =>
      simp [evalOutStmt, Agrees]
  | dropInPlace =>
    cases abs <;> simp [checkOutStmt] at hcheck
    subst hcheck
    cases slot with
    | uninit =>
      simp [Agrees] at hagree
    | val _ =>
      simp [evalOutStmt, Agrees]
  | earlyReturn =>
    cases abs <;> simp [checkOutStmt] at hcheck
    subst hcheck
    cases slot with
    | uninit =>
      simp [Agrees] at hagree
    | val v =>
      simp [evalOutStmt]
  | divergeUnwind =>
    simp [checkOutStmt] at hcheck
    subst hcheck
    simp [evalOutStmt]
  | seq s1 s2 ih1 ih2 =>
    simp only [checkOutStmt] at hcheck
    cases hc1 : checkOutStmt abs s1 with
    | none => simp [hc1] at hcheck
    | some r1 =>
      simp only [hc1] at hcheck
      have h1 := ih1 abs r1 slot oracle hc1 hagree
      cases r1 with
      | none =>
        simp only [Option.some.injEq] at hcheck
        subst hcheck
        simp only [evalOutStmt]
        cases ho1 : (evalOutStmt slot oracle s1).1 with
        | cont slot1 =>
          have ⟨abs', hnone, _⟩ := h1.2.2.2.2 slot1 ho1
          cases hnone
        | returned s' =>
          refine ⟨by simp, by simp, by simp, ?_, ?_⟩
          · intro s'' heq
            cases heq
            exact h1.2.2.2.1 s' ho1
          · intro _ heq; cases heq
        | unwound _ =>
          refine ⟨by simp, by simp, by simp, ?_, ?_⟩
          · intro _ heq; cases heq
          · intro _ heq; cases heq
        | faultUninitRead => exact absurd ho1 h1.1
        | faultFirstWriteLeak => exact absurd ho1 h1.2.1
        | faultInvalidDropOrMove => exact absurd ho1 h1.2.2.1
      | some mid =>
        simp only [evalOutStmt]
        cases ho1 : (evalOutStmt slot oracle s1).1 with
        | cont slot1 =>
          have ⟨abs', heq, hmid⟩ := h1.2.2.2.2 slot1 ho1
          cases heq
          exact ih2 mid res slot1 (evalOutStmt slot oracle s1).2 hcheck hmid
        | returned s' =>
          refine ⟨by simp, by simp, by simp, ?_, ?_⟩
          · intro s'' heq
            cases heq
            exact h1.2.2.2.1 s' ho1
          · intro _ heq; cases heq
        | unwound _ =>
          refine ⟨by simp, by simp, by simp, ?_, ?_⟩
          · intro _ heq; cases heq
          · intro _ heq; cases heq
        | faultUninitRead => exact absurd ho1 h1.1
        | faultFirstWriteLeak => exact absurd ho1 h1.2.1
        | faultInvalidDropOrMove => exact absurd ho1 h1.2.2.1
  | ite t e iht ihe =>
    simp only [checkOutStmt] at hcheck
    cases ht : checkOutStmt abs t with
    | none => simp [ht] at hcheck
    | some rt =>
      cases he : checkOutStmt abs e with
      | none => simp [ht, he] at hcheck
      | some re =>
        simp only [ht, he] at hcheck
        have checkThen (o : List Bool) := iht abs rt slot o ht hagree
        have checkElse (o : List Bool) := ihe abs re slot o he hagree
        cases oracle with
        | nil =>
          simp only [evalOutStmt]
          have he' := checkElse []
          refine ⟨he'.1, he'.2.1, he'.2.2.1, he'.2.2.2.1, ?_⟩
          intro s' hcont
          have ⟨a', hre, hag⟩ := he'.2.2.2.2 s' hcont
          subst hre
          cases rt with
          | none =>
            simp only [Option.some.injEq] at hcheck
            subst hcheck
            exact ⟨a', rfl, hag⟩
          | some st1 =>
            by_cases h : st1 = a'
            · simp only [if_pos h, Option.some.injEq] at hcheck
              subst hcheck
              exact ⟨st1.meet a', rfl, agrees_meet_right hag⟩
            · simp [h] at hcheck
        | cons b rest =>
          cases b with
          | false =>
            simp only [evalOutStmt]
            have he' := checkElse rest
            refine ⟨he'.1, he'.2.1, he'.2.2.1, he'.2.2.2.1, ?_⟩
            intro s' hcont
            have ⟨a', hre, hag⟩ := he'.2.2.2.2 s' hcont
            subst hre
            cases rt with
            | none =>
              simp only [Option.some.injEq] at hcheck
              subst hcheck
              exact ⟨a', rfl, hag⟩
            | some st1 =>
              by_cases h : st1 = a'
              · simp only [if_pos h, Option.some.injEq] at hcheck
                subst hcheck
                exact ⟨st1.meet a', rfl, agrees_meet_right hag⟩
              · simp [h] at hcheck
          | true =>
            simp only [evalOutStmt]
            have ht' := checkThen rest
            refine ⟨ht'.1, ht'.2.1, ht'.2.2.1, ht'.2.2.2.1, ?_⟩
            intro s' hcont
            have ⟨a', hrt, hag⟩ := ht'.2.2.2.2 s' hcont
            subst hrt
            cases re with
            | none =>
              simp only [Option.some.injEq] at hcheck
              subst hcheck
              exact ⟨a', rfl, hag⟩
            | some st2 =>
              by_cases h : a' = st2
              · simp only [if_pos h, Option.some.injEq] at hcheck
                subst hcheck
                exact ⟨a'.meet st2, rfl, agrees_meet_left hag⟩
              · simp [h] at hcheck

/-- Master `&out T` Safety Theorem (`out_init_safety`):
    If `checkOutFn body = true`, then for EVERY branch oracle starting from `OutSlot.uninit`:
    (a) No load ever reads `OutSlot.uninit` (`out ≠ .faultUninitRead`).
    (b) Every raw first-write (`writeFull`, skipping `drop_in_place`) targets `OutSlot.uninit`
        and never leaks a live value (`out ≠ .faultFirstWriteLeak`).
    (c) Every normal return or fallthrough exit leaves the `&out T` slot initialized
        (`∃ v, slot' = OutSlot.val v`)! -/
theorem out_init_safety
    (body : OutStmt) (oracle : List Bool)
    (hok : checkOutFn body = true) :
    let out := (evalOutStmt .uninit oracle body).1
    out ≠ .faultUninitRead ∧
    out ≠ .faultFirstWriteLeak ∧
    out ≠ .faultInvalidDropOrMove ∧
    (∀ s', out = .returned s' → ∃ v, s' = .val v) ∧
    (∀ s', out = .cont s' → ∃ v, s' = .val v) := by
  unfold checkOutFn at hok
  cases hc : checkOutStmt .uninit body with
  | none => simp [hc] at hok
  | some res =>
    simp only [hc] at hok
    have hs := checkOutStmt_sound body .uninit res .uninit oracle hc trivial
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_⟩
    intro s' hcont
    have ⟨abs', hres, hag⟩ := hs.2.2.2.2 s' hcont
    subst hres
    have habs : abs' = .init := eq_of_beq hok
    subst habs
    cases s' with
    | uninit => simp [Agrees] at hag
    | val v => exact ⟨v, rfl⟩

end BlazeSafety
