/-!
# LinearitySafety — Machine-Checked Exact-Once Teardown for `#[blaze::linear]` & `DropWith<C>`

Formalizes Blaze's `#[blaze::linear]` ownership analysis and automatic `DropWith<C>`
elaboration across ALL five control-flow exit/transition kinds:
1. Normal scope exit,
2. Early `return`,
3. `?` error propagation,
4. Overwrite of a live linear slot (elaborated to `DropWith<C>` old value first),
5. Unwind cleanup ladder (elaborated `DropWith<C>` cleanup on panic!),
plus G3 **`BumpAlloc` POD elision** (`DropWithPlan::Elide`, 0 instructions for POD payloads
reclaimed in O(1) when the enclosing bump region resets).

Proves `linear_no_leak_no_double_drop`: every live non-POD linear resource is consumed or
torn down via `DropWith<C>` **exact-once** along every terminating execution path
(0 leaks, 0 double-drops!).

## Rust Source Correspondence
- `crates/blaze-flow-lower/src/linear.rs`:
  - `LinearKind` (`Dropped`, `Overwritten`, `Forgotten`, `DropWithMissing`, ...): lines 222–259
  - `LinearFacts::resolve_drop_with`: lines 210–217
- `crates/blaze-body-drops/src/facts.rs`:
  - `DropWithPlan` (`Normal`, `Elaborate`, `Elide`, `Structural`, `MissingContext`, `AmbiguousContext`):
    lines 191–212
- `crates/blaze-body-drops/src/elaborate.rs`:
  - `plan_drop` (`DropWithPlan::Elide` → `Plan::Remove`, `DropWithPlan::Elaborate` → `Plan::DropWith`):
    lines 551–610

Core Lean 4 only (no Mathlib, zero `sorry`, zero custom axioms).
-/

namespace BlazeSafety

/-- Unique identifier of a dynamically allocated linear resource instance. -/
abbrev ResourceId := Nat

/-- Resource teardown classification:
    - `nonPod`: requires exact-once explicit consumption or `DropWith<C>` teardown.
    - `bumpPod`: POD value inside a `#[blaze::bump_alloc]` region (G3 elision: 0 teardown calls;
      bulk-reclaimed when the enclosing bump region resets). -/
inductive ResourceKind where
  | nonPod
  | bumpPod
  deriving DecidableEq, Repr

/-- Per-resource accounting record in the operational trace. -/
structure ResourceLog where
  kind : ResourceKind
  consumeCount : Nat
  dropWithCount : Nat
  deriving DecidableEq, Repr

/-- Total teardown count (`consumeCount + dropWithCount`). -/
def ResourceLog.teardowns (r : ResourceLog) : Nat :=
  r.consumeCount + r.dropWithCount

/-- Runtime ownership slot for a single linear binding. -/
inductive LinSlot where
  | empty
  | holding (rid : ResourceId) (kind : ResourceKind)
  deriving DecidableEq, Repr

/-- Operational state tracking the linear binding slot and every allocated resource's log. -/
structure LinState where
  slot : LinSlot
  logs : List ResourceLog
  deriving DecidableEq, Repr

namespace LinState

/-- Initial state with empty slot and no allocated resources. -/
def init : LinState := { slot := .empty, logs := [] }

/-- Allocate a fresh resource of kind `k` with 0 consumes and 0 drops. -/
def allocResource (st : LinState) (k : ResourceKind) : (ResourceId × LinState) :=
  let rid := st.logs.length
  let entry : ResourceLog := { kind := k, consumeCount := 0, dropWithCount := 0 }
  (rid, { st with logs := st.logs ++ [entry] })

/-- Increment `consumeCount` for resource `rid`. -/
def recordConsume (st : LinState) (rid : ResourceId) : LinState :=
  { st with
    logs := st.logs.modify rid fun r => { r with consumeCount := r.consumeCount + 1 } }

/-- Increment `dropWithCount` for resource `rid` (elided to 0-op for `bumpPod` under G3!). -/
def recordDropWith (st : LinState) (rid : ResourceId) (k : ResourceKind) : LinState :=
  match k with
  | .nonPod =>
    { st with
      logs := st.logs.modify rid fun r => { r with dropWithCount := r.dropWithCount + 1 } }
  | .bumpPod =>
    -- G3 (`DropWithPlan::Elide`): 0 instructions emitted for BumpAlloc POD payloads!
    st

/-- Invariant holding at EVERY intermediate program point:
    - If `slot = .holding rid k`, then `logs[rid]? = some r` with `r.kind = k` and
      `r.teardowns = 0` (the currently live resource has NOT yet been consumed or dropped),
      and EVERY OTHER non-POD resource `j ≠ rid` has `teardowns = 1`!
    - If `slot = .empty`, then EVERY non-POD resource in `logs` has `teardowns = 1`! -/
def Inv (st : LinState) : Prop :=
  match st.slot with
  | .empty =>
    ∀ (i : ResourceId) (r : ResourceLog),
      st.logs[i]? = some r → r.kind = .nonPod → r.teardowns = 1
  | .holding rid k =>
    (∃ r, st.logs[rid]? = some r ∧ r.kind = k ∧ r.teardowns = 0) ∧
    (∀ (i : ResourceId) (r : ResourceLog),
      i ≠ rid → st.logs[i]? = some r → r.kind = .nonPod → r.teardowns = 1)

/-- Post-termination exact-once property: EVERY allocated non-POD linear resource was
    consumed or dropped via `DropWith<C>` EXACTLY ONCE (`teardowns = 1`)! -/
def AllNonPodExactOnce (st : LinState) : Prop :=
  ∀ (i : ResourceId) (r : ResourceLog),
    st.logs[i]? = some r → r.kind = .nonPod → r.teardowns = 1

/-- G3 BumpAlloc POD elision property: ZERO `DropWith` calls were emitted for any `bumpPod` resource. -/
def BumpPodZeroDrops (st : LinState) : Prop :=
  ∀ (i : ResourceId) (r : ResourceLog),
    st.logs[i]? = some r → r.kind = .bumpPod → r.dropWithCount = 0

theorem init_inv : Inv init := by
  intro i r h
  simp [init] at h

theorem init_zero_pod : BumpPodZeroDrops init := by
  intro i r h
  simp [init] at h

end LinState

/-- Control-flow termination reason for a function body with linear resources. -/
inductive ExitKind where
  | normalExit
  | earlyReturn
  | tryQuestionMark
  | unwind
  deriving DecidableEq, Repr

/-- Elaborated statement language covering normal exit, early `return`, `?` propagation,
    overwrite, explicit consumption, branching, and unwinding. -/
inductive LinStmt where
  /-- Allocate a fresh linear resource of kind `k` into the slot (elaboration drops any
      previously live value first via `DropWith<C>` before overwriting!). -/
  | makeOrOverwrite (k : ResourceKind)
  /-- Explicitly consume the live linear resource (e.g. `handle.close()` / return ownership). -/
  | consume
  /-- Branch on runtime oracle. -/
  | ite (t e : LinStmt)
  /-- Sequential composition. -/
  | seq (s1 s2 : LinStmt)
  /-- Terminate via early `return`, `?` error exit, or `unwind` — elaborated with
      automatic `DropWith<C>` cleanup (or G3 `Elide` for `bumpPod`) if the slot is live! -/
  | exitWith (why : ExitKind)
  deriving DecidableEq, Repr

/-- Elaborated drop-at-boundary helper: if `st.slot` holds a live resource `(rid, k)`,
    run `DropWith<C>` (or G3 0-op elision for `bumpPod`) and clear the slot to `.empty`. -/
def elabDropIfLive (st : LinState) : LinState :=
  match st.slot with
  | .empty => st
  | .holding rid k => { (st.recordDropWith rid k) with slot := .empty }

/-- Concrete execution outcome of an elaborated `LinStmt`. -/
inductive LinOutcome where
  | cont (st : LinState)
  | exited (why : ExitKind) (st : LinState)
  | faultConsumeEmpty
  deriving DecidableEq, Repr

/-- Operational semantics of an elaborated `LinStmt` with automatic `DropWith<C>` cleanup
    on overwrite, early return, `?`, unwind, and scope exit (plus G3 `bumpPod` elision). -/
def evalLinStmt (st : LinState) (oracle : List Bool) : LinStmt → (LinOutcome × List Bool)
  | .makeOrOverwrite k =>
    -- Overwrite elaboration: if slot is currently live, run `DropWith<C>` first (0-op for bumpPod)!
    let stDropped := elabDropIfLive st
    let (rid, stAlloc) := stDropped.allocResource k
    (.cont { stAlloc with slot := .holding rid k }, oracle)
  | .consume =>
    match st.slot with
    | .empty => (.faultConsumeEmpty, oracle)
    | .holding rid _ =>
      (.cont { (st.recordConsume rid) with slot := .empty }, oracle)
  | .exitWith why =>
    -- Early return / `?` / unwind elaboration: run `DropWith<C>` if live (0-op for bumpPod)!
    (.exited why (elabDropIfLive st), oracle)
  | .seq s1 s2 =>
    let (o1, oracle1) := evalLinStmt st oracle s1
    match o1 with
    | .cont st1 => evalLinStmt st1 oracle1 s2
    | other => (other, oracle1)
  | .ite t e =>
    match oracle with
    | true :: rest => evalLinStmt st rest t
    | false :: rest => evalLinStmt st rest e
    | [] => evalLinStmt st [] e

/-- Whole-body execution including elaborated normal scope-exit cleanup. -/
def evalLinBody (body : LinStmt) (oracle : List Bool) : LinOutcome :=
  match (evalLinStmt LinState.init oracle body).1 with
  | .cont st => .exited .normalExit (elabDropIfLive st)
  | .exited why st => .exited why st
  | .faultConsumeEmpty => .faultConsumeEmpty

/-- Static linear liveness tracker (matches `blaze-flow-lower::linear.rs` forward analysis).
    `false` = empty / consumed; `true` = definitely live (`consume` is legal).
    Note: `makeOrOverwrite` and `exitWith` are elaborated with drop-flag / `DropWith<C>` so
    they are sound from both live and empty states; `consume` requires definitely live (`true`). -/
def checkLinStmt (live : Bool) : LinStmt → Option (Option Bool)
  | .makeOrOverwrite _ => some (some true)
  | .consume => if live then some (some false) else none
  | .exitWith _ => some none
  | .seq s1 s2 =>
    match checkLinStmt live s1 with
    | none => none
    | some none => some none
    | some (some mid) => checkLinStmt mid s2
  | .ite t e =>
    match checkLinStmt live t, checkLinStmt live e with
    | none, _ | _, none => none
    | some none, some none => some none
    | some (some l1), some none => some (some l1)
    | some none, some (some l2) => some (some l2)
    | some (some l1), some (some l2) =>
      -- Conservative join: only definitely live if BOTH branches leave it live!
      some (some (l1 && l2))

/-- Agreement between static `live` flag and runtime `LinSlot`:
    if static analysis says `live = true`, runtime slot MUST be `.holding _ _`. -/
def LinAgrees (live : Bool) (slot : LinSlot) : Prop :=
  live = true → ∃ rid k, slot = .holding rid k

private theorem getElem?_modify_eq' {α : Type} (xs : List α) (i : Nat) (f : α → α) :
    (xs.modify i f)[i]? = (xs[i]?).map f := by
  simp

private theorem getElem?_modify_ne' {α : Type} (xs : List α) (i j : Nat) (f : α → α) (hne : j ≠ i) :
    (xs.modify i f)[j]? = xs[j]? := by
  simp [hne.symm]

private theorem elabDropIfLive_preserves {st : LinState}
    (hinv : st.Inv) (hpod : st.BumpPodZeroDrops) :
    (elabDropIfLive st).Inv ∧
    (elabDropIfLive st).slot = .empty ∧
    (elabDropIfLive st).AllNonPodExactOnce ∧
    (elabDropIfLive st).BumpPodZeroDrops := by
  cases hsl : st.slot with
  | empty =>
    simp only [elabDropIfLive, hsl]
    rw [LinState.Inv, hsl] at hinv
    exact ⟨by simpa [LinState.Inv, hsl] using hinv, trivial, hinv, hpod⟩
  | holding rid k =>
    simp only [elabDropIfLive, hsl]
    rw [LinState.Inv, hsl] at hinv
    rcases hinv with ⟨⟨r0, hget0, hk0, htd0⟩, hother⟩
    cases k with
    | bumpPod =>
      simp only [LinState.recordDropWith]
      have hall : ∀ (i : ResourceId) (r : ResourceLog),
          st.logs[i]? = some r → r.kind = .nonPod → r.teardowns = 1 := by
        intro i r hget hnp
        by_cases heq : i = rid
        · subst heq
          rw [hget0] at hget
          cases hget
          rw [hk0] at hnp
          cases hnp
        · exact hother i r heq hget hnp
      exact ⟨by simpa [LinState.Inv] using hall, trivial, hall, hpod⟩
    | nonPod =>
      simp only [LinState.recordDropWith]
      have hall : ∀ (i : ResourceId) (r : ResourceLog),
          (st.logs.modify rid fun r => { r with dropWithCount := r.dropWithCount + 1 })[i]? = some r →
          r.kind = .nonPod → r.teardowns = 1 := by
        intro i r hget hnp
        by_cases heq : i = rid
        · subst heq
          rw [getElem?_modify_eq', hget0] at hget
          simp only [Option.map_some, Option.some.injEq] at hget
          subst hget
          simp only [ResourceLog.teardowns] at htd0 ⊢
          omega
        · rw [getElem?_modify_ne' _ _ _ _ heq] at hget
          exact hother i r heq hget hnp
      have hpod' : ∀ (i : ResourceId) (r : ResourceLog),
          (st.logs.modify rid fun r => { r with dropWithCount := r.dropWithCount + 1 })[i]? = some r →
          r.kind = .bumpPod → r.dropWithCount = 0 := by
        intro i r hget hbp
        by_cases heq : i = rid
        · subst heq
          rw [getElem?_modify_eq', hget0] at hget
          simp only [Option.map_some, Option.some.injEq] at hget
          subst hget
          simp [hk0] at hbp
        · rw [getElem?_modify_ne' _ _ _ _ heq] at hget
          exact hpod i r hget hbp
      exact ⟨by simpa [LinState.Inv] using hall, trivial, hall, hpod'⟩

private theorem evalLinStmt_sound
    (stmt : LinStmt) (live : Bool) (res : Option Bool)
    (st : LinState) (oracle : List Bool)
    (hcheck : checkLinStmt live stmt = some res)
    (hinv : st.Inv) (hpod : st.BumpPodZeroDrops) (hagree : LinAgrees live st.slot) :
    let out := (evalLinStmt st oracle stmt).1
    out ≠ .faultConsumeEmpty ∧
    (∀ why st', out = .exited why st' → st'.AllNonPodExactOnce ∧ st'.BumpPodZeroDrops) ∧
    (∀ st', out = .cont st' →
      st'.Inv ∧ st'.BumpPodZeroDrops ∧ ∃ live', res = some live' ∧ LinAgrees live' st'.slot) := by
  induction stmt generalizing live res st oracle with
  | makeOrOverwrite k =>
    simp [checkLinStmt] at hcheck
    subst hcheck
    have ⟨_, _, hall, hpod1⟩ := elabDropIfLive_preserves hinv hpod
    simp only [evalLinStmt, LinState.allocResource]
    refine ⟨by simp, (fun _ _ h => by cases h), ?_⟩
    intro st' hcont
    cases hcont
    refine ⟨?_, ?_, true, rfl, fun _ => ⟨(elabDropIfLive st).logs.length, k, rfl⟩⟩
    · simp only [LinState.Inv]
      constructor
      · refine ⟨{ kind := k, consumeCount := 0, dropWithCount := 0 }, ?_, rfl, rfl⟩
        simp
      · intro i r hne hget hnp
        by_cases hlt : i < (elabDropIfLive st).logs.length
        · rw [List.getElem?_append_left hlt] at hget
          exact hall i r hget hnp
        · have hge : (elabDropIfLive st).logs.length ≤ i := Nat.le_of_not_lt hlt
          rw [List.getElem?_append_right hge] at hget
          have hgt : (elabDropIfLive st).logs.length < i := Nat.lt_of_le_of_ne hge (Ne.symm hne)
          cases hsub : i - (elabDropIfLive st).logs.length with
          | zero => exact absurd (Nat.sub_eq_zero_iff_le.mp hsub) (Nat.not_le_of_gt hgt)
          | succ m => simp [hsub] at hget
    · intro i r hget hbp
      by_cases hlt : i < (elabDropIfLive st).logs.length
      · rw [List.getElem?_append_left hlt] at hget
        exact hpod1 i r hget hbp
      · have hge : (elabDropIfLive st).logs.length ≤ i := Nat.le_of_not_lt hlt
        rw [List.getElem?_append_right hge] at hget
        cases hsub : i - (elabDropIfLive st).logs.length with
        | zero =>
          simp [hsub] at hget
          subst hget
          rfl
        | succ m => simp [hsub] at hget
  | consume =>
    cases live with
    | false => simp [checkLinStmt] at hcheck
    | true =>
      simp [checkLinStmt] at hcheck
      subst hcheck
      rcases hagree rfl with ⟨rid, k, hsl⟩
      rw [LinState.Inv, hsl] at hinv
      rcases hinv with ⟨⟨r0, hget0, hk0, htd0⟩, hother⟩
      simp only [evalLinStmt, hsl, LinState.recordConsume]
      refine ⟨by simp, (fun _ _ h => by cases h), ?_⟩
      intro st' hcont
      cases hcont
      refine ⟨?_, ?_, false, rfl, fun h => by cases h⟩
      · intro i r hget hnp
        by_cases heq : i = rid
        · subst heq
          rw [getElem?_modify_eq', hget0] at hget
          simp only [Option.map_some, Option.some.injEq] at hget
          subst hget
          simp only [ResourceLog.teardowns] at htd0 ⊢
          omega
        · rw [getElem?_modify_ne' _ _ _ _ heq] at hget
          exact hother i r heq hget hnp
      · intro i r hget hbp
        by_cases heq : i = rid
        · subst heq
          rw [getElem?_modify_eq', hget0] at hget
          simp only [Option.map_some, Option.some.injEq] at hget
          subst hget
          exact hpod i r0 hget0 (by simpa using hbp)
        · rw [getElem?_modify_ne' _ _ _ _ heq] at hget
          exact hpod i r hget hbp
  | exitWith why =>
    simp [checkLinStmt] at hcheck
    subst hcheck
    have ⟨_, _, hall, hpod1⟩ := elabDropIfLive_preserves hinv hpod
    simp only [evalLinStmt]
    refine ⟨by simp, ?_, fun _ h => by cases h⟩
    intro _ st' hex
    cases hex
    exact ⟨hall, hpod1⟩
  | seq s1 s2 ih1 ih2 =>
    simp only [checkLinStmt] at hcheck
    cases hc1 : checkLinStmt live s1 with
    | none => simp [hc1] at hcheck
    | some r1 =>
      simp only [hc1] at hcheck
      have h1 := ih1 live r1 st oracle hc1 hinv hpod hagree
      cases r1 with
      | none =>
        simp only [Option.some.injEq] at hcheck
        subst hcheck
        simp only [evalLinStmt]
        cases ho1 : (evalLinStmt st oracle s1).1 with
        | cont st1 =>
          have ⟨_, _, _, hnone, _⟩ := h1.2.2 st1 ho1
          cases hnone
        | exited why st1 =>
          refine ⟨by simp, ?_, fun _ h => by cases h⟩
          intro _ st' hex
          cases hex
          exact h1.2.1 why st1 ho1
        | faultConsumeEmpty => exact absurd ho1 h1.1
      | some mid =>
        simp only [evalLinStmt]
        cases ho1 : (evalLinStmt st oracle s1).1 with
        | cont st1 =>
          have ⟨hinv1, hpod1, l', heq, hag1⟩ := h1.2.2 st1 ho1
          cases heq
          exact ih2 mid res st1 (evalLinStmt st oracle s1).2 hcheck hinv1 hpod1 hag1
        | exited why st1 =>
          refine ⟨by simp, ?_, fun _ h => by cases h⟩
          intro _ st' hex
          cases hex
          exact h1.2.1 why st1 ho1
        | faultConsumeEmpty => exact absurd ho1 h1.1
  | ite t e iht ihe =>
    simp only [checkLinStmt] at hcheck
    cases ht : checkLinStmt live t with
    | none => simp [ht] at hcheck
    | some rt =>
      cases he : checkLinStmt live e with
      | none => simp [ht, he] at hcheck
      | some re =>
        simp only [ht, he] at hcheck
        have checkT (o : List Bool) := iht live rt st o ht hinv hpod hagree
        have checkE (o : List Bool) := ihe live re st o he hinv hpod hagree
        cases oracle with
        | nil =>
          simp only [evalLinStmt]
          have he' := checkE []
          refine ⟨he'.1, he'.2.1, ?_⟩
          intro st' hcont
          have ⟨hinv', hpod', l', hre, hag'⟩ := he'.2.2 st' hcont
          subst hre
          cases rt with
          | none =>
            simp only [Option.some.injEq] at hcheck
            subst hcheck
            exact ⟨hinv', hpod', l', rfl, hag'⟩
          | some l1 =>
            simp only [Option.some.injEq] at hcheck
            subst hcheck
            refine ⟨hinv', hpod', l1 && l', rfl, ?_⟩
            intro hand
            rw [Bool.and_eq_true] at hand
            exact hag' hand.2
        | cons b rest =>
          cases b with
          | false =>
            simp only [evalLinStmt]
            have he' := checkE rest
            refine ⟨he'.1, he'.2.1, ?_⟩
            intro st' hcont
            have ⟨hinv', hpod', l', hre, hag'⟩ := he'.2.2 st' hcont
            subst hre
            cases rt with
            | none =>
              simp only [Option.some.injEq] at hcheck
              subst hcheck
              exact ⟨hinv', hpod', l', rfl, hag'⟩
            | some l1 =>
              simp only [Option.some.injEq] at hcheck
              subst hcheck
              refine ⟨hinv', hpod', l1 && l', rfl, ?_⟩
              intro hand
              rw [Bool.and_eq_true] at hand
              exact hag' hand.2
          | true =>
            simp only [evalLinStmt]
            have ht' := checkT rest
            refine ⟨ht'.1, ht'.2.1, ?_⟩
            intro st' hcont
            have ⟨hinv', hpod', l', hrt, hag'⟩ := ht'.2.2 st' hcont
            subst hrt
            cases re with
            | none =>
              simp only [Option.some.injEq] at hcheck
              subst hcheck
              exact ⟨hinv', hpod', l', rfl, hag'⟩
            | some l2 =>
              simp only [Option.some.injEq] at hcheck
              subst hcheck
              refine ⟨hinv', hpod', l' && l2, rfl, ?_⟩
              intro hand
              rw [Bool.and_eq_true] at hand
              exact hag' hand.1

/-- Master Exact-Once Teardown Theorem (`linear_no_leak_no_double_drop`):
    For EVERY checked & `DropWith<C>`-elaborated function body and EVERY branch oracle,
    execution never faults on an empty consume and terminates (via normal exit, early
    return, `?` propagation, or unwind) with:
    1. Every allocated non-POD `#[blaze::linear]` resource having
       `consumeCount + dropWithCount = 1` (ZERO leaks, ZERO double-drops!), AND
    2. Every `BumpAlloc` POD resource (`ResourceKind.bumpPod`, G3 elision) having
       `dropWithCount = 0` (ZERO teardown calls emitted!). -/
theorem linear_no_leak_no_double_drop
    (body : LinStmt) (oracle : List Bool)
    (hok : (checkLinStmt false body).isSome = true) :
    ∃ why finalSt,
      evalLinBody body oracle = .exited why finalSt ∧
      finalSt.AllNonPodExactOnce ∧
      finalSt.BumpPodZeroDrops := by
  cases hc : checkLinStmt false body with
  | none => simp [hc] at hok
  | some res =>
    have hs := evalLinStmt_sound body false res LinState.init oracle hc
      LinState.init_inv LinState.init_zero_pod (fun h => by cases h)
    unfold evalLinBody
    cases ho : (evalLinStmt LinState.init oracle body).1 with
    | faultConsumeEmpty => exact absurd ho hs.1
    | exited why st =>
      have ⟨hall, hpod⟩ := hs.2.1 why st ho
      exact ⟨why, st, rfl, hall, hpod⟩
    | cont st =>
      have ⟨hinv, hpod, _, _, _⟩ := hs.2.2 st ho
      have ⟨_, _, hall, hpod'⟩ := elabDropIfLive_preserves hinv hpod
      exact ⟨.normalExit, elabDropIfLive st, rfl, hall, hpod'⟩

end BlazeSafety
