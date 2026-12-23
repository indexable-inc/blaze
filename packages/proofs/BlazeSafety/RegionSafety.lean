/-!
# RegionSafety — Machine-Checked Temporal Memory Safety for Blaze Lexical Regions

Formalizes Blaze's lexically-scoped region stack (`RegionDepth`), region-tagged heap
allocations, container-transitive region provenance (`valMaxDepth` across scalars,
direct references, structs/tuples/enums, closure captures, and `dyn Trait` coercions),
and Blaze's G1 outlives & `RegionEscape` rules.

Proves that any well-typed execution under `RegionEscape` + G1 NEVER dereferences a
freed or reset region — even across arbitrarily nested `region tmp` scopes!

## Rust Source Correspondence
- `crates/blaze-typeck/src/rules/using_regions.rs`:
  - `region_depth`: lines 187–195 (`0` = caller/root, `1 + pos` = local region stack)
  - `ExitBlock` escape rejection & LIFO `pop_region`: lines 538–581
  - `Return` / `Break` / `Assign` escape checks: lines 738–776
  - `check_mut_call_arg_regions` (shorter-lived arg into longer-lived receiver): lines 1090–1142
  - G1 receiver-owner binding & outlives check (`region_depth > recv_depth`): lines 1181–1301
- `crates/blaze-typeck/src/rules/region_escape.rs`:
  - `RegionEnv` (`push_region`, `pop_region`, active stack): lines 182–256
  - `check_region_block` (`AssignToBinding`, `CaptureInClosure`, `SendAcrossThread`, `result`):
    lines 266–402

Core Lean 4 only (no Mathlib, zero `sorry`, zero custom axioms).
-/

namespace BlazeSafety

/-- Lexical region nesting depth (`0` = caller/function root, `1, 2, ...` = nested `region` scopes). -/
abbrev RegionDepth := Nat

/-- Heap block identifier. -/
abbrev BlockId := Nat

/-- Local variable slot identifier. -/
abbrev VarId := Nat

/-- Runtime value carrying exact region provenance across ALL Safe-Core value forms:
    scalars, region-tagged pointers, aggregate containers (struct/tuple/enum),
    captured closure environments, and `dyn Trait` existential objects. -/
inductive RegionVal where
  | scalar (n : BitVec 64)
  | ptr (bid : BlockId) (ownerDepth : RegionDepth)
  | aggregate (fields : List RegionVal)
  | closure (env : List RegionVal)
  | dynObj (payload : RegionVal)

mutual
  /-- Transitive maximum region depth referenced anywhere inside a `RegionVal`. -/
  def RegionVal.maxDepth : RegionVal → RegionDepth
    | .scalar _ => 0
    | .ptr _ d => d
    | .aggregate fs => RegionVal.maxDepthList fs
    | .closure env => RegionVal.maxDepthList env
    | .dynObj p => p.maxDepth

  /-- Transitive maximum region depth across a list of `RegionVal`s. -/
  def RegionVal.maxDepthList : List RegionVal → RegionDepth
    | [] => 0
    | v :: vs => max v.maxDepth (RegionVal.maxDepthList vs)
end

mutual
  /-- Every pointer nested anywhere inside `v` points to a currently live block whose
      `ownerDepth` matches the recorded depth and is `≤ maxD`. -/
  def RegionVal.allPtrsValid (liveAt : BlockId → RegionDepth → Prop) (maxD : RegionDepth) :
      RegionVal → Prop
    | .scalar _ => True
    | .ptr bid d => d ≤ maxD ∧ liveAt bid d
    | .aggregate fs => RegionVal.allPtrsValidList liveAt maxD fs
    | .closure env => RegionVal.allPtrsValidList liveAt maxD env
    | .dynObj p => p.allPtrsValid liveAt maxD

  /-- Pointwise `allPtrsValid` across a list of `RegionVal`s. -/
  def RegionVal.allPtrsValidList (liveAt : BlockId → RegionDepth → Prop) (maxD : RegionDepth) :
      List RegionVal → Prop
    | [] => True
    | v :: vs => v.allPtrsValid liveAt maxD ∧ RegionVal.allPtrsValidList liveAt maxD vs
end

mutual
  theorem RegionVal.allPtrsValid_mono_depth
      {liveAt : BlockId → RegionDepth → Prop} {d1 d2 : RegionDepth} (hle : d1 ≤ d2) :
      ∀ (v : RegionVal), v.allPtrsValid liveAt d1 → v.allPtrsValid liveAt d2
    | .scalar _, _ => trivial
    | .ptr _ _, hv => ⟨Nat.le_trans hv.1 hle, hv.2⟩
    | .aggregate fs, hv => RegionVal.allPtrsValidList_mono_depth hle fs hv
    | .closure env, hv => RegionVal.allPtrsValidList_mono_depth hle env hv
    | .dynObj p, hv => RegionVal.allPtrsValid_mono_depth hle p hv

  theorem RegionVal.allPtrsValidList_mono_depth
      {liveAt : BlockId → RegionDepth → Prop} {d1 d2 : RegionDepth} (hle : d1 ≤ d2) :
      ∀ (vs : List RegionVal), RegionVal.allPtrsValidList liveAt d1 vs →
        RegionVal.allPtrsValidList liveAt d2 vs
    | [], _ => trivial
    | v :: rest, hvs =>
      ⟨RegionVal.allPtrsValid_mono_depth hle v hvs.1,
       RegionVal.allPtrsValidList_mono_depth hle rest hvs.2⟩
end

mutual
  theorem RegionVal.allPtrsValid_mono_live
      {live1 live2 : BlockId → RegionDepth → Prop} {maxD : RegionDepth}
      (hmono : ∀ bid d, d ≤ maxD → live1 bid d → live2 bid d) :
      ∀ (v : RegionVal), v.allPtrsValid live1 maxD → v.allPtrsValid live2 maxD
    | .scalar _, _ => trivial
    | .ptr bid d, hv => ⟨hv.1, hmono bid d hv.1 hv.2⟩
    | .aggregate fs, hv => RegionVal.allPtrsValidList_mono_live hmono fs hv
    | .closure env, hv => RegionVal.allPtrsValidList_mono_live hmono env hv
    | .dynObj p, hv => RegionVal.allPtrsValid_mono_live hmono p hv

  theorem RegionVal.allPtrsValidList_mono_live
      {live1 live2 : BlockId → RegionDepth → Prop} {maxD : RegionDepth}
      (hmono : ∀ bid d, d ≤ maxD → live1 bid d → live2 bid d) :
      ∀ (vs : List RegionVal), RegionVal.allPtrsValidList live1 maxD vs →
        RegionVal.allPtrsValidList live2 maxD vs
    | [], _ => trivial
    | v :: rest, hvs =>
      ⟨RegionVal.allPtrsValid_mono_live hmono v hvs.1,
       RegionVal.allPtrsValidList_mono_live hmono rest hvs.2⟩
end

mutual
  theorem RegionVal.allPtrsValid_tighten
      {liveAt : BlockId → RegionDepth → Prop} {d1 d2 : RegionDepth} :
      ∀ (v : RegionVal), v.allPtrsValid liveAt d1 → v.maxDepth ≤ d2 → v.allPtrsValid liveAt d2
    | .scalar _, _, _ => trivial
    | .ptr _ _, hv, hmd => ⟨hmd, hv.2⟩
    | .aggregate fs, hv, hmd => RegionVal.allPtrsValidList_tighten fs hv hmd
    | .closure env, hv, hmd => RegionVal.allPtrsValidList_tighten env hv hmd
    | .dynObj p, hv, hmd => RegionVal.allPtrsValid_tighten p hv hmd

  theorem RegionVal.allPtrsValidList_tighten
      {liveAt : BlockId → RegionDepth → Prop} {d1 d2 : RegionDepth} :
      ∀ (vs : List RegionVal), RegionVal.allPtrsValidList liveAt d1 vs →
        RegionVal.maxDepthList vs ≤ d2 → RegionVal.allPtrsValidList liveAt d2 vs
    | [], _, _ => trivial
    | v :: rest, hvs, hmd =>
      ⟨RegionVal.allPtrsValid_tighten v hvs.1 (Nat.le_trans (Nat.le_max_left _ _) hmd),
       RegionVal.allPtrsValidList_tighten rest hvs.2 (Nat.le_trans (Nat.le_max_right _ _) hmd)⟩
end

/-- One region-owned heap block. -/
structure RegionBlock where
  ownerDepth : RegionDepth
  live : Bool
  payload : RegionVal

/-- One local binding declared at scope depth `declDepth`. -/
structure LocalBinding where
  declDepth : RegionDepth
  val : RegionVal

/-- Operational state of Blaze's lexically-scoped region machine. -/
structure RegionState where
  /-- Current active region stack depth (`0` = caller root; `d > 0` = `d` nested local regions). -/
  curDepth : RegionDepth
  /-- Allocated heap blocks indexed by `BlockId`. -/
  heap : List RegionBlock
  /-- Local variable environment. -/
  locals : List (VarId × LocalBinding)

namespace RegionState

/-- `liveAt st bid d` holds iff `bid` is a valid, live heap block owned by region depth `d`. -/
def liveAt (st : RegionState) (bid : BlockId) (d : RegionDepth) : Prop :=
  ∃ blk, st.heap[bid]? = some blk ∧ blk.live = true ∧ blk.ownerDepth = d

/-- Whether block `bid` is currently live (not freed/reset). -/
def isBlockLive (st : RegionState) (bid : BlockId) : Prop :=
  ∃ blk, st.heap[bid]? = some blk ∧ blk.live = true

/-- Machine invariant preserved by every Blaze `RegionEscape` + G1 well-typed operation:
    1. Every live heap block has `ownerDepth ≤ curDepth` and its payload contains only pointers
       to live blocks of depth `≤ ownerDepth` (no shorter-lived value inside a longer-lived block!).
    2. Every local variable binding declared at `declDepth` satisfies `declDepth ≤ curDepth` and
       its value contains only pointers to live blocks of depth `≤ declDepth`. -/
structure WellFormed (st : RegionState) : Prop where
  heap_wf :
    ∀ (bid : BlockId) (blk : RegionBlock),
      st.heap[bid]? = some blk →
      blk.live = true →
      blk.ownerDepth ≤ st.curDepth ∧
      blk.payload.allPtrsValid st.liveAt blk.ownerDepth
  locals_wf :
    ∀ entry ∈ st.locals,
      entry.2.declDepth ≤ st.curDepth ∧
      entry.2.val.allPtrsValid st.liveAt entry.2.declDepth

/-- Empty initial state at caller root depth `0`. -/
def init : RegionState := { curDepth := 0, heap := [], locals := [] }

theorem init_wf : WellFormed init := by
  constructor
  · intro bid blk h
    simp [init] at h
  · intro entry h
    simp [init] at h

/-- Enter a new nested `region tmp` scope (`curDepth ↦ curDepth + 1`). -/
def enterRegion (st : RegionState) : RegionState :=
  { st with curDepth := st.curDepth + 1 }

/-- Bulk-reset/free every heap block owned by `curDepth` and pop locals of `curDepth` on
    exiting a `region tmp` block (`curDepth ↦ curDepth - 1`). -/
def exitRegion (st : RegionState) : RegionState :=
  { curDepth := st.curDepth - 1
    heap := st.heap.map fun blk =>
      if blk.ownerDepth == st.curDepth then { blk with live := false } else blk
    locals := st.locals.filter fun entry => decide (entry.2.declDepth < st.curDepth) }

/-- Allocate a new block at `allocDepth` holding `initVal` and bind its pointer to `var` at
    `curDepth`. -/
def allocBlock (st : RegionState) (var : VarId) (allocDepth : RegionDepth) (initVal : RegionVal) :
    RegionState :=
  let bid := st.heap.length
  let newBlk : RegionBlock := { ownerDepth := allocDepth, live := true, payload := initVal }
  { curDepth := st.curDepth
    heap := st.heap ++ [newBlk]
    locals := (var, { declDepth := st.curDepth, val := .ptr bid allocDepth }) :: st.locals }

/-- Mutate existing heap block `bid` by storing `newVal` (models `a.push(val)` / `*outer = val`). -/
def writeBlock (st : RegionState) (bid : BlockId) (newVal : RegionVal) : RegionState :=
  { st with
    heap := st.heap.modify bid fun blk => { blk with payload := newVal } }

/-- Update existing local binding `var` with `newVal`. -/
def writeLocal (st : RegionState) (var : VarId) (newVal : RegionVal) : RegionState :=
  { st with
    locals := st.locals.map fun entry =>
      if entry.1 == var then (entry.1, { entry.2 with val := newVal }) else entry }

end RegionState

/-- Well-typed operational steps enforced by Blaze's `using_regions.rs` (G1) & `region_escape.rs`. -/
inductive RegionStep : RegionState → RegionState → Prop where
  /-- Entering a nested `region tmp = Arena::new();` scope. -/
  | enter (st : RegionState) :
      RegionStep st st.enterRegion
  /-- Exiting a nested `region tmp` scope with return value `retVal`:
      `RegionEscape` rule requires `retVal.maxDepth < st.curDepth` (strictly outlives popped region!). -/
  | exit (st : RegionState) (retVal : RegionVal) (hpos : 0 < st.curDepth)
      (hval : retVal.allPtrsValid st.liveAt st.curDepth)
      (hnoesc : retVal.maxDepth < st.curDepth) :
      RegionStep st st.exitRegion
  /-- Allocating in active region `allocDepth ≤ st.curDepth` with payload `initVal`
      whose pointers all outlive `allocDepth` (`initVal.maxDepth ≤ allocDepth`). -/
  | alloc (st : RegionState) (var : VarId) (allocDepth : RegionDepth) (initVal : RegionVal)
      (hactive : allocDepth ≤ st.curDepth)
      (hvalid : initVal.allPtrsValid st.liveAt st.curDepth)
      (houtlives : initVal.maxDepth ≤ allocDepth) :
      RegionStep st (st.allocBlock var allocDepth initVal)
  /-- G1 mutating call / heap store (`a.push(newVal)`):
      Target block `bid` is live at `recvDepth`, and G1 enforces `newVal.maxDepth ≤ recvDepth`
      (shorter-lived local region values CANNOT be pushed into a longer-lived receiver!). -/
  | mutPush (st : RegionState) (bid : BlockId) (recvDepth : RegionDepth) (newVal : RegionVal)
      (hlive : st.liveAt bid recvDepth)
      (hvalid : newVal.allPtrsValid st.liveAt st.curDepth)
      (hg1 : newVal.maxDepth ≤ recvDepth) :
      RegionStep st (st.writeBlock bid newVal)
  /-- Local variable assignment (`outer = newVal`):
      `RegionEscape` enforces `newVal.maxDepth ≤ declDepth` for every binding named `var`. -/
  | assign (st : RegionState) (var : VarId) (newVal : RegionVal)
      (hvalid : newVal.allPtrsValid st.liveAt st.curDepth)
      (hnoesc : ∀ entry ∈ st.locals, entry.1 = var → newVal.maxDepth ≤ entry.2.declDepth) :
      RegionStep st (st.writeLocal var newVal)

/-- Multi-step reflexive-transitive closure of `RegionStep`. -/
inductive RegionSteps : RegionState → RegionState → Prop where
  | refl (st : RegionState) : RegionSteps st st
  | tail {s1 s2 s3 : RegionState} : RegionSteps s1 s2 → RegionStep s2 s3 → RegionSteps s1 s3

private theorem getElem?_modify_eq {α : Type} (xs : List α) (i : Nat) (f : α → α) :
    (xs.modify i f)[i]? = (xs[i]?).map f := by
  simp

private theorem getElem?_modify_ne {α : Type} (xs : List α) (i j : Nat) (f : α → α) (hne : j ≠ i) :
    (xs.modify i f)[j]? = xs[j]? := by
  simp [hne.symm]

/-- Preservation: EVERY single well-typed `RegionStep` preserves `RegionState.WellFormed`. -/
theorem region_step_preservation {s1 s2 : RegionState}
    (hwf : s1.WellFormed) (hstep : RegionStep s1 s2) :
    s2.WellFormed := by
  cases hstep with
  | enter =>
    constructor
    · intro bid blk hget hlive
      have ⟨hd, hp⟩ := hwf.heap_wf bid blk hget hlive
      exact ⟨Nat.le_succ_of_le hd, hp⟩
    · intro entry hmem
      have ⟨hd, hv⟩ := hwf.locals_wf entry hmem
      exact ⟨Nat.le_succ_of_le hd, hv⟩
  | exit retVal hpos _ _ =>
    have hlive_exit : ∀ bid d, d ≤ s1.curDepth - 1 → s1.liveAt bid d → s1.exitRegion.liveAt bid d := by
      intro bid d hd ⟨blk, hget, hbl, hbo⟩
      have hne : blk.ownerDepth ≠ s1.curDepth := by
        unfold RegionDepth at *
        omega
      refine ⟨blk, ?_, hbl, hbo⟩
      simp [RegionState.exitRegion, hget, hne]
    constructor
    · intro bid blk hget hlive
      simp only [RegionState.exitRegion, List.getElem?_map] at hget
      cases horig : s1.heap[bid]? with
      | none => simp [horig] at hget
      | some ob =>
        simp only [horig, Option.map_some, Option.some.injEq] at hget
        by_cases heq : ob.ownerDepth == s1.curDepth
        · simp [heq] at hget
          subst hget
          simp at hlive
        · simp [heq] at hget
          subst hget
          have ⟨hd, hp⟩ := hwf.heap_wf bid ob horig hlive
          have hne : ob.ownerDepth ≠ s1.curDepth := by
            intro h
            exact heq (beq_iff_eq.mpr h)
          have hd' : ob.ownerDepth ≤ s1.curDepth - 1 := by
            unfold RegionDepth at *
            omega
          refine ⟨hd', RegionVal.allPtrsValid_mono_live (fun b d hle hl => ?_) ob.payload hp⟩
          exact hlive_exit b d (Nat.le_trans hle hd') hl
    · intro entry hmem
      simp only [RegionState.exitRegion, List.mem_filter, decide_eq_true_eq] at hmem
      have ⟨hd, hv⟩ := hwf.locals_wf entry hmem.1
      have hd' : entry.2.declDepth ≤ s1.curDepth - 1 := by
        unfold RegionDepth at *
        omega
      refine ⟨hd', RegionVal.allPtrsValid_mono_live (fun b d hle hl => ?_) entry.2.val hv⟩
      exact hlive_exit b d (Nat.le_trans hle hd') hl
  | alloc var allocDepth initVal hactive hvalid houtlives =>
    have hlive_alloc : ∀ bid d, s1.liveAt bid d → (s1.allocBlock var allocDepth initVal).liveAt bid d := by
      intro bid d ⟨blk, hget, hbl, hbo⟩
      have hlt : bid < s1.heap.length := by
        cases Nat.lt_or_ge bid s1.heap.length with
        | inl h => exact h
        | inr h =>
          have : s1.heap[bid]? = none := List.getElem?_eq_none h
          rw [this] at hget
          cases hget
      refine ⟨blk, ?_, hbl, hbo⟩
      simp [RegionState.allocBlock, List.getElem?_append_left hlt, hget]
    have hnew_live : (s1.allocBlock var allocDepth initVal).liveAt s1.heap.length allocDepth := by
      refine ⟨{ ownerDepth := allocDepth, live := true, payload := initVal }, ?_, rfl, rfl⟩
      simp [RegionState.allocBlock]
    constructor
    · intro bid blk hget hlive
      simp only [RegionState.allocBlock] at hget
      by_cases hlt : bid < s1.heap.length
      · rw [List.getElem?_append_left hlt] at hget
        have ⟨hd, hp⟩ := hwf.heap_wf bid blk hget hlive
        refine ⟨hd, RegionVal.allPtrsValid_mono_live (fun b d _ hl => hlive_alloc b d hl) blk.payload hp⟩
      · have hge : s1.heap.length ≤ bid := Nat.le_of_not_lt hlt
        rw [List.getElem?_append_right hge] at hget
        cases hsub : bid - s1.heap.length with
        | zero =>
          simp [hsub] at hget
          subst hget
          refine ⟨hactive, ?_⟩
          have htight := RegionVal.allPtrsValid_tighten initVal hvalid houtlives
          exact RegionVal.allPtrsValid_mono_live (fun b d _ hl => hlive_alloc b d hl) initVal htight
        | succ k =>
          simp [hsub] at hget
    · intro entry hmem
      simp only [RegionState.allocBlock, List.mem_cons] at hmem
      cases hmem with
      | inl heq =>
        subst heq
        exact ⟨Nat.le_refl _, ⟨hactive, hnew_live⟩⟩
      | inr hold =>
        have ⟨hd, hv⟩ := hwf.locals_wf entry hold
        exact ⟨hd, RegionVal.allPtrsValid_mono_live (fun b d _ hl => hlive_alloc b d hl) entry.2.val hv⟩
  | mutPush bid recvDepth newVal hlive hvalid hg1 =>
    have hlive_same : ∀ b d, s1.liveAt b d → (s1.writeBlock bid newVal).liveAt b d := by
      intro b d ⟨blk, hget, hbl, hbo⟩
      by_cases hbe : b = bid
      · subst hbe
        refine ⟨{ blk with payload := newVal }, ?_, hbl, hbo⟩
        simp [RegionState.writeBlock, hget]
      · refine ⟨blk, ?_, hbl, hbo⟩
        simp [RegionState.writeBlock, getElem?_modify_ne _ _ _ _ hbe, hget]
    constructor
    · intro b blk hget hbl
      simp only [RegionState.writeBlock] at hget
      by_cases hbe : b = bid
      · subst hbe
        rw [getElem?_modify_eq] at hget
        cases horig : s1.heap[b]? with
        | none => simp [horig] at hget
        | some ob =>
          simp only [horig, Option.map_some, Option.some.injEq] at hget
          subst hget
          have ⟨ob', hget', _, ho'⟩ := hlive
          rw [horig] at hget'
          cases hget'
          have ⟨hd, _⟩ := hwf.heap_wf b ob horig hbl
          have hg1' : newVal.maxDepth ≤ ob.ownerDepth := by rw [ho']; exact hg1
          have htight := RegionVal.allPtrsValid_tighten newVal hvalid hg1'
          exact ⟨hd, RegionVal.allPtrsValid_mono_live (fun x d _ hl => hlive_same x d hl) newVal htight⟩
      · rw [getElem?_modify_ne _ _ _ _ hbe] at hget
        have ⟨hd, hp⟩ := hwf.heap_wf b blk hget hbl
        exact ⟨hd, RegionVal.allPtrsValid_mono_live (fun x d _ hl => hlive_same x d hl) blk.payload hp⟩
    · intro entry hmem
      have ⟨hd, hv⟩ := hwf.locals_wf entry hmem
      exact ⟨hd, RegionVal.allPtrsValid_mono_live (fun x d _ hl => hlive_same x d hl) entry.2.val hv⟩
  | assign var newVal hvalid hnoesc =>
    constructor
    · exact hwf.heap_wf
    · intro entry hmem
      simp only [RegionState.writeLocal, List.mem_map] at hmem
      rcases hmem with ⟨orig, horig, rfl⟩
      have ⟨hd, hv⟩ := hwf.locals_wf orig horig
      by_cases heq : orig.1 == var
      · simp only [heq, ↓reduceIte]
        have hname : orig.1 = var := eq_of_beq heq
        have hmd := hnoesc orig horig hname
        exact ⟨hd, RegionVal.allPtrsValid_tighten newVal hvalid hmd⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hd, hv⟩

/-- Multi-step preservation: `WellFormed` holds across ANY finite execution trace. -/
theorem region_steps_preservation {s1 s2 : RegionState}
    (hwf : s1.WellFormed) (hsteps : RegionSteps s1 s2) :
    s2.WellFormed := by
  induction hsteps with
  | refl => exact hwf
  | tail _ hstep ih => exact region_step_preservation ih hstep

/-- Temporal Memory Safety (No-Use-After-Free):
    In ANY state reachable from `RegionState.init` via well-typed `RegionEscape` + G1 steps
    (across arbitrarily nested `region tmp` scopes!), dereferencing ANY pointer held in any
    in-scope local variable ALWAYS targets a currently live, non-freed heap block! -/
theorem region_no_use_after_free
    {st : RegionState} (hreach : RegionSteps RegionState.init st)
    {var : VarId} {binding : LocalBinding} (hmem : (var, binding) ∈ st.locals)
    {bid : BlockId} {d : RegionDepth} (hptr : binding.val = .ptr bid d) :
    st.isBlockLive bid := by
  have hwf := region_steps_preservation RegionState.init_wf hreach
  have ⟨_, hv⟩ := hwf.locals_wf (var, binding) hmem
  rw [hptr] at hv
  rcases hv.2 with ⟨blk, hget, hlive, _⟩
  exact ⟨blk, hget, hlive⟩

/-- Container-Transitive Escape Freedom:
    Any value `retVal` accepted on exiting a region at depth `d` (`retVal.maxDepth < d`)
    contains NO pointer into the popped region `d` — even when wrapped inside arbitrary
    structs/tuples/enums, closure captures, or `dyn Trait` existential objects — and remains
    100% live in the post-exit state `st.exitRegion`! -/
theorem region_no_container_escape
    {st : RegionState} {retVal : RegionVal}
    (hpos : 0 < st.curDepth)
    (hvalid : retVal.allPtrsValid st.liveAt st.curDepth)
    (hnoesc : retVal.maxDepth < st.curDepth) :
    retVal.allPtrsValid st.exitRegion.liveAt (st.curDepth - 1) := by
  have hmd : retVal.maxDepth ≤ st.curDepth - 1 := by
    unfold RegionDepth at *
    omega
  have htight := RegionVal.allPtrsValid_tighten retVal hvalid hmd
  refine RegionVal.allPtrsValid_mono_live (fun bid d hd hl => ?_) retVal htight
  rcases hl with ⟨blk, hget, hbl, hbo⟩
  have hne : blk.ownerDepth ≠ st.curDepth := by
    unfold RegionDepth at *
    omega
  refine ⟨blk, ?_, hbl, hbo⟩
  simp [RegionState.exitRegion, hget, hne]

end BlazeSafety
