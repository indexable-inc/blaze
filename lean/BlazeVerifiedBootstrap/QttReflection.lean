/-!
# BlazeVerifiedBootstrap.QttReflection — Verified Reflection for QTT + Pluggable Safety Games

Machine-checked formalization of **Verified Reflection** for Blaze's Quantitative Type Theory
(`{Zero, One, Many}`) and pluggable library safety games (`RustBorrow`, `RegionGame`,
`SepLogicGame`), built purely in dependent type theory (core Lean 4, zero kernel extensions,
zero `sorry`s, standard kernel axioms only):

1. **Pure DTT Semantics of Capabilities (Zero Kernel Extensions)**:
   - Raw memory `Mem := Nat → Nat`, permissions `Perm` (`none | shared | exclusive`),
     capability frames `Frame := Addr → Perm`, and separating conjunction `SepConj`.
   - Pure DTT predicates `Own`, `Exclusive`, `Shared`, `FrameDisjoint`, plus separation algebra
     theorems (`Own_sep_disjoint_ptrs`, `Exclusive_sep_Shared_disjoint`, `SepConj_comm`, etc.).
   - Pure DTT memory safety `MemSafe (g : GraphIR)` defined directly over `Mem` and `Frame`
     (non-vacuous operational trace requiring exclusive writes, readable reads, disjoint
     allocations, exact move invalidation, region-exit invalidation, disjoint split frames,
     pairwise `FrameDisjoint` at every step, and exact agreement with zero-tag erased execution).

2. **Flat Integer-Indexed `GraphIR` & Computable Linear-Time Checkers**:
   - `NodeId := Nat`, `Qty::{Zero, One, Many}`, `Op::{Alloc, Read, Write, Move, BorrowShared,
     BorrowMut, EndBorrow, RegionEnter, RegionExit, SplitFrame, JoinFrame, Call}`.
   - Four distinct computable Boolean checkers compiled directly to native code:
     - `checkQtt : GraphIR → Bool`
     - `checkRustBorrow : GraphIR → Bool`
     - `checkRegionGame : GraphIR → Bool`
     - `checkSepLogicGame : GraphIR → Bool`

3. **One-Time Verified Reflection Soundness & Cross-Game Composition**:
   - `checkQtt_sound : ∀ g, checkQtt g = true → MemSafe g`
   - `checkQtt_boundary_sound : ∀ g, checkQtt g = true → QttBoundaryValid g`
   - `checkRustBorrow_sound : ∀ g, checkRustBorrow g = true → QttBoundaryValid g`
   - `checkRegionGame_sound : ∀ g, checkRegionGame g = true → QttBoundaryValid g`
   - `checkSepLogicGame_sound : ∀ g, checkSepLogicGame g = true → QttBoundaryValid g`
   - `cross_game_composition_sound`: ANY two games `G1`, `G2` whose checkers imply
     `QttBoundaryValid` compose safely across matching `QttSpec` boundaries with ZERO runtime
     tags (`Qty.Zero` and all borrow/region/frame ops completely erased).
   - `raw_asm_refines_spec_composes`: Any raw machine-level implementation `asm : Mem → Mem`
     directly satisfying `RefinesSpec asm spec` (`Asm ⊑ Spec`) composes seamlessly into ANY
     `QttBoundaryValid` caller without needing `RustBorrow` or QTT internally.

4. **Concrete `decide`-Verified Positive & Negative End-to-End Witnesses**:
   - Positive witnesses for all 4 games, cross-game composition, raw-asm escape hatch, and
     zero-instruction erasure of `Qty.Zero` and proof/capability ops.
   - Negative witnesses proving checkers reject aliased `&mut`, `&` + `&mut` conflict,
     double-move of `Qty.One`, use-after-region-exit, overlapping `P * Q` frame, and write
     through shared borrow.

Core Lean 4 only — zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace BlazeVerifiedBootstrap.QttReflection

/-! ### Section 1: Pure DTT Semantics of Memory, Permissions & Disjoint Frames -/

/-- Raw machine word address. -/
abbrev Addr := Nat

/-- Raw machine word value. -/
abbrev Val := Nat

/-- Raw flat memory model (`Nat → Nat`), carrying zero runtime tags or metadata. -/
abbrev Mem := Nat → Nat

/-- Access capability held at a single address in pure DTT. -/
inductive Perm where
  | none      -- No access right
  | shared    -- Shared read-only capability (compatible with other `.shared`)
  | exclusive -- Unique exclusive read/write/move capability (disjoint from all active perms)
  deriving DecidableEq, Repr

/-- A capability frame assigns a permission to every raw memory address. -/
abbrev Frame := Addr → Perm

/-- Empty capability frame granting no access to any address. -/
def emptyFrame : Frame := fun _ => .none

/-- Half-open address range frame granting permission `p` on `[lo, hi)`. -/
def rangeFrame (lo hi : Addr) (p : Perm) : Frame :=
  fun a => if lo ≤ a ∧ a < hi then p else .none

/-- Pointwise permission compatibility (aliasing XOR mutability). -/
def PermCompat : Perm → Perm → Prop
  | .none, _ => True
  | _, .none => True
  | .shared, .shared => True
  | _, _ => False

/-- Pointwise frame permission union (valid whenever `PermCompat p1 p2`). -/
def PermJoin : Perm → Perm → Perm
  | .none, p => p
  | p, .none => p
  | .shared, .shared => .shared
  | .exclusive, _ => .exclusive
  | _, .exclusive => .exclusive

/-- Pure DTT predicate: raw memory `m` holds `val` at `ptr` with exclusive ownership in `f`. -/
def Own (ptr val : Nat) (m : Mem) (f : Frame) : Prop :=
  m ptr = val ∧ f ptr = .exclusive

/-- Pure DTT predicate: frame `f` holds exclusive (unique mutable) access to `ptr`. -/
def Exclusive (ptr : Nat) (f : Frame) : Prop :=
  f ptr = .exclusive

/-- Pure DTT predicate: frame `f` holds shared (read-only) access to `ptr`. -/
def Shared (ptr : Nat) (f : Frame) : Prop :=
  f ptr = .shared

/-- Pure DTT frame disjointness: no address is simultaneously exclusive in one frame and
    active (`shared` or `exclusive`) in the other. -/
def FrameDisjoint (f1 f2 : Frame) : Prop :=
  ∀ a : Addr, PermCompat (f1 a) (f2 a)

/-- Pointwise union of two frames. -/
def FrameUnion (f1 f2 : Frame) : Frame :=
  fun a => PermJoin (f1 a) (f2 a)

/-- Pure DTT separating conjunction `P * Q` over `(Mem, Frame)`. -/
def SepConj (P Q : Mem → Frame → Prop) (m : Mem) (f : Frame) : Prop :=
  ∃ f1 f2, FrameDisjoint f1 f2 ∧ f = FrameUnion f1 f2 ∧ P m f1 ∧ Q m f2

theorem PermCompat.symm {p1 p2 : Perm} (h : PermCompat p1 p2) : PermCompat p2 p1 := by
  cases p1 <;> cases p2 <;> first | trivial | exact h

theorem PermJoin.comm (p1 p2 : Perm) : PermJoin p1 p2 = PermJoin p2 p1 := by
  cases p1 <;> cases p2 <;> rfl

theorem PermJoin.none_left (p : Perm) : PermJoin .none p = p := by
  cases p <;> rfl

theorem PermJoin.none_right (p : Perm) : PermJoin p .none = p := by
  cases p <;> rfl

theorem PermCompat.weaken_to_shared {p1 p2 : Perm} (h : PermCompat p1 p2) (h1 : p1 ≠ .none) :
    PermCompat .shared p2 := by
  cases p1 with
  | none => exact False.elim (h1 rfl)
  | shared => exact h
  | exclusive =>
    cases p2 with
    | none => trivial
    | shared => exact False.elim h
    | exclusive => exact False.elim h

theorem FrameDisjoint.symm {f1 f2 : Frame} (h : FrameDisjoint f1 f2) : FrameDisjoint f2 f1 :=
  fun a => PermCompat.symm (h a)

theorem FrameDisjoint.empty_left (f : Frame) : FrameDisjoint emptyFrame f :=
  fun _ => trivial

theorem FrameDisjoint.empty_right (f : Frame) : FrameDisjoint f emptyFrame :=
  fun a => by cases f a <;> trivial

theorem FrameUnion.comm (f1 f2 : Frame) : FrameUnion f1 f2 = FrameUnion f2 f1 := by
  funext a; exact PermJoin.comm (f1 a) (f2 a)

theorem FrameUnion.empty_left (f : Frame) : FrameUnion emptyFrame f = f := by
  funext a; exact PermJoin.none_left (f a)

theorem FrameUnion.empty_right (f : Frame) : FrameUnion f emptyFrame = f := by
  funext a; exact PermJoin.none_right (f a)

theorem Own_implies_Exclusive {ptr val : Nat} {m : Mem} {f : Frame} (h : Own ptr val m f) :
    Exclusive ptr f :=
  h.2

theorem Exclusive_sep_Exclusive_disjoint {p : Addr} {f1 f2 : Frame}
    (hdisj : FrameDisjoint f1 f2) (h1 : Exclusive p f1) (h2 : Exclusive p f2) : False := by
  have hc := hdisj p
  rw [h1, h2] at hc
  exact hc

theorem Exclusive_sep_Shared_disjoint {p : Addr} {f1 f2 : Frame}
    (hdisj : FrameDisjoint f1 f2) (h1 : Exclusive p f1) (h2 : Shared p f2) : False := by
  have hc := hdisj p
  rw [h1, h2] at hc
  exact hc

theorem Own_sep_disjoint_ptrs {p1 v1 p2 v2 : Nat} {m : Mem} {f : Frame}
    (h : SepConj (Own p1 v1) (Own p2 v2) m f) : p1 ≠ p2 := by
  rcases h with ⟨f1, f2, hdisj, _, h1, h2⟩
  intro heq
  subst heq
  exact Exclusive_sep_Exclusive_disjoint hdisj h1.2 h2.2

theorem SepConj_comm {P Q : Mem → Frame → Prop} {m : Mem} {f : Frame}
    (h : SepConj P Q m f) : SepConj Q P m f := by
  rcases h with ⟨f1, f2, hdisj, hEq, hP, hQ⟩
  exact ⟨f2, f1, hdisj.symm, by rw [hEq, FrameUnion.comm], hQ, hP⟩

theorem rangeFrame_none (lo hi : Addr) : rangeFrame lo hi .none = emptyFrame := by
  funext a; simp [rangeFrame, emptyFrame]

theorem rangeFrame_empty_bounds {lo hi : Addr} (h : hi ≤ lo) (p : Perm) :
    rangeFrame lo hi p = emptyFrame := by
  funext a
  simp only [rangeFrame, emptyFrame]
  split
  · rename_i hin
    exact False.elim (Nat.not_lt.mpr (Nat.le_trans h hin.1) hin.2)
  · rfl

theorem rangeFrame_disjoint_of_bounds {lo1 hi1 lo2 hi2 : Addr} {p1 p2 : Perm}
    (h : hi1 ≤ lo2 ∨ hi2 ≤ lo1) :
    FrameDisjoint (rangeFrame lo1 hi1 p1) (rangeFrame lo2 hi2 p2) := by
  intro a
  simp only [rangeFrame]
  split <;> split
  · rename_i h1 h2
    rcases h with h12 | h21
    · exact False.elim (Nat.not_lt.mpr (Nat.le_trans h12 h2.1) h1.2)
    · exact False.elim (Nat.not_lt.mpr (Nat.le_trans h21 h1.1) h2.2)
  · cases p1 <;> trivial
  · cases p2 <;> trivial
  · trivial

theorem rangeFrame_subrange_disjoint {lo1 hi1 lo2 hi2 : Addr} {p1 : Perm} {f : Frame}
    (hsub : lo2 ≤ lo1 ∧ hi1 ≤ hi2)
    (hdisj : FrameDisjoint (rangeFrame lo2 hi2 .exclusive) f) :
    FrameDisjoint (rangeFrame lo1 hi1 p1) f := by
  intro a
  have h0 := hdisj a
  simp only [rangeFrame] at h0 ⊢
  split
  · rename_i hin
    have hin2 : lo2 ≤ a ∧ a < hi2 := ⟨Nat.le_trans hsub.1 hin.1, Nat.lt_of_lt_of_le hin.2 hsub.2⟩
    simp only [hin2, and_self, ↓reduceIte] at h0
    cases hfa : f a with
    | none => cases p1 <;> trivial
    | shared => rw [hfa] at h0; exact False.elim h0
    | exclusive => rw [hfa] at h0; exact False.elim h0
  · trivial

/-! ### Section 2: Flat Integer-Indexed `GraphIR`, `Qty`, `QttSpec` & Erasure -/

/-- Dense integer node handle in `GraphIR`. -/
abbrev NodeId := Nat

/-- Lexical / arena region identifier (`0` is the ambient/boundary region). -/
abbrev RegionId := Nat

/-- Callee function symbol identifier. -/
abbrev CalleeId := Nat

/-- Quantitative Type Theory `{0, 1, ω}` multiplicity semiring. -/
inductive Qty where
  | Zero -- Erased ghost proof / witness (0 runtime instructions, 0 runtime tags)
  | One  -- Linear capability (exact unique ownership, no duplication / double-move)
  | Many -- Unrestricted scalar / shared witness
  deriving DecidableEq, Repr

/-- A single capability descriptor at a QTT function boundary. -/
structure BoundaryCap where
  addrLo : Addr
  addrHi : Addr
  qty    : Qty
  perm   : Perm
  deriving DecidableEq, Repr

/-- Universal narrow-waist QTT boundary specification (`QttSpec`) shared across ALL
    pluggable safety games (`QTT`, `RustBorrow`, `RegionGame`, `SepLogicGame`) and raw asm. -/
structure QttSpec where
  /-- Input capabilities passed from caller to callee. -/
  inputs  : List BoundaryCap
  /-- Output capabilities returned/preserved to caller. -/
  outputs : List BoundaryCap
  /-- Disjoint local stack/arena scratch range `[localLo, localHi)` owned by callee. -/
  localLo : Addr := 0
  localHi : Addr := 0
  deriving DecidableEq, Repr

/-- Capability frame contributed by one `BoundaryCap` (`Qty.Zero` contributes `emptyFrame`). -/
def capFrame (c : BoundaryCap) : Frame :=
  match c.qty with
  | .Zero => emptyFrame
  | .One | .Many => rangeFrame c.addrLo c.addrHi c.perm

/-- Combined capability frame of a boundary capability list. -/
def capsFrame : List BoundaryCap → Frame
  | [] => emptyFrame
  | c :: cs => FrameUnion (capFrame c) (capsFrame cs)

/-- Total writable/accessible footprint of a `QttSpec`: input capabilities union local scratch range. -/
def specFootprint (s : QttSpec) : Frame :=
  FrameUnion (capsFrame s.inputs) (rangeFrame s.localLo s.localHi .exclusive)

/-- Erase all `Qty.Zero` ghost capabilities from a boundary list. -/
def eraseZeroCaps (cs : List BoundaryCap) : List BoundaryCap :=
  cs.filter (fun c => c.qty != .Zero)

/-- `Qty.Zero` boundary capabilities contribute literally ZERO runtime permissions/tags. -/
theorem capsFrame_eraseZeroCaps (cs : List BoundaryCap) :
    capsFrame (eraseZeroCaps cs) = capsFrame cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    unfold eraseZeroCaps at ih ⊢
    cases hq : c.qty with
    | Zero =>
      simp only [List.filter_cons, hq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        capsFrame, capFrame, FrameUnion.empty_left]
      exact ih
    | One =>
      simp only [List.filter_cons, hq, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        ↓reduceIte, capsFrame, capFrame]
      rw [ih]
    | Many =>
      simp only [List.filter_cons, hq, bne_iff_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        ↓reduceIte, capsFrame, capFrame]
      rw [ih]

/-- Flat integer-indexed graph IR operations matching `blaze-kernel` + all 4 safety games. -/
inductive Op where
  | Alloc        (dst : NodeId) (addr : Addr) (len : Nat) (initVal : Val) (rid : RegionId) (qty : Qty)
  | Read         (src : NodeId) (addr : Addr)
  | Write        (dst : NodeId) (addr : Addr) (val : Val)
  | Move         (src : NodeId) (dst : NodeId)
  | BorrowShared (owner : NodeId) (loan : NodeId)
  | BorrowMut    (owner : NodeId) (loan : NodeId)
  | EndBorrow    (loan : NodeId)
  | RegionEnter  (rid : RegionId)
  | RegionExit   (rid : RegionId)
  | SplitFrame   (parent : NodeId) (left right : NodeId) (lLo lHi rLo rHi : Addr)
  | JoinFrame    (left right : NodeId) (parent : NodeId)
  | Call         (calleeId : CalleeId) (calleeSpec : QttSpec) (argNodes : List NodeId)
  deriving DecidableEq, Repr

/-- A flat row in `GraphIR`: dense integer `NodeId`, QTT multiplicity `Qty`, and operation `Op`. -/
structure GraphNode where
  id  : NodeId
  qty : Qty
  op  : Op
  deriving DecidableEq, Repr

/-- Flat integer-indexed graph IR with explicit QTT boundary contract and bound input handles. -/
structure GraphIR where
  spec   : QttSpec
  params : List (NodeId × BoundaryCap)
  nodes  : List GraphNode
  deriving DecidableEq, Repr

/-- Runtime-only primitive memory operations after erasing `Qty.Zero` nodes and ALL
    compile-time borrow/region/frame/move capability annotations. -/
inductive RuntimeOp where
  | initRange (lo hi : Addr) (val : Val)
  | readAddr  (addr : Addr)
  | writeAddr (addr : Addr) (val : Val)
  | call      (cid : CalleeId)
  deriving DecidableEq, Repr

/-- Zero-tag erasure of a runtime `Op`: ALL pure capability ops (`Move`, `BorrowShared`,
    `BorrowMut`, `EndBorrow`, `RegionEnter`, `RegionExit`, `SplitFrame`, `JoinFrame`)
    compile to `none` (literally 0 runtime instructions / 0 runtime tags). -/
def eraseOp : Op → Option RuntimeOp
  | .Alloc _ addr len val _ _ => some (.initRange addr (addr + len) val)
  | .Read _ addr => some (.readAddr addr)
  | .Write _ addr val => some (.writeAddr addr val)
  | .Call cid _ _ => some (.call cid)
  | .Move _ _ => none
  | .BorrowShared _ _ => none
  | .BorrowMut _ _ => none
  | .EndBorrow _ => none
  | .RegionEnter _ => none
  | .RegionExit _ => none
  | .SplitFrame _ _ _ _ _ _ _ => none
  | .JoinFrame _ _ _ => none

/-- Zero-tag erasure of a single `GraphNode` (`Qty.Zero` always erases to `none`). -/
def eraseNode (n : GraphNode) : Option RuntimeOp :=
  match n.qty with
  | .Zero => none
  | .One | .Many => eraseOp n.op

/-- Erase an entire `GraphIR` to raw tag-free runtime memory operations. -/
def eraseGraph (g : GraphIR) : List RuntimeOp :=
  g.nodes.filterMap eraseNode

/-- Callee environment mapping each `CalleeId` to a raw memory transformer `Mem → Mem`. -/
abbrev CalleeEnv := CalleeId → (Mem → Mem)

/-- Link a concrete implementation `impl : Mem → Mem` for `cid` into a callee environment. -/
def linkCallee (env : CalleeEnv) (cid : CalleeId) (impl : Mem → Mem) : CalleeEnv :=
  fun id => if id == cid then impl else env id

/-- Execute one tag-free `RuntimeOp` directly on raw memory `Mem := Nat → Nat`. -/
def stepRuntime (env : CalleeEnv) (m : Mem) : RuntimeOp → Mem
  | .initRange lo hi val => fun a => if lo ≤ a ∧ a < hi then val else m a
  | .readAddr _ => m
  | .writeAddr addr val => fun a => if a = addr then val else m a
  | .call cid => env cid m

/-- Execute one runtime `Op`'s erased effect on raw memory `Mem`. -/
def stepOpErased (env : CalleeEnv) (m : Mem) (op : Op) : Mem :=
  match eraseOp op with
  | none => m
  | some rop => stepRuntime env m rop

/-- Execute a single `GraphNode`'s erased runtime effect on raw memory `Mem`. -/
def stepNodeErased (env : CalleeEnv) (m : Mem) (n : GraphNode) : Mem :=
  match eraseNode n with
  | none => m
  | some rop => stepRuntime env m rop

/-- Execute a list of `GraphNode`s in erased zero-tag mode. -/
def runNodesErased (env : CalleeEnv) (m : Mem) (nodes : List GraphNode) : Mem :=
  nodes.foldl (stepNodeErased env) m

/-- Execute an entire erased `GraphIR` directly on raw memory `Mem`. -/
def runErased (env : CalleeEnv) (m : Mem) (g : GraphIR) : Mem :=
  (eraseGraph g).foldl (stepRuntime env) m

theorem stepNodeErased_nonzero (env : CalleeEnv) (m : Mem) (n : GraphNode) (h : n.qty ≠ .Zero) :
    stepNodeErased env m n = stepOpErased env m n.op := by
  cases hq : n.qty with
  | Zero => exact False.elim (h hq)
  | One | Many => simp [stepNodeErased, eraseNode, stepOpErased, hq]

theorem runErased_eq_runNodesErased (env : CalleeEnv) (m : Mem) (g : GraphIR) :
    runErased env m g = runNodesErased env m g.nodes := by
  unfold runErased eraseGraph runNodesErased
  suffices ∀ (ns : List GraphNode) (m : Mem),
      (ns.filterMap eraseNode).foldl (stepRuntime env) m = ns.foldl (stepNodeErased env) m from
    this g.nodes m
  intro ns
  induction ns with
  | nil => intro _; rfl
  | cons n rest ih =>
    intro m
    simp only [List.filterMap_cons, List.foldl_cons, stepNodeErased]
    cases h : eraseNode n with
    | none => exact ih m
    | some rop => exact ih (stepRuntime env m rop)

/-- Any `Qty.Zero` node erases to `none` and leaves raw memory completely untouched. -/
theorem eraseNode_zero_is_none (id : NodeId) (op : Op) :
    eraseNode ⟨id, .Zero, op⟩ = none := rfl

theorem stepNodeErased_zero_noop (env : CalleeEnv) (m : Mem) (id : NodeId) (op : Op) :
    stepNodeErased env m ⟨id, .Zero, op⟩ = m := rfl

/-! ### Section 3: Universal Spec Refinement & Pure DTT `MemSafe` Semantics -/

/--
**Universal QTT Spec Refinement (`sem ⊑ spec`)**:
A raw memory transformer `sem : Mem → Mem` (whether from a QTT-checked graph, a RustBorrow/
Region/SepLogic-checked graph, OR raw hand-written assembly!) refines `spec : QttSpec` iff:
1. **Frame Preservation**: it NEVER modifies any address outside `specFootprint spec`'s
   exclusive region (protecting caller's disjoint memory and all shared `&T` memory);
2. **No Forged Exclusive Outputs**: every exclusive output capability comes from an exclusive input;
3. **No Forged Shared Outputs**: every shared output capability comes from an accessible input.
-/
def RefinesSpec (sem : Mem → Mem) (spec : QttSpec) : Prop :=
  (∀ (m : Mem) (a : Addr), specFootprint spec a ≠ .exclusive → sem m a = m a) ∧
  (∀ (a : Addr), capsFrame spec.outputs a = .exclusive → capsFrame spec.inputs a = .exclusive) ∧
  (∀ (a : Addr), capsFrame spec.outputs a = .shared → capsFrame spec.inputs a ≠ .none)

/-- Alias emphasizing raw machine-level assembly refinement (`Asm ⊑ Spec`). -/
abbrev AsmRefinesSpec := RefinesSpec

/-- Every active `Call` site inside `g` resolves in `env` to a callee refining its declared `QttSpec`. -/
def CalleeEnvRefines (env : CalleeEnv) (g : GraphIR) : Prop :=
  ∀ n ∈ g.nodes, n.qty ≠ .Zero →
    match n.op with
    | .Call cid cspec _ => RefinesSpec (env cid) cspec
    | _ => True

/-- Pure DTT semantic configuration for memory-safety traces over `Mem` and `Frame`. -/
structure SemConfig where
  mem     : Mem
  frames  : NodeId → Frame
  regions : NodeId → RegionId
  liveReg : RegionId → Prop

/-- Pure DTT pairwise frame disjointness across all distinct node handles. -/
def SemPairwiseDisjoint (frames : NodeId → Frame) : Prop :=
  ∀ k1 k2 : NodeId, k1 ≠ k2 → FrameDisjoint (frames k1) (frames k2)

/-- Initial semantic capability frame assigned to a node from `g.params`. -/
def lookupParamCap (params : List (NodeId × BoundaryCap)) (nid : NodeId) : Option BoundaryCap :=
  match params with
  | [] => none
  | (k, c) :: rest => if k == nid then some c else lookupParamCap rest nid

/-- Initial pure-DTT `SemConfig` built from `g.params` and initial raw memory `m0`. -/
def initSemConfig (g : GraphIR) (m0 : Mem) : SemConfig where
  mem     := m0
  frames  := fun nid =>
    match lookupParamCap g.params nid with
    | none => emptyFrame
    | some c => capFrame c
  regions := fun _ => 0
  liveReg := fun r => r = 0

/-- Pure-DTT single-op capability & memory-safety obligation for a runtime operation. -/
def SafeOpObligation (cfg : SemConfig) (op : Op) (cfg' : SemConfig) : Prop :=
  match op with
  | .Alloc dst addr len initVal rid _ =>
    cfg.liveReg rid ∧
    len > 0 ∧
    (∀ k, FrameDisjoint (rangeFrame addr (addr + len) .exclusive) (cfg.frames k)) ∧
    (∀ a, addr ≤ a ∧ a < addr + len → Own a initVal cfg'.mem (cfg'.frames dst))
  | .Read src addr =>
    cfg.liveReg (cfg.regions src) ∧
    (Exclusive addr (cfg.frames src) ∨ Shared addr (cfg.frames src))
  | .Write dst addr val =>
    cfg.liveReg (cfg.regions dst) ∧
    Exclusive addr (cfg.frames dst) ∧
    (∀ k, k ≠ dst → FrameDisjoint (cfg.frames dst) (cfg.frames k)) ∧
    Own addr val cfg'.mem (cfg'.frames dst)
  | .Move src dst =>
    cfg.liveReg (cfg.regions src) ∧
    (∃ a, Exclusive a (cfg.frames src)) ∧
    cfg'.frames src = emptyFrame ∧
    cfg'.frames dst = cfg.frames src
  | .BorrowShared owner loan =>
    cfg.liveReg (cfg.regions owner) ∧
    (∀ a, cfg.frames owner a ≠ .none → Shared a (cfg'.frames owner) ∧ Shared a (cfg'.frames loan))
  | .BorrowMut owner loan =>
    cfg.liveReg (cfg.regions owner) ∧
    (∃ a, Exclusive a (cfg.frames owner)) ∧
    cfg'.frames owner = emptyFrame ∧
    cfg'.frames loan = cfg.frames owner
  | .EndBorrow loan =>
    cfg'.frames loan = emptyFrame
  | .RegionEnter rid =>
    cfg'.liveReg rid
  | .RegionExit rid =>
    ¬ cfg'.liveReg rid ∧
    (∀ k, cfg.regions k = rid → cfg'.frames k = emptyFrame)
  | .SplitFrame parent left right lLo lHi rLo rHi =>
    cfg.liveReg (cfg.regions parent) ∧
    FrameDisjoint (cfg'.frames left) (cfg'.frames right) ∧
    (∀ a, lLo ≤ a ∧ a < lHi → Exclusive a (cfg.frames parent) ∧ Exclusive a (cfg'.frames left)) ∧
    (∀ a, rLo ≤ a ∧ a < rHi → Exclusive a (cfg.frames parent) ∧ Exclusive a (cfg'.frames right)) ∧
    cfg'.frames parent = emptyFrame
  | .JoinFrame left right _ =>
    FrameDisjoint (cfg.frames left) (cfg.frames right) ∧
    cfg'.frames left = emptyFrame ∧
    cfg'.frames right = emptyFrame
  | .Call _ cspec argNodes =>
    (∀ pair ∈ argNodes.zip cspec.inputs,
      pair.2.qty ≠ .Zero →
      cfg.liveReg (cfg.regions pair.1) ∧
      (pair.2.perm = .exclusive →
        ∀ a, pair.2.addrLo ≤ a ∧ a < pair.2.addrHi → Exclusive a (cfg.frames pair.1)) ∧
      (pair.2.perm = .shared →
        ∀ a, pair.2.addrLo ≤ a ∧ a < pair.2.addrHi →
          Exclusive a (cfg.frames pair.1) ∨ Shared a (cfg.frames pair.1))) ∧
    (∀ k, FrameDisjoint (rangeFrame cspec.localLo cspec.localHi .exclusive) (cfg.frames k))

/--
Single-step pure-DTT memory safety judgment `SafeStep env cfg node cfg'`:
Every runtime node must satisfy the exact capability, region-liveness, non-aliasing,
frame-disjointness, and `Own` postcondition over raw `Mem` and `Frame`.
-/
def SafeStep (env : CalleeEnv) (cfg : SemConfig) (node : GraphNode) (cfg' : SemConfig) : Prop :=
  SemPairwiseDisjoint cfg'.frames ∧
  cfg'.mem = stepNodeErased env cfg.mem node ∧
  match node.qty with
  | .Zero => cfg'.frames = cfg.frames ∧ cfg'.regions = cfg.regions ∧ cfg'.liveReg = cfg.liveReg
  | .One | .Many => SafeOpObligation cfg node.op cfg'

/-- Multi-step pure-DTT memory-safe execution trace across a flat `List GraphNode`. -/
inductive SafeRun (env : CalleeEnv) : SemConfig → List GraphNode → SemConfig → Prop where
  | nil {cfg : SemConfig} :
      SemPairwiseDisjoint cfg.frames →
      SafeRun env cfg [] cfg
  | cons {cfg0 cfg1 cfg2 : SemConfig} {n : GraphNode} {rest : List GraphNode} :
      SafeStep env cfg0 n cfg1 →
      SafeRun env cfg1 rest cfg2 →
      SafeRun env cfg0 (n :: rest) cfg2

/--
**Pure DTT Memory Safety (`MemSafe g`)**:
For EVERY valid callee environment `env` and EVERY initial raw memory `m0 : Mem`, `g` executes
via a capability-safe `SafeRun` trace whose final raw memory equals `runErased env m0 g`
(zero runtime tags, zero ghost writes, full pairwise frame disjointness at every step).
-/
def MemSafe (g : GraphIR) : Prop :=
  ∀ (env : CalleeEnv), CalleeEnvRefines env g →
  ∀ (m0 : Mem),
    ∃ (cfgEnd : SemConfig),
      SafeRun env (initSemConfig g m0) g.nodes cfgEnd ∧
      cfgEnd.mem = runErased env m0 g

/--
**Universal QTT Boundary Validity (`QttBoundaryValid g`)**:
A graph `g` is boundary-valid iff:
1. It is internally memory-safe (`MemSafe g`), AND
2. For every valid callee environment `env`, its tag-free erased execution
   `fun m => runErased env m g` refines its published `g.spec` (`RefinesSpec`).

This is the single universal contract that ALL pluggable safety games (`QTT`, `RustBorrow`,
`RegionGame`, `SepLogicGame`) prove — enabling polymorphic cross-game composition and
direct raw-assembly escape hatches.
-/
def QttBoundaryValid (g : GraphIR) : Prop :=
  MemSafe g ∧
  (∀ (env : CalleeEnv), CalleeEnvRefines env g →
    RefinesSpec (fun m => runErased env m g) g.spec)

/-! ### Section 4: Executable Flat-Graph Checker #1 — Universal QTT Core (`checkQtt`) -/

/-- Runtime-erased static capability status tracked per `NodeId` by `checkQtt`. -/
inductive SlotStatus where
  | owned        (sharedCount : Nat) (mutBorrowed : Bool)
  | sharedInput
  | sharedBorrow (owner : NodeId)
  | mutBorrow    (owner : NodeId)
  | split        (left right : NodeId)
  | moved
  | dead
  deriving DecidableEq, Repr

/-- Per-node entry in the flat checker table. -/
structure SlotInfo where
  lo     : Addr
  hi     : Addr
  qty    : Qty
  region : RegionId
  status : SlotStatus
  deriving DecidableEq, Repr

/-- Static effective permission represented by a `SlotInfo`. -/
def slotEffectivePerm (s : SlotInfo) : Perm :=
  match s.qty with
  | .Zero => .none
  | .One | .Many =>
    match s.status with
    | .owned 0 false       => .exclusive
    | .owned (_ + 1) false => .shared
    | .owned _ true        => .none
    | .sharedInput         => .shared
    | .sharedBorrow _      => .shared
    | .mutBorrow _         => .exclusive
    | .split _ _           => .none
    | .moved               => .none
    | .dead                => .none

/-- Capability frame represented by a `SlotInfo`. -/
def slotFrame (s : SlotInfo) : Frame :=
  rangeFrame s.lo s.hi (slotEffectivePerm s)

/-- Decidable half-open range disjointness (`[lo1, hi1) ∩ [lo2, hi2) = ∅`). -/
def rangesDisjoint (lo1 hi1 lo2 hi2 : Addr) : Bool :=
  decide (hi1 ≤ lo2 ∨ hi2 ≤ lo1)

/-- Decidable permission compatibility. -/
def permCompatBool : Perm → Perm → Bool
  | .none, _ => true
  | _, .none => true
  | .shared, .shared => true
  | _, _ => false

/-- Check whether two ranges with given permissions are frame-disjoint. -/
def rangePermCompat (lo1 hi1 : Addr) (p1 : Perm) (lo2 hi2 : Addr) (p2 : Perm) : Bool :=
  permCompatBool p1 p2 || rangesDisjoint lo1 hi1 lo2 hi2

/-- Lookup a slot by `NodeId` in a flat association list. -/
def lookupSlot (slots : List (NodeId × SlotInfo)) (id : NodeId) : Option SlotInfo :=
  match slots with
  | [] => none
  | (k, s) :: rest => if k == id then some s else lookupSlot rest id

/-- Update an existing slot in place (preserving key uniqueness). -/
def updateSlot (slots : List (NodeId × SlotInfo)) (id : NodeId) (s' : SlotInfo) :
    List (NodeId × SlotInfo) :=
  slots.map fun (k, s) => if k == id then (k, s') else (k, s)

/-- Insert a fresh slot `(id, s)` (caller verifies `lookupSlot slots id = none`). -/
def insertSlot (slots : List (NodeId × SlotInfo)) (id : NodeId) (s : SlotInfo) :
    List (NodeId × SlotInfo) :=
  (id, s) :: slots

/-- Check that no active slot outside `exclude` overlaps `[lo, hi)`. -/
def noActiveOverlapExcept (slots : List (NodeId × SlotInfo)) (exclude : List NodeId)
    (lo hi : Addr) : Bool :=
  slots.all fun (k, s) =>
    exclude.contains k || slotEffectivePerm s == .none || rangesDisjoint lo hi s.lo s.hi

/-- Check that every node ID in a list is distinct. -/
def noDupNats : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupNats xs

/-- Check whether `cap` is contained in `cs` with at least the required permission. -/
def capCoveredBy (cap : BoundaryCap) (cs : List BoundaryCap) : Bool :=
  match cap.qty with
  | .Zero => true
  | .One | .Many =>
    match cap.perm with
    | .none => true
    | .exclusive =>
      cs.any fun c =>
        c.qty != .Zero && c.perm == .exclusive &&
        decide (c.addrLo ≤ cap.addrLo ∧ cap.addrHi ≤ c.addrHi)
    | .shared =>
      cs.any fun c =>
        c.qty != .Zero && c.perm != .none &&
        decide (c.addrLo ≤ cap.addrLo ∧ cap.addrHi ≤ c.addrHi)

/-- Check that `spec.outputs` do not forge permissions absent from `spec.inputs`. -/
def checkSpecOutputs (spec : QttSpec) : Bool :=
  spec.outputs.all fun outCap => capCoveredBy outCap spec.inputs

/-- Check pairwise compatibility of boundary inputs and disjointness from `[localLo, localHi)`. -/
def checkBoundaryCaps (spec : QttSpec) (params : List (NodeId × BoundaryCap)) : Bool :=
  (params.map Prod.snd == spec.inputs) &&
  noDupNats (params.map Prod.fst) &&
  checkSpecOutputs spec &&
  let rec go : List (NodeId × BoundaryCap) → Bool
    | [] => true
    | (_, c) :: rest =>
      let p := match c.qty with | .Zero => .none | _ => c.perm
      let okBounds := if p == .none then true else decide (c.addrLo < c.addrHi)
      let okLocal :=
        if p == .none || decide (spec.localHi ≤ spec.localLo) then true
        else rangesDisjoint c.addrLo c.addrHi spec.localLo spec.localHi
      let okRest := rest.all fun (_, c2) =>
        let p2 := match c2.qty with | .Zero => .none | _ => c2.perm
        rangePermCompat c.addrLo c.addrHi p c2.addrLo c2.addrHi p2
      okBounds && okLocal && okRest && go rest
  go params

/-- State of the executable universal QTT checker. -/
structure QttState where
  slots         : List (NodeId × SlotInfo)
  activeRegions : List RegionId
  exitedRegions : List RegionId
  deriving DecidableEq, Repr

/-- Convert a boundary capability into its initial `SlotInfo` in ambient region `0`. -/
def capToSlot (c : BoundaryCap) : SlotInfo :=
  let status :=
    match c.qty with
    | .Zero => .dead
    | .One | .Many =>
      match c.perm with
      | .exclusive => .owned 0 false
      | .shared    => .sharedInput
      | .none      => .dead
  { lo := c.addrLo, hi := c.addrHi, qty := c.qty, region := 0, status := status }

/-- Build initial `QttState` from `g.params`. -/
def initQttState (g : GraphIR) : QttState where
  slots         := g.params.map fun (nid, c) => (nid, capToSlot c)
  activeRegions := [0]
  exitedRegions := []

/-- Check all call arguments against `calleeSpec.inputs`. -/
def checkCallArgs (st : QttState) (argNodes : List NodeId) (inputs : List BoundaryCap) : Bool :=
  (argNodes.length == inputs.length) &&
  noDupNats argNodes &&
  (argNodes.zip inputs).all fun (argId, cap) =>
    match cap.qty with
    | .Zero => true
    | .One | .Many =>
      match lookupSlot st.slots argId with
      | none => false
      | some s =>
        st.activeRegions.contains s.region &&
        decide (s.lo ≤ cap.addrLo ∧ cap.addrHi ≤ s.hi) &&
        match cap.perm with
        | .none => true
        | .exclusive => slotEffectivePerm s == .exclusive
        | .shared => slotEffectivePerm s != .none

/-- Single-op executable transition of the universal QTT checker (for runtime `qty ≠ .Zero`). -/
def stepQttOp (spec : QttSpec) (st : QttState) (op : Op) : Option QttState :=
  match op with
  | .Alloc dst addr len _ rid qty =>
    if (lookupSlot st.slots dst).isNone &&
       qty != .Zero &&
       decide (len > 0) &&
       st.activeRegions.contains rid &&
       decide (spec.localLo ≤ addr ∧ addr + len ≤ spec.localHi) &&
       noActiveOverlapExcept st.slots [] addr (addr + len) then
      let newSlot : SlotInfo :=
        { lo := addr, hi := addr + len, qty := qty, region := rid, status := .owned 0 false }
      some { st with slots := insertSlot st.slots dst newSlot }
    else none
  | .Read src addr =>
    match lookupSlot st.slots src with
    | none => none
    | some s =>
      if st.activeRegions.contains s.region &&
         decide (s.lo ≤ addr ∧ addr < s.hi) &&
         slotEffectivePerm s != .none then
        some st
      else none
  | .Write dst addr _ =>
    match lookupSlot st.slots dst with
    | none => none
    | some s =>
      if st.activeRegions.contains s.region &&
         decide (s.lo ≤ addr ∧ addr < s.hi) &&
         slotEffectivePerm s == .exclusive then
        some st
      else none
  | .Move src dst =>
    match lookupSlot st.slots src with
    | none => none
    | some s =>
      if (lookupSlot st.slots dst).isNone &&
         st.activeRegions.contains s.region &&
         s.qty != .Zero &&
         s.status == .owned 0 false &&
         decide (s.lo < s.hi) then
        let slots1 := updateSlot st.slots src { s with status := .moved }
        let slots2 := insertSlot slots1 dst { s with status := .owned 0 false }
        some { st with slots := slots2 }
      else none
  | .BorrowShared owner loan =>
    match lookupSlot st.slots owner with
    | none => none
    | some s =>
      if (lookupSlot st.slots loan).isNone &&
         st.activeRegions.contains s.region &&
         s.qty != .Zero then
        match s.status with
        | .owned sc false =>
          let slots1 := updateSlot st.slots owner { s with status := .owned (sc + 1) false }
          let slots2 := insertSlot slots1 loan { s with status := .sharedBorrow owner }
          some { st with slots := slots2 }
        | .sharedInput =>
          let slots2 := insertSlot st.slots loan { s with status := .sharedBorrow owner }
          some { st with slots := slots2 }
        | _ => none
      else none
  | .BorrowMut owner loan =>
    match lookupSlot st.slots owner with
    | none => none
    | some s =>
      if (lookupSlot st.slots loan).isNone &&
         st.activeRegions.contains s.region &&
         s.qty != .Zero &&
         s.status == .owned 0 false &&
         decide (s.lo < s.hi) then
        let slots1 := updateSlot st.slots owner { s with status := .owned 0 true }
        let slots2 := insertSlot slots1 loan { s with status := .mutBorrow owner }
        some { st with slots := slots2 }
      else none
  | .EndBorrow loan =>
    match lookupSlot st.slots loan with
    | none => none
    | some ls =>
      match ls.status with
      | .sharedBorrow owner =>
        match lookupSlot st.slots owner with
        | none => none
        | some os =>
          if owner == loan then none else
          match os.status with
          | .owned (sc + 1) false =>
            if sc == 0 && !noActiveOverlapExcept st.slots [owner, loan] os.lo os.hi then
              none
            else
              let slots1 := updateSlot st.slots loan { ls with status := .dead }
              let slots2 := updateSlot slots1 owner { os with status := .owned sc false }
              some { st with slots := slots2 }
          | .sharedInput =>
            let slots1 := updateSlot st.slots loan { ls with status := .dead }
            some { st with slots := slots1 }
          | _ => none
      | .mutBorrow owner =>
        match lookupSlot st.slots owner with
        | none => none
        | some os =>
          if owner != loan && os.status == .owned 0 true &&
             os.lo == ls.lo && os.hi == ls.hi && os.qty == ls.qty then
            let slots1 := updateSlot st.slots loan { ls with status := .dead }
            let slots2 := updateSlot slots1 owner { os with status := .owned 0 false }
            some { st with slots := slots2 }
          else none
      | _ => none
  | .RegionEnter rid =>
    if rid != 0 && !st.activeRegions.contains rid && !st.exitedRegions.contains rid then
      some { st with activeRegions := rid :: st.activeRegions }
    else none
  | .RegionExit rid =>
    match st.activeRegions with
    | top :: rest =>
      if top == rid && rid != 0 && !rest.contains rid then
        let slots' := st.slots.map fun (k, s) =>
          if s.region == rid then (k, { s with status := .dead }) else (k, s)
        some { slots := slots', activeRegions := rest, exitedRegions := rid :: st.exitedRegions }
      else none
    | [] => none
  | .SplitFrame parent left right lLo lHi rLo rHi =>
    match lookupSlot st.slots parent with
    | none => none
    | some ps =>
      if left != right &&
         (lookupSlot st.slots left).isNone &&
         (lookupSlot st.slots right).isNone &&
         st.activeRegions.contains ps.region &&
         ps.qty != .Zero &&
         ps.status == .owned 0 false &&
         decide (lLo < lHi ∧ rLo < rHi) &&
         decide (ps.lo ≤ lLo ∧ lHi ≤ ps.hi ∧ ps.lo ≤ rLo ∧ rHi ≤ ps.hi) &&
         rangesDisjoint lLo lHi rLo rHi then
        let slots1 := updateSlot st.slots parent { ps with status := .split left right }
        let slots2 := insertSlot slots1 left { ps with lo := lLo, hi := lHi, status := .owned 0 false }
        let slots3 := insertSlot slots2 right { ps with lo := rLo, hi := rHi, status := .owned 0 false }
        some { st with slots := slots3 }
      else none
  | .JoinFrame left right parent =>
    match lookupSlot st.slots parent, lookupSlot st.slots left, lookupSlot st.slots right with
    | some ps, some ls, some rs =>
      if left != right &&
         parent != left &&
         parent != right &&
         st.activeRegions.contains ps.region &&
         ps.status == .split left right &&
         ls.status == .owned 0 false &&
         rs.status == .owned 0 false &&
         noActiveOverlapExcept st.slots [parent, left, right] ps.lo ps.hi then
        let slots1 := updateSlot st.slots left { ls with status := .dead }
        let slots2 := updateSlot slots1 right { rs with status := .dead }
        let slots3 := updateSlot slots2 parent { ps with status := .owned 0 false }
        some { st with slots := slots3 }
      else none
    | _, _, _ => none
  | .Call _ cspec argNodes =>
    let localOk :=
      decide (cspec.localHi ≤ cspec.localLo) ||
      (decide (spec.localLo ≤ cspec.localLo ∧ cspec.localHi ≤ spec.localHi) &&
       noActiveOverlapExcept st.slots [] cspec.localLo cspec.localHi)
    if checkCallArgs st argNodes cspec.inputs && checkSpecOutputs cspec && localOk then
      some st
    else none

/-- Single-step executable transition of the universal QTT checker. -/
def stepQtt (spec : QttSpec) (st : QttState) (node : GraphNode) : Option QttState :=
  match node.qty with
  | .Zero => some st
  | .One | .Many => stepQttOp spec st node.op

/-- Execute `stepQtt` across all nodes of a `GraphIR`. -/
def runQtt (spec : QttSpec) (st : QttState) : List GraphNode → Option QttState
  | [] => some st
  | n :: rest =>
    match stepQtt spec st n with
    | none => none
    | some st' => runQtt spec st' rest

/-- **Executable Checker #1**: Universal QTT linear-ownership / borrow / region / frame checker. -/
def checkQtt (g : GraphIR) : Bool :=
  checkBoundaryCaps g.spec g.params &&
  (runQtt g.spec (initQttState g) g.nodes).isSome

/-! ### Section 5: Pluggable Safety Game Checkers #2–#4 (`RustBorrow`, `RegionGame`, `SepLogicGame`) -/

/-- Borrow-checker domain status (no lexical regions, no separation-logic split frames). -/
inductive BorrowStatus where
  | owned        (sharedCount : Nat) (mutBorrowed : Bool)
  | sharedInput
  | sharedBorrow (owner : NodeId)
  | mutBorrow    (owner : NodeId)
  | moved
  | dead
  deriving DecidableEq, Repr

structure BorrowSlot where
  lo     : Addr
  hi     : Addr
  qty    : Qty
  status : BorrowStatus
  deriving DecidableEq, Repr

abbrev BorrowState := List (NodeId × BorrowSlot)

def borrowSlotToQtt (bs : BorrowSlot) : SlotInfo where
  lo     := bs.lo
  hi     := bs.hi
  qty    := bs.qty
  region := 0
  status :=
    match bs.status with
    | .owned sc mb    => .owned sc mb
    | .sharedInput    => .sharedInput
    | .sharedBorrow o => .sharedBorrow o
    | .mutBorrow o    => .mutBorrow o
    | .moved          => .moved
    | .dead           => .dead

def borrowStateToQtt (bst : BorrowState) : QttState where
  slots         := bst.map fun (k, s) => (k, borrowSlotToQtt s)
  activeRegions := [0]
  exitedRegions := []

def borrowEffectivePerm (bs : BorrowSlot) : Perm :=
  slotEffectivePerm (borrowSlotToQtt bs)

def lookupBorrow (bst : BorrowState) (id : NodeId) : Option BorrowSlot :=
  match bst with
  | [] => none
  | (k, s) :: rest => if k == id then some s else lookupBorrow rest id

def updateBorrow (bst : BorrowState) (id : NodeId) (s' : BorrowSlot) : BorrowState :=
  bst.map fun (k, s) => if k == id then (k, s') else (k, s)

def noBorrowOverlapExcept (bst : BorrowState) (exclude : List NodeId) (lo hi : Addr) : Bool :=
  bst.all fun (k, s) =>
    exclude.contains k || borrowEffectivePerm s == .none || rangesDisjoint lo hi s.lo s.hi

def initBorrowState (g : GraphIR) : BorrowState :=
  g.params.map fun (nid, c) =>
    let st :=
      match c.qty with
      | .Zero => .dead
      | .One | .Many =>
        match c.perm with
        | .exclusive => .owned 0 false
        | .shared    => .sharedInput
        | .none      => .dead
    (nid, { lo := c.addrLo, hi := c.addrHi, qty := c.qty, status := st })

def checkBorrowCallArgs (bst : BorrowState) (argNodes : List NodeId) (inputs : List BoundaryCap) : Bool :=
  (argNodes.length == inputs.length) &&
  noDupNats argNodes &&
  (argNodes.zip inputs).all fun (argId, cap) =>
    match cap.qty with
    | .Zero => true
    | .One | .Many =>
      match lookupBorrow bst argId with
      | none => false
      | some s =>
        decide (s.lo ≤ cap.addrLo ∧ cap.addrHi ≤ s.hi) &&
        match cap.perm with
        | .none => true
        | .exclusive => borrowEffectivePerm s == .exclusive
        | .shared => borrowEffectivePerm s != .none

def stepRustBorrowOp (spec : QttSpec) (bst : BorrowState) (op : Op) : Option BorrowState :=
  match op with
  | .Alloc dst addr len _ rid qty =>
    if rid == 0 &&
       (lookupBorrow bst dst).isNone &&
       qty != .Zero &&
       decide (len > 0) &&
       decide (spec.localLo ≤ addr ∧ addr + len ≤ spec.localHi) &&
       noBorrowOverlapExcept bst [] addr (addr + len) then
      some ((dst, { lo := addr, hi := addr + len, qty := qty, status := .owned 0 false }) :: bst)
    else none
  | .Read src addr =>
    match lookupBorrow bst src with
    | none => none
    | some s =>
      if decide (s.lo ≤ addr ∧ addr < s.hi) && borrowEffectivePerm s != .none then some bst
      else none
  | .Write dst addr _ =>
    match lookupBorrow bst dst with
    | none => none
    | some s =>
      if decide (s.lo ≤ addr ∧ addr < s.hi) && borrowEffectivePerm s == .exclusive then some bst
      else none
  | .Move src dst =>
    match lookupBorrow bst src with
    | none => none
    | some s =>
      if (lookupBorrow bst dst).isNone &&
         s.qty != .Zero &&
         s.status == .owned 0 false &&
         decide (s.lo < s.hi) then
        let b1 := updateBorrow bst src { s with status := .moved }
        some ((dst, { s with status := .owned 0 false }) :: b1)
      else none
  | .BorrowShared owner loan =>
    match lookupBorrow bst owner with
    | none => none
    | some s =>
      if (lookupBorrow bst loan).isNone && s.qty != .Zero then
        match s.status with
        | .owned sc false =>
          let b1 := updateBorrow bst owner { s with status := .owned (sc + 1) false }
          some ((loan, { s with status := .sharedBorrow owner }) :: b1)
        | .sharedInput =>
          some ((loan, { s with status := .sharedBorrow owner }) :: bst)
        | _ => none
      else none
  | .BorrowMut owner loan =>
    match lookupBorrow bst owner with
    | none => none
    | some s =>
      if (lookupBorrow bst loan).isNone &&
         s.qty != .Zero &&
         s.status == .owned 0 false &&
         decide (s.lo < s.hi) then
        let b1 := updateBorrow bst owner { s with status := .owned 0 true }
        some ((loan, { s with status := .mutBorrow owner }) :: b1)
      else none
  | .EndBorrow loan =>
    match lookupBorrow bst loan with
    | none => none
    | some ls =>
      match ls.status with
      | .sharedBorrow owner =>
        match lookupBorrow bst owner with
        | none => none
        | some os =>
          if owner == loan then none else
          match os.status with
          | .owned (sc + 1) false =>
            if sc == 0 && !noBorrowOverlapExcept bst [owner, loan] os.lo os.hi then none
            else
              let b1 := updateBorrow bst loan { ls with status := .dead }
              some (updateBorrow b1 owner { os with status := .owned sc false })
          | .sharedInput =>
            some (updateBorrow bst loan { ls with status := .dead })
          | _ => none
      | .mutBorrow owner =>
        match lookupBorrow bst owner with
        | none => none
        | some os =>
          if owner != loan && os.status == .owned 0 true &&
             os.lo == ls.lo && os.hi == ls.hi && os.qty == ls.qty then
            let b1 := updateBorrow bst loan { ls with status := .dead }
            some (updateBorrow b1 owner { os with status := .owned 0 false })
          else none
      | _ => none
  | .Call _ cspec argNodes =>
    let localOk :=
      decide (cspec.localHi ≤ cspec.localLo) ||
      (decide (spec.localLo ≤ cspec.localLo ∧ cspec.localHi ≤ spec.localHi) &&
       noBorrowOverlapExcept bst [] cspec.localLo cspec.localHi)
    if checkBorrowCallArgs bst argNodes cspec.inputs && checkSpecOutputs cspec && localOk then
      some bst
    else none
  | .RegionEnter _ | .RegionExit _ | .SplitFrame _ _ _ _ _ _ _ | .JoinFrame _ _ _ => none

def stepRustBorrow (spec : QttSpec) (bst : BorrowState) (node : GraphNode) : Option BorrowState :=
  match node.qty with
  | .Zero => some bst
  | .One | .Many => stepRustBorrowOp spec bst node.op

def runRustBorrow (spec : QttSpec) (bst : BorrowState) : List GraphNode → Option BorrowState
  | [] => some bst
  | n :: rest =>
    match stepRustBorrow spec bst n with
    | none => none
    | some bst' => runRustBorrow spec bst' rest

/-- **Executable Checker #2**: Pluggable Rust Borrow-Checker game (`&T` / `&mut T` / move / NLL). -/
def checkRustBorrow (g : GraphIR) : Bool :=
  checkBoundaryCaps g.spec g.params &&
  (runRustBorrow g.spec (initBorrowState g) g.nodes).isSome

/-! #### Pluggable Checker #3: Lexical / Arena Region Calculus Game (`checkRegionGame`) -/

inductive RegionStatus where
  | owned
  | sharedInput
  | moved
  | dead
  deriving DecidableEq, Repr

structure RegionSlot where
  lo     : Addr
  hi     : Addr
  qty    : Qty
  region : RegionId
  status : RegionStatus
  deriving DecidableEq, Repr

structure RegionState where
  slots         : List (NodeId × RegionSlot)
  activeRegions : List RegionId
  exitedRegions : List RegionId
  deriving DecidableEq, Repr

def regionSlotToQtt (rs : RegionSlot) : SlotInfo where
  lo     := rs.lo
  hi     := rs.hi
  qty    := rs.qty
  region := rs.region
  status :=
    match rs.status with
    | .owned       => .owned 0 false
    | .sharedInput => .sharedInput
    | .moved       => .moved
    | .dead        => .dead

def regionStateToQtt (rst : RegionState) : QttState where
  slots         := rst.slots.map fun (k, s) => (k, regionSlotToQtt s)
  activeRegions := rst.activeRegions
  exitedRegions := rst.exitedRegions

def regionEffectivePerm (rs : RegionSlot) : Perm :=
  slotEffectivePerm (regionSlotToQtt rs)

def lookupRegion (slots : List (NodeId × RegionSlot)) (id : NodeId) : Option RegionSlot :=
  match slots with
  | [] => none
  | (k, s) :: rest => if k == id then some s else lookupRegion rest id

def updateRegion (slots : List (NodeId × RegionSlot)) (id : NodeId) (s' : RegionSlot) :
    List (NodeId × RegionSlot) :=
  slots.map fun (k, s) => if k == id then (k, s') else (k, s)

def noRegionOverlap (slots : List (NodeId × RegionSlot)) (lo hi : Addr) : Bool :=
  slots.all fun (_, s) => regionEffectivePerm s == .none || rangesDisjoint lo hi s.lo s.hi

def initRegionState (g : GraphIR) : RegionState where
  slots := g.params.map fun (nid, c) =>
    let st :=
      match c.qty with
      | .Zero => .dead
      | .One | .Many =>
        match c.perm with
        | .exclusive => .owned
        | .shared    => .sharedInput
        | .none      => .dead
    (nid, { lo := c.addrLo, hi := c.addrHi, qty := c.qty, region := 0, status := st })
  activeRegions := [0]
  exitedRegions := []

def checkRegionCallArgs (rst : RegionState) (argNodes : List NodeId) (inputs : List BoundaryCap) : Bool :=
  (argNodes.length == inputs.length) &&
  noDupNats argNodes &&
  (argNodes.zip inputs).all fun (argId, cap) =>
    match cap.qty with
    | .Zero => true
    | .One | .Many =>
      match lookupRegion rst.slots argId with
      | none => false
      | some s =>
        rst.activeRegions.contains s.region &&
        decide (s.lo ≤ cap.addrLo ∧ cap.addrHi ≤ s.hi) &&
        match cap.perm with
        | .none => true
        | .exclusive => regionEffectivePerm s == .exclusive
        | .shared => regionEffectivePerm s != .none

def stepRegionGameOp (spec : QttSpec) (rst : RegionState) (op : Op) : Option RegionState :=
  match op with
  | .RegionEnter rid =>
    if rid != 0 && !rst.activeRegions.contains rid && !rst.exitedRegions.contains rid then
      some { rst with activeRegions := rid :: rst.activeRegions }
    else none
  | .RegionExit rid =>
    match rst.activeRegions with
    | top :: rest =>
      if top == rid && rid != 0 && !rest.contains rid then
        let slots' := rst.slots.map fun (k, s) =>
          if s.region == rid then (k, { s with status := .dead }) else (k, s)
        some { slots := slots', activeRegions := rest, exitedRegions := rid :: rst.exitedRegions }
      else none
    | [] => none
  | .Alloc dst addr len _ rid qty =>
    if (lookupRegion rst.slots dst).isNone &&
       qty != .Zero &&
       decide (len > 0) &&
       rst.activeRegions.contains rid &&
       decide (spec.localLo ≤ addr ∧ addr + len ≤ spec.localHi) &&
       noRegionOverlap rst.slots addr (addr + len) then
      let ns : RegionSlot := { lo := addr, hi := addr + len, qty := qty, region := rid, status := .owned }
      some { rst with slots := (dst, ns) :: rst.slots }
    else none
  | .Read src addr =>
    match lookupRegion rst.slots src with
    | none => none
    | some s =>
      if rst.activeRegions.contains s.region &&
         decide (s.lo ≤ addr ∧ addr < s.hi) &&
         regionEffectivePerm s != .none then some rst
      else none
  | .Write dst addr _ =>
    match lookupRegion rst.slots dst with
    | none => none
    | some s =>
      if rst.activeRegions.contains s.region &&
         decide (s.lo ≤ addr ∧ addr < s.hi) &&
         regionEffectivePerm s == .exclusive then some rst
      else none
  | .Move src dst =>
    match lookupRegion rst.slots src with
    | none => none
    | some s =>
      if (lookupRegion rst.slots dst).isNone &&
         rst.activeRegions.contains s.region &&
         s.qty != .Zero &&
         s.status == .owned &&
         decide (s.lo < s.hi) then
        let s1 := updateRegion rst.slots src { s with status := .moved }
        some { rst with slots := (dst, { s with status := .owned }) :: s1 }
      else none
  | .Call _ cspec argNodes =>
    let localOk :=
      decide (cspec.localHi ≤ cspec.localLo) ||
      (decide (spec.localLo ≤ cspec.localLo ∧ cspec.localHi ≤ spec.localHi) &&
       noRegionOverlap rst.slots cspec.localLo cspec.localHi)
    if checkRegionCallArgs rst argNodes cspec.inputs && checkSpecOutputs cspec && localOk then
      some rst
    else none
  | .BorrowShared _ _ | .BorrowMut _ _ | .EndBorrow _
  | .SplitFrame _ _ _ _ _ _ _ | .JoinFrame _ _ _ => none

def stepRegionGame (spec : QttSpec) (rst : RegionState) (node : GraphNode) : Option RegionState :=
  match node.qty with
  | .Zero => some rst
  | .One | .Many => stepRegionGameOp spec rst node.op

def runRegionGame (spec : QttSpec) (rst : RegionState) : List GraphNode → Option RegionState
  | [] => some rst
  | n :: rest =>
    match stepRegionGame spec rst n with
    | none => none
    | some rst' => runRegionGame spec rst' rest

/-- **Executable Checker #3**: Pluggable Lexical / Arena Region Calculus game (`T in r`). -/
def checkRegionGame (g : GraphIR) : Bool :=
  checkBoundaryCaps g.spec g.params &&
  (runRegionGame g.spec (initRegionState g) g.nodes).isSome

/-! #### Pluggable Checker #4: Separation Logic Frame Game (`checkSepLogicGame`) -/

inductive SepStatus where
  | owned
  | sharedInput
  | split (left right : NodeId)
  | moved
  | dead
  deriving DecidableEq, Repr

structure SepSlot where
  lo     : Addr
  hi     : Addr
  qty    : Qty
  status : SepStatus
  deriving DecidableEq, Repr

abbrev SepState := List (NodeId × SepSlot)

def sepSlotToQtt (ss : SepSlot) : SlotInfo where
  lo     := ss.lo
  hi     := ss.hi
  qty    := ss.qty
  region := 0
  status :=
    match ss.status with
    | .owned       => .owned 0 false
    | .sharedInput => .sharedInput
    | .split l r   => .split l r
    | .moved       => .moved
    | .dead        => .dead

def sepStateToQtt (sst : SepState) : QttState where
  slots         := sst.map fun (k, s) => (k, sepSlotToQtt s)
  activeRegions := [0]
  exitedRegions := []

def sepEffectivePerm (ss : SepSlot) : Perm :=
  slotEffectivePerm (sepSlotToQtt ss)

def lookupSep (sst : SepState) (id : NodeId) : Option SepSlot :=
  match sst with
  | [] => none
  | (k, s) :: rest => if k == id then some s else lookupSep rest id

def updateSep (sst : SepState) (id : NodeId) (s' : SepSlot) : SepState :=
  sst.map fun (k, s) => if k == id then (k, s') else (k, s)

def noSepOverlapExcept (sst : SepState) (exclude : List NodeId) (lo hi : Addr) : Bool :=
  sst.all fun (k, s) =>
    exclude.contains k || sepEffectivePerm s == .none || rangesDisjoint lo hi s.lo s.hi

def initSepState (g : GraphIR) : SepState :=
  g.params.map fun (nid, c) =>
    let st :=
      match c.qty with
      | .Zero => .dead
      | .One | .Many =>
        match c.perm with
        | .exclusive => .owned
        | .shared    => .sharedInput
        | .none      => .dead
    (nid, { lo := c.addrLo, hi := c.addrHi, qty := c.qty, status := st })

def checkSepCallArgs (sst : SepState) (argNodes : List NodeId) (inputs : List BoundaryCap) : Bool :=
  (argNodes.length == inputs.length) &&
  noDupNats argNodes &&
  (argNodes.zip inputs).all fun (argId, cap) =>
    match cap.qty with
    | .Zero => true
    | .One | .Many =>
      match lookupSep sst argId with
      | none => false
      | some s =>
        decide (s.lo ≤ cap.addrLo ∧ cap.addrHi ≤ s.hi) &&
        match cap.perm with
        | .none => true
        | .exclusive => sepEffectivePerm s == .exclusive
        | .shared => sepEffectivePerm s != .none

def stepSepLogicGameOp (spec : QttSpec) (sst : SepState) (op : Op) : Option SepState :=
  match op with
  | .Alloc dst addr len _ rid qty =>
    if rid == 0 &&
       (lookupSep sst dst).isNone &&
       qty != .Zero &&
       decide (len > 0) &&
       decide (spec.localLo ≤ addr ∧ addr + len ≤ spec.localHi) &&
       noSepOverlapExcept sst [] addr (addr + len) then
      some ((dst, { lo := addr, hi := addr + len, qty := qty, status := .owned }) :: sst)
    else none
  | .Read src addr =>
    match lookupSep sst src with
    | none => none
    | some s =>
      if decide (s.lo ≤ addr ∧ addr < s.hi) && sepEffectivePerm s != .none then some sst
      else none
  | .Write dst addr _ =>
    match lookupSep sst dst with
    | none => none
    | some s =>
      if decide (s.lo ≤ addr ∧ addr < s.hi) && sepEffectivePerm s == .exclusive then some sst
      else none
  | .Move src dst =>
    match lookupSep sst src with
    | none => none
    | some s =>
      if (lookupSep sst dst).isNone &&
         s.qty != .Zero &&
         s.status == .owned &&
         decide (s.lo < s.hi) then
        let s1 := updateSep sst src { s with status := .moved }
        some ((dst, { s with status := .owned }) :: s1)
      else none
  | .SplitFrame parent left right lLo lHi rLo rHi =>
    match lookupSep sst parent with
    | none => none
    | some ps =>
      if left != right &&
         (lookupSep sst left).isNone &&
         (lookupSep sst right).isNone &&
         ps.qty != .Zero &&
         ps.status == .owned &&
         decide (lLo < lHi ∧ rLo < rHi) &&
         decide (ps.lo ≤ lLo ∧ lHi ≤ ps.hi ∧ ps.lo ≤ rLo ∧ rHi ≤ ps.hi) &&
         rangesDisjoint lLo lHi rLo rHi then
        let s1 := updateSep sst parent { ps with status := .split left right }
        let s2 := (left, { ps with lo := lLo, hi := lHi, status := .owned }) :: s1
        some ((right, { ps with lo := rLo, hi := rHi, status := .owned }) :: s2)
      else none
  | .JoinFrame left right parent =>
    match lookupSep sst parent, lookupSep sst left, lookupSep sst right with
    | some ps, some ls, some rs =>
      if left != right &&
         parent != left &&
         parent != right &&
         ps.status == .split left right &&
         ls.status == .owned &&
         rs.status == .owned &&
         noSepOverlapExcept sst [parent, left, right] ps.lo ps.hi then
        let s1 := updateSep sst left { ls with status := .dead }
        let s2 := updateSep s1 right { rs with status := .dead }
        some (updateSep s2 parent { ps with status := .owned })
      else none
    | _, _, _ => none
  | .Call _ cspec argNodes =>
    let localOk :=
      decide (cspec.localHi ≤ cspec.localLo) ||
      (decide (spec.localLo ≤ cspec.localLo ∧ cspec.localHi ≤ spec.localHi) &&
       noSepOverlapExcept sst [] cspec.localLo cspec.localHi)
    if checkSepCallArgs sst argNodes cspec.inputs && checkSpecOutputs cspec && localOk then
      some sst
    else none
  | .BorrowShared _ _ | .BorrowMut _ _ | .EndBorrow _ | .RegionEnter _ | .RegionExit _ => none

def stepSepLogicGame (spec : QttSpec) (sst : SepState) (node : GraphNode) : Option SepState :=
  match node.qty with
  | .Zero => some sst
  | .One | .Many => stepSepLogicGameOp spec sst node.op

def runSepLogicGame (spec : QttSpec) (sst : SepState) : List GraphNode → Option SepState
  | [] => some sst
  | n :: rest =>
    match stepSepLogicGame spec sst n with
    | none => none
    | some sst' => runSepLogicGame spec sst' rest

/-- **Executable Checker #4**: Pluggable Separation Logic `P * Q` Frame game (`SplitFrame`/`JoinFrame`). -/
def checkSepLogicGame (g : GraphIR) : Bool :=
  checkBoundaryCaps g.spec g.params &&
  (runSepLogicGame g.spec (initSepState g) g.nodes).isSome

/-! ### Section 6: Soundness Proof of `checkQtt` (`checkQtt_sound` & `checkQtt_boundary_sound`) -/

private def stateToSemConfig (st : QttState) (m : Mem) : SemConfig where
  mem     := m
  frames  := fun nid =>
    match lookupSlot st.slots nid with
    | none => emptyFrame
    | some s => slotFrame s
  regions := fun nid =>
    match lookupSlot st.slots nid with
    | none => 0
    | some s => s.region
  liveReg := fun r => st.activeRegions.contains r = true

/-- Static-to-semantic invariant preserved across every step of `checkQtt`. -/
private structure QttInv (spec : QttSpec) (st : QttState) : Prop where
  noDup : noDupNats (st.slots.map Prod.fst) = true
  disj  : SemPairwiseDisjoint (fun nid =>
            match lookupSlot st.slots nid with
            | none => emptyFrame
            | some s => slotFrame s)
  foot  : ∀ nid s, lookupSlot st.slots nid = some s →
            (slotEffectivePerm s = .exclusive →
              ∀ a, s.lo ≤ a ∧ a < s.hi → specFootprint spec a = .exclusive) ∧
            (∀ sc mb, s.status = .owned sc mb → s.qty ≠ .Zero →
              ∀ a, s.lo ≤ a ∧ a < s.hi → specFootprint spec a = .exclusive) ∧
            (∀ l r, s.status = .split l r → s.qty ≠ .Zero →
              ∀ a, s.lo ≤ a ∧ a < s.hi → specFootprint spec a = .exclusive)

private theorem not_contains_of_lookupSlot_none {slots : List (NodeId × SlotInfo)} {k : NodeId}
    (h : lookupSlot slots k = none) :
    (slots.map Prod.fst).contains k = false := by
  induction slots with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    simp only [lookupSlot] at h
    split at h
    · cases h
    · rename_i hne
      simp only [beq_iff_eq] at hne
      simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨fun heq => hne heq.symm, ih h⟩

private theorem lookupSlot_mem {slots : List (NodeId × SlotInfo)} {k : NodeId} {s : SlotInfo}
    (h : lookupSlot slots k = some s) : (k, s) ∈ slots := by
  induction slots with
  | nil => simp [lookupSlot] at h
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    simp only [lookupSlot] at h
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq
      simp only [Option.some.injEq] at h
      subst heq; subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem lookupSlot_update_same {slots : List (NodeId × SlotInfo)} {k : NodeId}
    {s0 s' : SlotInfo} (h : lookupSlot slots k = some s0) :
    lookupSlot (updateSlot slots k s') k = some s' := by
  induction slots with
  | nil => simp [lookupSlot] at h
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [lookupSlot] at h
    by_cases heq : k0 = k
    · subst heq; simp [updateSlot, lookupSlot]
    · have hf : (k0 == k) = false := beq_false_of_ne heq
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      simpa [updateSlot, lookupSlot, heq] using ih h

private theorem lookupSlot_update_other {slots : List (NodeId × SlotInfo)} {k k' : NodeId}
    {s' : SlotInfo} (hne : k' ≠ k) :
    lookupSlot (updateSlot slots k s') k' = lookupSlot slots k' := by
  induction slots with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    by_cases h1 : k0 = k
    · subst h1
      simpa [updateSlot, lookupSlot, Ne.symm hne] using ih
    · by_cases h2 : k0 = k'
      · subst h2; simp [updateSlot, lookupSlot, h1]
      · simpa [updateSlot, lookupSlot, h1, h2] using ih

private theorem updateSlot_keys (slots : List (NodeId × SlotInfo)) (k : NodeId) (s' : SlotInfo) :
    (updateSlot slots k s').map Prod.fst = slots.map Prod.fst := by
  induction slots with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, v0⟩
    simp only [updateSlot, List.map_cons]
    by_cases h : (k0 == k) = true
    · simp only [h, ↓reduceIte]; exact congrArg (k0 :: ·) ih
    · have hf : (k0 == k) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact congrArg (k0 :: ·) ih

private theorem insertSlot_noDup {slots : List (NodeId × SlotInfo)} {k : NodeId} {s : SlotInfo}
    (hnd : noDupNats (slots.map Prod.fst) = true)
    (hnone : lookupSlot slots k = none) :
    noDupNats ((insertSlot slots k s).map Prod.fst) = true := by
  simp only [insertSlot, List.map_cons, noDupNats, Bool.and_eq_true, Bool.not_eq_true']
  exact ⟨not_contains_of_lookupSlot_none hnone, hnd⟩

private theorem lookupSlot_insert_same (slots : List (NodeId × SlotInfo)) (k : NodeId) (s : SlotInfo) :
    lookupSlot (insertSlot slots k s) k = some s := by
  simp [insertSlot, lookupSlot]

private theorem lookupSlot_insert_other (slots : List (NodeId × SlotInfo)) {k k' : NodeId} (s : SlotInfo)
    (hne : k' ≠ k) :
    lookupSlot (insertSlot slots k s) k' = lookupSlot slots k' := by
  have hb : (k == k') = false := beq_false_of_ne (Ne.symm hne)
  simp [insertSlot, lookupSlot, hb]

private theorem lookupSlot_map_region_exit (slots : List (NodeId × SlotInfo)) (rid : RegionId) (k : NodeId) :
    lookupSlot (slots.map fun (id, s) => if s.region == rid then (id, { s with status := .dead }) else (id, s)) k =
      (lookupSlot slots k).map fun s => if s.region == rid then { s with status := .dead } else s := by
  induction slots with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    by_cases hr : s0.region = rid
    · by_cases hk : k0 = k
      · subst hk; simp [lookupSlot, hr]
      · simpa [lookupSlot, hr, hk] using ih
    · by_cases hk : k0 = k
      · subst hk; simp [lookupSlot, hr]
      · simpa [lookupSlot, hr, hk] using ih

private theorem map_region_exit_keys (slots : List (NodeId × SlotInfo)) (rid : RegionId) :
    (slots.map fun (id, s) => if s.region == rid then (id, { s with status := .dead }) else (id, s)).map Prod.fst =
      slots.map Prod.fst := by
  induction slots with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    simp only [List.map_cons]
    by_cases hr : (s0.region == rid) = true
    · simp only [hr, ↓reduceIte]; exact congrArg (k0 :: ·) ih
    · have hrf : (s0.region == rid) = false := Bool.eq_false_iff.mpr hr
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]; exact congrArg (k0 :: ·) ih

private theorem rangePermCompat_sound {lo1 hi1 lo2 hi2 : Addr} {p1 p2 : Perm}
    (h : rangePermCompat lo1 hi1 p1 lo2 hi2 p2 = true) :
    FrameDisjoint (rangeFrame lo1 hi1 p1) (rangeFrame lo2 hi2 p2) := by
  simp only [rangePermCompat, Bool.or_eq_true] at h
  rcases h with hp | hd
  · intro a
    simp only [rangeFrame]
    cases p1 <;> cases p2 <;> simp [permCompatBool] at hp
    all_goals (split <;> split <;> trivial)
  · simp only [rangesDisjoint, decide_eq_true_eq] at hd
    exact rangeFrame_disjoint_of_bounds hd

private theorem noActiveOverlapExcept_sound {slots : List (NodeId × SlotInfo)}
    {exclude : List NodeId} {lo hi : Addr}
    (h : noActiveOverlapExcept slots exclude lo hi = true)
    {k : NodeId} {s : SlotInfo} (hlook : lookupSlot slots k = some s)
    (hnot : exclude.contains k = false) (p : Perm) :
    FrameDisjoint (rangeFrame lo hi p) (slotFrame s) := by
  have hmem := lookupSlot_mem hlook
  simp only [noActiveOverlapExcept, List.all_eq_true] at h
  have hk := h (k, s) hmem
  simp only [hnot, Bool.false_or, Bool.or_eq_true, beq_iff_eq, rangesDisjoint, decide_eq_true_eq] at hk
  rcases hk with hnone | hdisj
  · unfold slotFrame
    rw [hnone, rangeFrame_none]
    exact FrameDisjoint.empty_right _
  · exact rangeFrame_disjoint_of_bounds hdisj

private theorem capsFrame_exclusive_of_mem {cs : List BoundaryCap} {c : BoundaryCap}
    (hmem : c ∈ cs) (hq : c.qty ≠ .Zero) (hp : c.perm = .exclusive)
    {a : Addr} (ha : c.addrLo ≤ a ∧ a < c.addrHi) :
    capsFrame cs a = .exclusive := by
  induction cs with
  | nil => cases hmem
  | cons hd rest ih =>
    simp only [capsFrame, FrameUnion]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hcf : capFrame c a = .exclusive := by
        cases hq' : c.qty with
        | Zero => exact False.elim (hq hq')
        | One => simp [capFrame, hq', rangeFrame, ha, hp]
        | Many => simp [capFrame, hq', rangeFrame, ha, hp]
      rw [hcf]
      cases capsFrame rest a <;> rfl
    · rw [ih hrest]
      cases capFrame hd a <;> rfl

private theorem capsFrame_non_none_of_mem {cs : List BoundaryCap} {c : BoundaryCap}
    (hmem : c ∈ cs) (hq : c.qty ≠ .Zero) (hp : c.perm ≠ .none)
    {a : Addr} (ha : c.addrLo ≤ a ∧ a < c.addrHi) :
    capsFrame cs a ≠ .none := by
  induction cs with
  | nil => cases hmem
  | cons hd rest ih =>
    simp only [capsFrame, FrameUnion]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have hcf : capFrame c a = c.perm := by
        cases hq' : c.qty with
        | Zero => exact False.elim (hq hq')
        | One => simp [capFrame, hq', rangeFrame, ha]
        | Many => simp [capFrame, hq', rangeFrame, ha]
      rw [hcf]
      cases hp' : c.perm with
      | none => exact False.elim (hp hp')
      | shared => cases capsFrame rest a <;> decide
      | exclusive => cases capsFrame rest a <;> decide
    · have hne := ih hrest
      cases h1 : capFrame hd a <;> cases h2 : capsFrame rest a
      · exact False.elim (hne h2)
      all_goals decide

private theorem specFootprint_exclusive_of_input {spec : QttSpec} {a : Addr}
    (h : capsFrame spec.inputs a = .exclusive) :
    specFootprint spec a = .exclusive := by
  simp only [specFootprint, FrameUnion, h]
  cases rangeFrame spec.localLo spec.localHi .exclusive a <;> rfl

private theorem specFootprint_exclusive_of_local {spec : QttSpec} {a : Addr}
    (h : spec.localLo ≤ a ∧ a < spec.localHi) :
    specFootprint spec a = .exclusive := by
  simp only [specFootprint, FrameUnion, rangeFrame, h, and_self, ↓reduceIte]
  cases capsFrame spec.inputs a <;> rfl

private theorem checkSpecOutputs_sound {spec : QttSpec} (h : checkSpecOutputs spec = true) :
    (∀ a, capsFrame spec.outputs a = .exclusive → capsFrame spec.inputs a = .exclusive) ∧
    (∀ a, capsFrame spec.outputs a = .shared → capsFrame spec.inputs a ≠ .none) := by
  simp only [checkSpecOutputs, List.all_eq_true] at h
  suffices ∀ (outs : List BoundaryCap),
      (∀ c ∈ outs, capCoveredBy c spec.inputs = true) →
      (∀ a, capsFrame outs a = .exclusive → capsFrame spec.inputs a = .exclusive) ∧
      (∀ a, capsFrame outs a = .shared → capsFrame spec.inputs a ≠ .none) from
    this spec.outputs h
  intro outs houts
  induction outs with
  | nil =>
    constructor <;> (intro a ha; simp [capsFrame, emptyFrame] at ha)
  | cons c rest ih =>
    have hc := houts c List.mem_cons_self
    have hrest := ih (fun x hx => houts x (List.mem_cons_of_mem _ hx))
    constructor
    · intro a ha
      simp only [capsFrame, FrameUnion] at ha
      cases h1 : capFrame c a <;> cases h2 : capsFrame rest a <;> simp [h1, h2, PermJoin] at ha
      · exact hrest.1 a h2
      · exact hrest.1 a h2
      · cases hq : c.qty with
        | Zero => simp [capFrame, hq, emptyFrame] at h1
        | One | Many =>
          simp only [capFrame, hq, rangeFrame] at h1
          split at h1
          · rename_i hin
            simp only [capCoveredBy, hq, h1, List.any_eq_true, Bool.and_eq_true,
              bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hc
            rcases hc with ⟨c0, hmem, ⟨hq0, hp0⟩, hlo, hhi⟩
            exact capsFrame_exclusive_of_mem hmem hq0 hp0
              ⟨Nat.le_trans hlo hin.1, Nat.lt_of_lt_of_le hin.2 hhi⟩
          · cases h1
      · cases hq : c.qty with
        | Zero => simp [capFrame, hq, emptyFrame] at h1
        | One | Many =>
          simp only [capFrame, hq, rangeFrame] at h1
          split at h1
          · rename_i hin
            simp only [capCoveredBy, hq, h1, List.any_eq_true, Bool.and_eq_true,
              bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hc
            rcases hc with ⟨c0, hmem, ⟨hq0, hp0⟩, hlo, hhi⟩
            exact capsFrame_exclusive_of_mem hmem hq0 hp0
              ⟨Nat.le_trans hlo hin.1, Nat.lt_of_lt_of_le hin.2 hhi⟩
          · cases h1
      · exact hrest.1 a h2
    · intro a ha
      simp only [capsFrame, FrameUnion] at ha
      cases h1 : capFrame c a <;> cases h2 : capsFrame rest a <;> simp [h1, h2, PermJoin] at ha
      · exact hrest.2 a h2
      · cases hq : c.qty with
        | Zero => simp [capFrame, hq, emptyFrame] at h1
        | One | Many =>
          simp only [capFrame, hq, rangeFrame] at h1
          split at h1
          · rename_i hin
            simp only [capCoveredBy, hq, h1, List.any_eq_true, Bool.and_eq_true,
              bne_iff_ne, decide_eq_true_eq] at hc
            rcases hc with ⟨c0, hmem, ⟨hq0, hp0⟩, hlo, hhi⟩
            exact capsFrame_non_none_of_mem hmem hq0 hp0
              ⟨Nat.le_trans hlo hin.1, Nat.lt_of_lt_of_le hin.2 hhi⟩
          · cases h1
      · exact hrest.2 a h2

private theorem capToSlot_frame (c : BoundaryCap) :
    slotFrame (capToSlot c) = capFrame c := by
  cases hq : c.qty <;> cases hp : c.perm <;>
    simp [slotFrame, capToSlot, slotEffectivePerm, capFrame, hq, hp, rangeFrame_none]

private theorem lookupSlot_initQttState (params : List (NodeId × BoundaryCap)) (nid : NodeId) :
    lookupSlot (params.map fun (k, c) => (k, capToSlot c)) nid =
      (lookupParamCap params nid).map capToSlot := by
  induction params with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, c0⟩
    simp only [List.map_cons, lookupSlot, lookupParamCap]
    split
    · rfl
    · exact ih

private theorem initQttState_semConfig_eq (g : GraphIR) (m0 : Mem) :
    stateToSemConfig (initQttState g) m0 = initSemConfig g m0 := by
  simp only [stateToSemConfig, initQttState, initSemConfig]
  congr 1
  · funext nid
    rw [lookupSlot_initQttState]
    cases lookupParamCap g.params nid with
    | none => rfl
    | some c => exact capToSlot_frame c
  · funext nid
    rw [lookupSlot_initQttState]
    cases lookupParamCap g.params nid <;> rfl
  · funext r
    simp

private theorem lookupParamCap_mem {ps : List (NodeId × BoundaryCap)} {k : NodeId} {c : BoundaryCap}
    (h : lookupParamCap ps k = some c) : (k, c) ∈ ps := by
  induction ps with
  | nil => simp [lookupParamCap] at h
  | cons hd rest ih =>
    rcases hd with ⟨k0, c0⟩
    simp only [lookupParamCap] at h
    split at h
    · rename_i heq
      simp only [beq_iff_eq] at heq
      simp only [Option.some.injEq] at h
      subst heq; subst h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem initQttState_inv (g : GraphIR) (hbc : checkBoundaryCaps g.spec g.params = true) :
    QttInv g.spec (initQttState g) := by
  simp only [checkBoundaryCaps, Bool.and_eq_true, beq_iff_eq] at hbc
  rcases hbc with ⟨⟨⟨hmap, hnd⟩, _⟩, hgo⟩
  have hkeys : ((initQttState g).slots.map Prod.fst) = g.params.map Prod.fst := by
    simp [initQttState, List.map_map, Function.comp_def]
  refine ⟨by rw [hkeys]; exact hnd, ?_, ?_⟩
  · suffices ∀ (ps : List (NodeId × BoundaryCap)),
        checkBoundaryCaps.go g.spec ps = true →
        SemPairwiseDisjoint (fun nid =>
          match lookupSlot (ps.map fun (k, c) => (k, capToSlot c)) nid with
          | none => emptyFrame
          | some s => slotFrame s) from
      this g.params hgo
    intro ps hps
    induction ps with
    | nil =>
      intro k1 k2 _
      exact FrameDisjoint.empty_left _
    | cons hd rest ih =>
      rcases hd with ⟨k0, c0⟩
      simp only [checkBoundaryCaps.go, Bool.and_eq_true] at hps
      rcases hps with ⟨⟨⟨_, _⟩, hrest⟩, hgoRest⟩
      have ihDisj := ih hgoRest
      intro k1 k2 hne; dsimp only
      simp only [List.map_cons, lookupSlot]
      by_cases h1 : (k0 == k1) = true
      · have hk1 : k0 = k1 := beq_iff_eq.mp h1
        have h2 : (k0 == k2) = false := beq_false_of_ne (by rw [hk1]; exact hne)
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        cases hl2 : lookupSlot (rest.map fun (k, c) => (k, capToSlot c)) k2 with
        | none => exact FrameDisjoint.empty_right _
        | some s2 =>
          rw [lookupSlot_initQttState] at hl2
          cases hp2 : lookupParamCap rest k2 with
          | none => rw [hp2] at hl2; cases hl2
          | some c2 =>
            rw [hp2] at hl2; simp only [Option.map_some, Option.some.injEq] at hl2
            subst hl2
            have hmem2 := lookupParamCap_mem hp2
            simp only [List.all_eq_true] at hrest
            have hcompat := hrest (k2, c2) hmem2
            dsimp only
            rw [capToSlot_frame, capToSlot_frame]
            have hf1 : capFrame c0 = rangeFrame c0.addrLo c0.addrHi
                (match c0.qty with | .Zero => .none | _ => c0.perm) := by
              cases hq : c0.qty <;> simp [capFrame, hq, rangeFrame_none]
            have hf2 : capFrame c2 = rangeFrame c2.addrLo c2.addrHi
                (match c2.qty with | .Zero => .none | _ => c2.perm) := by
              cases hq : c2.qty <;> simp [capFrame, hq, rangeFrame_none]
            rw [hf1, hf2]
            exact rangePermCompat_sound hcompat
      · have h1f : (k0 == k1) = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (k0 == k2) = true
        · simp only [h2, ↓reduceIte]
          cases hl1 : lookupSlot (rest.map fun (k, c) => (k, capToSlot c)) k1 with
          | none => exact FrameDisjoint.empty_left _
          | some s1 =>
            rw [lookupSlot_initQttState] at hl1
            cases hp1 : lookupParamCap rest k1 with
            | none => rw [hp1] at hl1; cases hl1
            | some c1 =>
              rw [hp1] at hl1; simp only [Option.map_some, Option.some.injEq] at hl1
              subst hl1
              have hmem1 := lookupParamCap_mem hp1
              simp only [List.all_eq_true] at hrest
              have hcompat := hrest (k1, c1) hmem1
              dsimp only
              rw [capToSlot_frame, capToSlot_frame]
              have hf1 : capFrame c0 = rangeFrame c0.addrLo c0.addrHi
                  (match c0.qty with | .Zero => .none | _ => c0.perm) := by
                cases hq : c0.qty <;> simp [capFrame, hq, rangeFrame_none]
              have hf2 : capFrame c1 = rangeFrame c1.addrLo c1.addrHi
                  (match c1.qty with | .Zero => .none | _ => c1.perm) := by
                cases hq : c1.qty <;> simp [capFrame, hq, rangeFrame_none]
              rw [hf1, hf2]
              exact (rangePermCompat_sound hcompat).symm
        · have h2f : (k0 == k2) = false := Bool.eq_false_iff.mpr h2
          simp only [h2f, Bool.false_eq_true, ↓reduceIte]
          exact ihDisj k1 k2 hne
  · intro nid s hlook
    simp only [initQttState] at hlook
    rw [lookupSlot_initQttState] at hlook
    cases hp : lookupParamCap g.params nid with
    | none => rw [hp] at hlook; cases hlook
    | some c =>
      rw [hp] at hlook
      simp only [Option.map_some, Option.some.injEq] at hlook
      subst hlook
      have hmemP := lookupParamCap_mem hp
      have hmemIn : c ∈ g.spec.inputs := by
        rw [← hmap]
        exact List.mem_map.mpr ⟨(nid, c), hmemP, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro hex a ha
        cases hq : c.qty <;> cases hcp : c.perm <;>
          simp [capToSlot, slotEffectivePerm, hq, hcp] at hex
        all_goals
          exact specFootprint_exclusive_of_input
            (capsFrame_exclusive_of_mem hmemIn (by simp [hq]) hcp ha)
      · intro sc mb hst hq a ha
        cases hq' : c.qty <;> cases hcp : c.perm <;>
          simp [capToSlot, hq', hcp] at hst
        all_goals
          exact specFootprint_exclusive_of_input
            (capsFrame_exclusive_of_mem hmemIn hq hcp ha)
      · intro l r hst _
        cases hq' : c.qty <;> cases hcp : c.perm <;> simp [capToSlot, hq', hcp] at hst

/-- Helper: if `capsFrame inputs a = .exclusive`, some `c ∈ inputs` covers `a` exclusively. -/
private theorem mem_of_capsFrame_exclusive {cs : List BoundaryCap} {a : Addr}
    (h : capsFrame cs a = .exclusive) :
    ∃ c ∈ cs, c.qty ≠ .Zero ∧ c.perm = .exclusive ∧ c.addrLo ≤ a ∧ a < c.addrHi := by
  induction cs with
  | nil => simp [capsFrame, emptyFrame] at h
  | cons c rest ih =>
    simp only [capsFrame, FrameUnion] at h
    cases h1 : capFrame c a with
    | exclusive =>
      cases hq : c.qty with
      | Zero => simp [capFrame, hq, emptyFrame] at h1
      | One | Many =>
        simp only [capFrame, hq, rangeFrame] at h1
        split at h1
        · rename_i hin
          exact ⟨c, List.mem_cons_self, by simp [hq], h1, hin.1, hin.2⟩
        · cases h1
    | none =>
      rw [h1, PermJoin.none_left] at h
      rcases ih h with ⟨c0, hmem, hrest⟩
      exact ⟨c0, List.mem_cons_of_mem _ hmem, hrest⟩
    | shared =>
      cases h2 : capsFrame rest a with
      | exclusive =>
        rcases ih h2 with ⟨c0, hmem, hrest⟩
        exact ⟨c0, List.mem_cons_of_mem _ hmem, hrest⟩
      | none => rw [h1, h2] at h; cases h
      | shared => rw [h1, h2] at h; cases h

private theorem mem_zip_of_mem_right {α β : Type} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {y : β} (hy : y ∈ ys) :
    ∃ x, (x, y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => cases hy
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y0 ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨x, List.mem_cons_self⟩
      · rcases ih hlen hy' with ⟨x', hx'⟩
        exact ⟨x', List.mem_cons_of_mem _ hx'⟩

/-- Core single-op soundness theorem for all 12 runtime ops of `stepQttOp`. -/
private theorem stepQttOp_sound {spec : QttSpec} {env : CalleeEnv} {st st' : QttState}
    {op : Op} {m : Mem}
    (hinv : QttInv spec st)
    (hcall : match op with | .Call cid cspec _ => RefinesSpec (env cid) cspec | _ => True)
    (hstep : stepQttOp spec st op = some st') :
    QttInv spec st' ∧
    SafeOpObligation (stateToSemConfig st m) op (stateToSemConfig st' (stepOpErased env m op)) ∧
    (∀ a, specFootprint spec a ≠ .exclusive → stepOpErased env m op a = m a) := by
  cases op with
  | Alloc dst addr len initVal rid qty =>
    simp only [stepQttOp, Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne,
      decide_eq_true_eq] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep
      subst hstep
      rcases hcond with ⟨⟨⟨⟨⟨hnone, hqnz⟩, hlen⟩, hrid⟩, hlocLo, hlocHi⟩, hnoOv⟩
      let newSlot : SlotInfo :=
        { lo := addr, hi := addr + len, qty := qty, region := rid, status := .owned 0 false }
      have hpermNew : slotEffectivePerm newSlot = .exclusive := by
        cases hq : qty with
        | Zero => exact False.elim (hqnz hq)
        | One | Many => simp [newSlot, slotEffectivePerm, hq]
      have hdisj' : SemPairwiseDisjoint (fun nid =>
          match lookupSlot (insertSlot st.slots dst newSlot) nid with
          | none => emptyFrame
          | some s => slotFrame s) := by
        intro k1 k2 hne; dsimp only
        by_cases hk1 : k1 = dst
        · subst hk1
          rw [lookupSlot_insert_same, lookupSlot_insert_other _ _ (Ne.symm hne)]
          cases hl2 : lookupSlot st.slots k2 with
          | none => exact FrameDisjoint.empty_right _
          | some s2 => exact noActiveOverlapExcept_sound hnoOv hl2 rfl (slotEffectivePerm newSlot)
        · rw [lookupSlot_insert_other _ _ hk1]
          by_cases hk2 : k2 = dst
          · subst hk2
            rw [lookupSlot_insert_same]
            cases hl1 : lookupSlot st.slots k1 with
            | none => exact FrameDisjoint.empty_left _
            | some s1 =>
              exact (noActiveOverlapExcept_sound hnoOv hl1 rfl (slotEffectivePerm newSlot)).symm
          · rw [lookupSlot_insert_other _ _ hk2]
            exact hinv.disj k1 k2 hne
      have hfoot' : ∀ nid s, lookupSlot (insertSlot st.slots dst newSlot) nid = some s →
          (slotEffectivePerm s = .exclusive →
            ∀ a, s.lo ≤ a ∧ a < s.hi → specFootprint spec a = .exclusive) ∧
          (∀ sc mb, s.status = .owned sc mb → s.qty ≠ .Zero →
            ∀ a, s.lo ≤ a ∧ a < s.hi → specFootprint spec a = .exclusive) ∧
          (∀ l r, s.status = .split l r → s.qty ≠ .Zero →
            ∀ a, s.lo ≤ a ∧ a < s.hi → specFootprint spec a = .exclusive) := by
        intro nid s hlook
        by_cases hkd : nid = dst
        · subst hkd
          rw [lookupSlot_insert_same] at hlook
          simp only [Option.some.injEq] at hlook; subst hlook
          refine ⟨?_, ?_, ?_⟩
          · intro _ a ha
            exact specFootprint_exclusive_of_local ⟨Nat.le_trans hlocLo ha.1, Nat.lt_of_lt_of_le ha.2 hlocHi⟩
          · intro _ _ _ _ a ha
            exact specFootprint_exclusive_of_local ⟨Nat.le_trans hlocLo ha.1, Nat.lt_of_lt_of_le ha.2 hlocHi⟩
          · intro l r hsp _; simp [newSlot] at hsp
        · rw [lookupSlot_insert_other _ _ hkd] at hlook
          exact hinv.foot nid s hlook
      refine ⟨⟨insertSlot_noDup hinv.noDup hnone, hdisj', hfoot'⟩, ?_, ?_⟩
      · simp only [SafeOpObligation, stateToSemConfig]
        refine ⟨hrid, hlen, ?_, ?_⟩
        · intro k
          cases hlk : lookupSlot st.slots k with
          | none => exact FrameDisjoint.empty_right _
          | some sk => exact noActiveOverlapExcept_sound hnoOv hlk rfl .exclusive
        · intro a ha
          refine ⟨?_, ?_⟩
          · simp [stepOpErased, eraseOp, stepRuntime, ha]
          · rw [lookupSlot_insert_same]
            simp [slotFrame, hpermNew, rangeFrame, newSlot, ha]
      · intro a hne
        simp only [stepOpErased, eraseOp, stepRuntime]
        split
        · rename_i hin
          exact False.elim (hne (specFootprint_exclusive_of_local
            ⟨Nat.le_trans hlocLo hin.1, Nat.lt_of_lt_of_le hin.2 hlocHi⟩))
        · rfl
    · cases hstep

  | Read src addr =>
    simp only [stepQttOp] at hstep
    cases hl : lookupSlot st.slots src with
    | none => simp only [hl] at hstep; cases hstep
    | some s =>
      simp only [hl] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hcond
        rcases hcond with ⟨⟨hrid, hlo, hhi⟩, hperm⟩
        refine ⟨hinv, ?_, fun _ _ => rfl⟩
        simp only [SafeOpObligation, stateToSemConfig, hl]
        refine ⟨hrid, ?_⟩
        cases hp : slotEffectivePerm s with
        | none => exact False.elim (hperm hp)
        | exclusive => left; simp [Exclusive, slotFrame, hp, rangeFrame, hlo, hhi]
        | shared => right; simp [Shared, slotFrame, hp, rangeFrame, hlo, hhi]
      · cases hstep

  | Write dst addr val =>
    simp only [stepQttOp] at hstep
    cases hl : lookupSlot st.slots dst with
    | none => simp only [hl] at hstep; cases hstep
    | some s =>
      simp only [hl] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨hrid, hlo, hhi⟩, hexcl⟩
        have hfoot := (hinv.foot dst s hl).1 hexcl addr ⟨hlo, hhi⟩
        refine ⟨hinv, ?_, ?_⟩
        · simp only [SafeOpObligation, stateToSemConfig, hl]
          refine ⟨hrid, ?_, ?_, ?_⟩
          · simp [Exclusive, slotFrame, hexcl, rangeFrame, hlo, hhi]
          · intro k hne
            have hd := hinv.disj dst k (Ne.symm hne)
            simpa [hl] using hd
          · refine ⟨?_, ?_⟩
            · simp [stepOpErased, eraseOp, stepRuntime]
            · simp [slotFrame, hexcl, rangeFrame, hlo, hhi]
        · intro a hne
          simp only [stepOpErased, eraseOp, stepRuntime]
          split
          · rename_i heq; subst heq; exact False.elim (hne hfoot)
          · rfl
      · cases hstep

  | Move src dst =>
    simp only [stepQttOp] at hstep
    cases hl : lookupSlot st.slots src with
    | none => simp only [hl] at hstep; cases hstep
    | some s =>
      simp only [hl] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, beq_iff_eq,
          decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨hnone, hrid⟩, hqnz⟩, hst⟩, hlt⟩
        have hneDS : dst ≠ src := fun heq => by rw [heq, hl] at hnone; cases hnone
        have hpermOld : slotEffectivePerm s = .exclusive := by
          cases hq : s.qty with
          | Zero => exact False.elim (hqnz hq)
          | One | Many => simp [slotEffectivePerm, hq, hst]
        let sMoved : SlotInfo := { s with status := .moved }
        let sNew : SlotInfo := { s with status := .owned 0 false }
        have hframeNew : slotFrame sNew = slotFrame s := by
          simp [slotFrame, sNew, slotEffectivePerm, hst]
        have hframeMoved : slotFrame sMoved = emptyFrame := by
          cases hq : s.qty <;> simp [slotFrame, sMoved, slotEffectivePerm, hq, rangeFrame_none]
        let slots1 := updateSlot st.slots src sMoved
        let slots2 := insertSlot slots1 dst sNew
        have hnone1 : lookupSlot slots1 dst = none := by
          rw [lookupSlot_update_other hneDS]; exact hnone
        have hnoDup' : noDupNats (slots2.map Prod.fst) = true := by
          apply insertSlot_noDup _ hnone1
          rw [updateSlot_keys]; exact hinv.noDup
        have hdisj' : SemPairwiseDisjoint (fun nid =>
            match lookupSlot slots2 nid with
            | none => emptyFrame
            | some x => slotFrame x) := by
          intro k1 k2 hne; dsimp only
          by_cases hk1d : k1 = dst
          · subst hk1d
            rw [lookupSlot_insert_same, lookupSlot_insert_other _ _ (Ne.symm hne)]
            by_cases hk2s : k2 = src
            · subst hk2s
              rw [lookupSlot_update_same hl]; simp only [hframeMoved]
              exact FrameDisjoint.empty_right _
            · rw [lookupSlot_update_other hk2s]; simp only [hframeNew]
              have hd := hinv.disj src k2 (Ne.symm hk2s)
              simpa [hl] using hd
          · rw [lookupSlot_insert_other _ _ hk1d]
            by_cases hk2d : k2 = dst
            · subst hk2d
              rw [lookupSlot_insert_same]
              by_cases hk1s : k1 = src
              · subst hk1s
                rw [lookupSlot_update_same hl]; simp only [hframeMoved]
                exact FrameDisjoint.empty_left _
              · rw [lookupSlot_update_other hk1s]; simp only [hframeNew]
                have hd := hinv.disj k1 src hk1s
                simpa [hl] using hd
            · rw [lookupSlot_insert_other _ _ hk2d]
              by_cases hk1s : k1 = src
              · subst hk1s
                rw [lookupSlot_update_same hl]; simp only [hframeMoved]
                exact FrameDisjoint.empty_left _
              · rw [lookupSlot_update_other hk1s]
                by_cases hk2s : k2 = src
                · subst hk2s
                  rw [lookupSlot_update_same hl]; simp only [hframeMoved]
                  exact FrameDisjoint.empty_right _
                · rw [lookupSlot_update_other hk2s]
                  exact hinv.disj k1 k2 hne
        have hfoot' : ∀ nid x, lookupSlot slots2 nid = some x →
            (slotEffectivePerm x = .exclusive →
              ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
            (∀ sc mb, x.status = .owned sc mb → x.qty ≠ .Zero →
              ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
            (∀ l r, x.status = .split l r → x.qty ≠ .Zero →
              ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) := by
          intro nid x hlook
          by_cases hkd : nid = dst
          · subst hkd
            rw [lookupSlot_insert_same] at hlook
            simp only [Option.some.injEq] at hlook; subst hlook
            have hsrc := (hinv.foot src s hl).1 hpermOld
            refine ⟨fun _ => hsrc, fun _ _ _ _ => hsrc, fun _ _ hsp _ => by simp [sNew] at hsp⟩
          · rw [lookupSlot_insert_other _ _ hkd] at hlook
            by_cases hks : nid = src
            · subst hks
              rw [lookupSlot_update_same hl] at hlook
              simp only [Option.some.injEq] at hlook; subst hlook
              refine ⟨(fun hex => by cases hq : s.qty <;> simp [sMoved, slotEffectivePerm, hq] at hex),
                (fun _ _ hs _ => by simp [sMoved] at hs),
                (fun _ _ hs _ => by simp [sMoved] at hs)⟩
            · rw [lookupSlot_update_other hks] at hlook
              exact hinv.foot nid x hlook
        refine ⟨⟨hnoDup', hdisj', hfoot'⟩, ?_, fun _ _ => rfl⟩
        simp only [SafeOpObligation, stateToSemConfig, hl]
        refine ⟨hrid, ⟨s.lo, ?_⟩, ?_, ?_⟩
        · simp [Exclusive, slotFrame, hpermOld, rangeFrame, hlt]
        · rw [lookupSlot_insert_other _ _ (Ne.symm hneDS), lookupSlot_update_same hl]
          exact hframeMoved
        · rw [lookupSlot_insert_same]
          exact hframeNew
      · cases hstep

  | BorrowShared owner loan =>
    simp only [stepQttOp] at hstep
    cases hl : lookupSlot st.slots owner with
    | none => simp only [hl] at hstep; cases hstep
    | some s =>
      simp only [hl] at hstep
      split at hstep
      · rename_i hcond
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne] at hcond
        rcases hcond with ⟨⟨hnone, hrid⟩, hqnz⟩
        have hneLO : loan ≠ owner := fun heq => by rw [heq, hl] at hnone; cases hnone
        cases hst : s.status with
        | owned sc mb =>
          cases mb with
          | true => simp only [hst] at hstep; cases hstep
          | false =>
            simp only [hst] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
            let sOwn : SlotInfo := { s with status := .owned (sc + 1) false }
            let sLoan : SlotInfo := { s with status := .sharedBorrow owner }
            let slots1 := updateSlot st.slots owner sOwn
            let slots2 := insertSlot slots1 loan sLoan
            have hpermOld : slotEffectivePerm s ≠ .none := by
              cases hq : s.qty with
              | Zero => exact False.elim (hqnz hq)
              | One | Many => cases sc <;> simp [slotEffectivePerm, hq, hst]
            have hpermOwn : slotEffectivePerm sOwn = .shared := by
              cases hq : s.qty with
              | Zero => exact False.elim (hqnz hq)
              | One | Many => simp [sOwn, slotEffectivePerm, hq]
            have hpermLoan : slotEffectivePerm sLoan = .shared := by
              cases hq : s.qty with
              | Zero => exact False.elim (hqnz hq)
              | One | Many => simp [sLoan, slotEffectivePerm, hq]
            have hweaken : ∀ f, FrameDisjoint (slotFrame s) f →
                FrameDisjoint (rangeFrame s.lo s.hi .shared) f := by
              intro f hd a
              have h0 := hd a
              simp only [slotFrame, rangeFrame] at h0 ⊢
              split
              · rename_i hin
                simp only [hin, and_self, ↓reduceIte] at h0
                exact PermCompat.weaken_to_shared h0 hpermOld
              · trivial
            have hnone1 : lookupSlot slots1 loan = none := by
              rw [lookupSlot_update_other hneLO]; exact hnone
            have hnoDup' : noDupNats (slots2.map Prod.fst) = true := by
              apply insertSlot_noDup _ hnone1
              rw [updateSlot_keys]; exact hinv.noDup
            have hdisj' : SemPairwiseDisjoint (fun nid =>
                match lookupSlot slots2 nid with
                | none => emptyFrame
                | some x => slotFrame x) := by
              intro k1 k2 hne; dsimp only
              by_cases hk1l : k1 = loan
              · subst hk1l
                rw [lookupSlot_insert_same, lookupSlot_insert_other _ _ (Ne.symm hne)]
                by_cases hk2o : k2 = owner
                · subst hk2o
                  rw [lookupSlot_update_same hl]; dsimp only
                  intro a; simp only [slotFrame, hpermLoan, hpermOwn, rangeFrame, sLoan, sOwn]
                  split <;> trivial
                · rw [lookupSlot_update_other hk2o]
                  have hd := hinv.disj owner k2 (Ne.symm hk2o)
                  simp only [hl] at hd
                  simpa [slotFrame, hpermLoan, sLoan] using hweaken _ hd
              · rw [lookupSlot_insert_other _ _ hk1l]
                by_cases hk2l : k2 = loan
                · subst hk2l
                  rw [lookupSlot_insert_same]
                  by_cases hk1o : k1 = owner
                  · subst hk1o
                    rw [lookupSlot_update_same hl]; dsimp only
                    intro a; simp only [slotFrame, hpermLoan, hpermOwn, rangeFrame, sLoan, sOwn]
                    split <;> trivial
                  · rw [lookupSlot_update_other hk1o]
                    have hd := hinv.disj owner k1 (Ne.symm hk1o)
                    simp only [hl] at hd
                    exact FrameDisjoint.symm (by simpa [slotFrame, hpermLoan, sLoan] using hweaken _ hd)
                · rw [lookupSlot_insert_other _ _ hk2l]
                  by_cases hk1o : k1 = owner
                  · subst k1
                    rw [lookupSlot_update_same hl, lookupSlot_update_other (Ne.symm hne)]
                    have hd := hinv.disj owner k2 hne
                    simp only [hl] at hd
                    simpa [slotFrame, hpermOwn, sOwn] using hweaken _ hd
                  · rw [lookupSlot_update_other hk1o]
                    by_cases hk2o : k2 = owner
                    · subst k2
                      rw [lookupSlot_update_same hl]
                      have hd := hinv.disj owner k1 (Ne.symm hk1o)
                      simp only [hl] at hd
                      exact FrameDisjoint.symm (by simpa [slotFrame, hpermOwn, sOwn] using hweaken _ hd)
                    · rw [lookupSlot_update_other hk2o]
                      exact hinv.disj k1 k2 hne
            have hfoot' : ∀ nid x, lookupSlot slots2 nid = some x →
                (slotEffectivePerm x = .exclusive →
                  ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
                (∀ sc' mb', x.status = .owned sc' mb' → x.qty ≠ .Zero →
                  ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
                (∀ l r, x.status = .split l r → x.qty ≠ .Zero →
                  ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) := by
              intro nid x hlook
              by_cases hkl : nid = loan
              · subst hkl
                rw [lookupSlot_insert_same] at hlook
                simp only [Option.some.injEq] at hlook; subst hlook
                refine ⟨(fun hex => by rw [hpermLoan] at hex; cases hex),
                  (fun _ _ hs _ => by simp [sLoan] at hs),
                  (fun _ _ hs _ => by simp [sLoan] at hs)⟩
              · rw [lookupSlot_insert_other _ _ hkl] at hlook
                by_cases hko : nid = owner
                · subst nid
                  rw [lookupSlot_update_same hl] at hlook
                  simp only [Option.some.injEq] at hlook; subst hlook
                  have hsrc := (hinv.foot owner s hl).2.1 sc false hst hqnz
                  refine ⟨(fun hex => by rw [hpermOwn] at hex; cases hex),
                    fun _ _ _ _ => hsrc,
                    (fun _ _ hs _ => by simp [sOwn] at hs)⟩
                · rw [lookupSlot_update_other hko] at hlook
                  exact hinv.foot nid x hlook
            refine ⟨⟨hnoDup', hdisj', hfoot'⟩, ?_, fun _ _ => rfl⟩
            simp only [SafeOpObligation, stateToSemConfig, hl]
            refine ⟨hrid, ?_⟩
            intro a ha
            have hin : s.lo ≤ a ∧ a < s.hi := by
              simp only [slotFrame, rangeFrame] at ha
              split at ha
              · assumption
              · exact False.elim (ha rfl)
            rw [lookupSlot_insert_other _ _ (Ne.symm hneLO), lookupSlot_update_same hl,
              lookupSlot_insert_same]
            exact ⟨by simp [Shared, slotFrame, hpermOwn, sOwn, rangeFrame, hin],
                   by simp [Shared, slotFrame, hpermLoan, sLoan, rangeFrame, hin]⟩
        | sharedInput =>
          simp only [hst] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
          let sLoan : SlotInfo := { s with status := .sharedBorrow owner }
          let slots2 := insertSlot st.slots loan sLoan
          have hpermOld : slotEffectivePerm s = .shared := by
            cases hq : s.qty with
            | Zero => exact False.elim (hqnz hq)
            | One | Many => simp [slotEffectivePerm, hq, hst]
          have hpermLoan : slotEffectivePerm sLoan = .shared := by
            cases hq : s.qty with
            | Zero => exact False.elim (hqnz hq)
            | One | Many => simp [sLoan, slotEffectivePerm, hq]
          have hframeEq : slotFrame sLoan = slotFrame s := by
            simp [slotFrame, sLoan, hpermLoan, hpermOld]
          have hdisj' : SemPairwiseDisjoint (fun nid =>
              match lookupSlot slots2 nid with
              | none => emptyFrame
              | some x => slotFrame x) := by
            intro k1 k2 hne; dsimp only
            by_cases hk1l : k1 = loan
            · subst hk1l
              rw [lookupSlot_insert_same, lookupSlot_insert_other _ _ (Ne.symm hne)]
              by_cases hk2o : k2 = owner
              · subst hk2o; simp only [hl]
                intro a; simp only [slotFrame, hpermLoan, hpermOld, rangeFrame]
                split <;> trivial
              · simp only [hframeEq]
                have hd := hinv.disj owner k2 (Ne.symm hk2o)
                simpa [hl] using hd
            · rw [lookupSlot_insert_other _ _ hk1l]
              by_cases hk2l : k2 = loan
              · subst hk2l
                rw [lookupSlot_insert_same]; dsimp only
                by_cases hk1o : k1 = owner
                · subst hk1o; simp only [hl]
                  intro a; simp only [slotFrame, hpermLoan, hpermOld, rangeFrame]
                  split <;> trivial
                · simp only [hframeEq]
                  have hd := hinv.disj k1 owner hk1o
                  simpa [hl] using hd
              · rw [lookupSlot_insert_other _ _ hk2l]
                exact hinv.disj k1 k2 hne
          have hfoot' : ∀ nid x, lookupSlot slots2 nid = some x →
              (slotEffectivePerm x = .exclusive →
                ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
              (∀ sc' mb', x.status = .owned sc' mb' → x.qty ≠ .Zero →
                ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
              (∀ l r, x.status = .split l r → x.qty ≠ .Zero →
                ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) := by
            intro nid x hlook
            by_cases hkl : nid = loan
            · subst hkl
              rw [lookupSlot_insert_same] at hlook
              simp only [Option.some.injEq] at hlook; subst hlook
              refine ⟨(fun hex => by rw [hpermLoan] at hex; cases hex),
                (fun _ _ hs _ => by simp [sLoan] at hs),
                (fun _ _ hs _ => by simp [sLoan] at hs)⟩
            · rw [lookupSlot_insert_other _ _ hkl] at hlook
              exact hinv.foot nid x hlook
          refine ⟨⟨insertSlot_noDup hinv.noDup hnone, hdisj', hfoot'⟩, ?_, fun _ _ => rfl⟩
          simp only [SafeOpObligation, stateToSemConfig, hl]
          refine ⟨hrid, ?_⟩
          intro a ha
          have hin : s.lo ≤ a ∧ a < s.hi := by
            simp only [slotFrame, rangeFrame] at ha
            split at ha
            · assumption
            · exact False.elim (ha rfl)
          rw [lookupSlot_insert_other _ _ (Ne.symm hneLO), hl, lookupSlot_insert_same]
          exact ⟨by simp [Shared, slotFrame, hpermOld, rangeFrame, hin],
                 by simp [Shared, slotFrame, hpermLoan, sLoan, rangeFrame, hin]⟩
        | sharedBorrow _ => simp only [hst] at hstep; cases hstep
        | mutBorrow _ => simp only [hst] at hstep; cases hstep
        | split _ _ => simp only [hst] at hstep; cases hstep
        | moved => simp only [hst] at hstep; cases hstep
        | dead => simp only [hst] at hstep; cases hstep
      · cases hstep

  | BorrowMut owner loan =>
    simp only [stepQttOp] at hstep
    cases hl : lookupSlot st.slots owner with
    | none => simp only [hl] at hstep; cases hstep
    | some s =>
      simp only [hl] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, beq_iff_eq,
          decide_eq_true_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨hnone, hrid⟩, hqnz⟩, hst⟩, hlt⟩
        have hneLO : loan ≠ owner := fun heq => by rw [heq, hl] at hnone; cases hnone
        have hpermOld : slotEffectivePerm s = .exclusive := by
          cases hq : s.qty with
          | Zero => exact False.elim (hqnz hq)
          | One | Many => simp [slotEffectivePerm, hq, hst]
        let sOwn : SlotInfo := { s with status := .owned 0 true }
        let sLoan : SlotInfo := { s with status := .mutBorrow owner }
        have hframeOwn : slotFrame sOwn = emptyFrame := by
          cases hq : s.qty <;> simp [slotFrame, sOwn, slotEffectivePerm, hq, rangeFrame_none]
        have hpermLoan : slotEffectivePerm sLoan = .exclusive := by
          cases hq : s.qty with
          | Zero => exact False.elim (hqnz hq)
          | One | Many => simp [sLoan, slotEffectivePerm, hq]
        have hframeLoan : slotFrame sLoan = slotFrame s := by
          simp [slotFrame, sLoan, hpermLoan, hpermOld]
        let slots1 := updateSlot st.slots owner sOwn
        let slots2 := insertSlot slots1 loan sLoan
        have hnone1 : lookupSlot slots1 loan = none := by
          rw [lookupSlot_update_other hneLO]; exact hnone
        have hnoDup' : noDupNats (slots2.map Prod.fst) = true := by
          apply insertSlot_noDup _ hnone1
          rw [updateSlot_keys]; exact hinv.noDup
        have hdisj' : SemPairwiseDisjoint (fun nid =>
            match lookupSlot slots2 nid with
            | none => emptyFrame
            | some x => slotFrame x) := by
          intro k1 k2 hne; dsimp only
          by_cases hk1l : k1 = loan
          · subst hk1l
            rw [lookupSlot_insert_same, lookupSlot_insert_other _ _ (Ne.symm hne)]
            by_cases hk2o : k2 = owner
            · subst hk2o
              rw [lookupSlot_update_same hl]; simp only [hframeOwn]
              exact FrameDisjoint.empty_right _
            · rw [lookupSlot_update_other hk2o]; simp only [hframeLoan]
              have hd := hinv.disj owner k2 (Ne.symm hk2o)
              simpa [hl] using hd
          · rw [lookupSlot_insert_other _ _ hk1l]
            by_cases hk2l : k2 = loan
            · subst hk2l
              rw [lookupSlot_insert_same]
              by_cases hk1o : k1 = owner
              · subst hk1o
                rw [lookupSlot_update_same hl]; simp only [hframeOwn]
                exact FrameDisjoint.empty_left _
              · rw [lookupSlot_update_other hk1o]; simp only [hframeLoan]
                have hd := hinv.disj k1 owner hk1o
                simpa [hl] using hd
            · rw [lookupSlot_insert_other _ _ hk2l]
              by_cases hk1o : k1 = owner
              · subst hk1o
                rw [lookupSlot_update_same hl]; simp only [hframeOwn]
                exact FrameDisjoint.empty_left _
              · rw [lookupSlot_update_other hk1o]
                by_cases hk2o : k2 = owner
                · subst hk2o
                  rw [lookupSlot_update_same hl]; simp only [hframeOwn]
                  exact FrameDisjoint.empty_right _
                · rw [lookupSlot_update_other hk2o]
                  exact hinv.disj k1 k2 hne
        have hfoot' : ∀ nid x, lookupSlot slots2 nid = some x →
            (slotEffectivePerm x = .exclusive →
              ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
            (∀ sc' mb', x.status = .owned sc' mb' → x.qty ≠ .Zero →
              ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
            (∀ l r, x.status = .split l r → x.qty ≠ .Zero →
              ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) := by
          intro nid x hlook
          have hsrc := (hinv.foot owner s hl).1 hpermOld
          by_cases hkl : nid = loan
          · subst hkl
            rw [lookupSlot_insert_same] at hlook
            simp only [Option.some.injEq] at hlook; subst hlook
            refine ⟨fun _ => hsrc, fun _ _ hs _ => by simp [sLoan] at hs,
              fun _ _ hs _ => by simp [sLoan] at hs⟩
          · rw [lookupSlot_insert_other _ _ hkl] at hlook
            by_cases hko : nid = owner
            · subst hko
              rw [lookupSlot_update_same hl] at hlook
              simp only [Option.some.injEq] at hlook; subst hlook
              refine ⟨(fun hex => by cases hq : s.qty <;> simp [sOwn, slotEffectivePerm, hq] at hex),
                fun _ _ _ _ => hsrc,
                (fun _ _ hs _ => by simp [sOwn] at hs)⟩
            · rw [lookupSlot_update_other hko] at hlook
              exact hinv.foot nid x hlook
        refine ⟨⟨hnoDup', hdisj', hfoot'⟩, ?_, fun _ _ => rfl⟩
        simp only [SafeOpObligation, stateToSemConfig, hl]
        refine ⟨hrid, ⟨s.lo, ?_⟩, ?_, ?_⟩
        · simp [Exclusive, slotFrame, hpermOld, rangeFrame, hlt]
        · rw [lookupSlot_insert_other _ _ (Ne.symm hneLO), lookupSlot_update_same hl]
          exact hframeOwn
        · rw [lookupSlot_insert_same]
          exact hframeLoan
      · cases hstep

  | EndBorrow loan =>
    simp only [stepQttOp] at hstep
    cases hl : lookupSlot st.slots loan with
    | none => simp only [hl] at hstep; cases hstep
    | some ls =>
      simp only [hl] at hstep
      cases hlst : ls.status with
      | sharedBorrow owner =>
        simp only [hlst] at hstep
        cases ho : lookupSlot st.slots owner with
        | none => simp only [ho] at hstep; cases hstep
        | some os =>
          simp only [ho] at hstep
          by_cases heqOL : (owner == loan) = true
          · simp [heqOL] at hstep
          · have hneOL : owner ≠ loan := fun h => heqOL (beq_iff_eq.mpr h)
            have heqOLf : (owner == loan) = false := Bool.eq_false_iff.mpr heqOL
            simp only [heqOLf, Bool.false_eq_true, ↓reduceIte] at hstep
            cases host : os.status with
            | owned sc mb =>
              cases sc with
              | zero => simp only [host] at hstep; cases hstep
              | succ sc' =>
                cases mb with
                | true => simp only [host] at hstep; cases hstep
                | false =>
                  simp only [host] at hstep
                  split at hstep
                  · cases hstep
                  · rename_i hnotbad
                    simp only [Option.some.injEq] at hstep; subst hstep
                    let lsDead : SlotInfo := { ls with status := .dead }
                    let osNew : SlotInfo := { os with status := .owned sc' false }
                    let slots1 := updateSlot st.slots loan lsDead
                    let slots2 := updateSlot slots1 owner osNew
                    have hframeDead : slotFrame lsDead = emptyFrame := by
                      cases hq : ls.qty <;> simp [slotFrame, lsDead, slotEffectivePerm, hq, rangeFrame_none]
                    have ho1 : lookupSlot slots1 owner = some os := by
                      rw [lookupSlot_update_other hneOL]; exact ho
                    have hnoDup' : noDupNats (slots2.map Prod.fst) = true := by
                      rw [updateSlot_keys, updateSlot_keys]; exact hinv.noDup
                    have hdisj' : SemPairwiseDisjoint (fun nid =>
                        match lookupSlot slots2 nid with
                        | none => emptyFrame
                        | some x => slotFrame x) := by
                      intro k1 k2 hne; dsimp only
                      by_cases hk1o : k1 = owner
                      · subst k1
                        rw [lookupSlot_update_same ho1, lookupSlot_update_other (Ne.symm hne)]
                        by_cases hk2l : k2 = loan
                        · subst k2
                          rw [lookupSlot_update_same hl]; simp only [hframeDead]
                          exact FrameDisjoint.empty_right _
                        · rw [lookupSlot_update_other hk2l]
                          cases hsc0 : sc' with
                          | zero =>
                            have hnoOv : noActiveOverlapExcept st.slots [owner, loan] os.lo os.hi = true := by
                              cases hbo : noActiveOverlapExcept st.slots [owner, loan] os.lo os.hi
                              · simp [hsc0, hbo] at hnotbad
                              · rfl
                            cases hlk2 : lookupSlot st.slots k2 with
                            | none => exact FrameDisjoint.empty_right _
                            | some s2 =>
                              have hnotMem : ([owner, loan] : List NodeId).contains k2 = false := by
                                simp only [List.contains_cons, List.contains_nil, Bool.or_false,
                                  Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                                exact ⟨Ne.symm hne, hk2l⟩
                              exact noActiveOverlapExcept_sound hnoOv hlk2 hnotMem (slotEffectivePerm osNew)
                          | succ k =>
                            have hsame : slotFrame osNew = slotFrame os := by
                              cases hq : os.qty <;> simp [slotFrame, osNew, slotEffectivePerm, host, hsc0, hq]
                            simp only [hsame]
                            have hd := hinv.disj owner k2 hne
                            simpa [ho] using hd
                      · rw [lookupSlot_update_other hk1o]
                        by_cases hk2o : k2 = owner
                        · subst k2
                          rw [lookupSlot_update_same ho1]
                          by_cases hk1l : k1 = loan
                          · subst k1
                            rw [lookupSlot_update_same hl]; simp only [hframeDead]
                            exact FrameDisjoint.empty_left _
                          · rw [lookupSlot_update_other hk1l]
                            cases hsc0 : sc' with
                            | zero =>
                              have hnoOv : noActiveOverlapExcept st.slots [owner, loan] os.lo os.hi = true := by
                                cases hbo : noActiveOverlapExcept st.slots [owner, loan] os.lo os.hi
                                · simp [hsc0, hbo] at hnotbad
                                · rfl
                              cases hlk1 : lookupSlot st.slots k1 with
                              | none => exact FrameDisjoint.empty_left _
                              | some s1 =>
                                have hnotMem : ([owner, loan] : List NodeId).contains k1 = false := by
                                  simp only [List.contains_cons, List.contains_nil, Bool.or_false,
                                    Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                                  exact ⟨hk1o, hk1l⟩
                                exact (noActiveOverlapExcept_sound hnoOv hlk1 hnotMem (slotEffectivePerm osNew)).symm
                            | succ k =>
                              have hsame : slotFrame osNew = slotFrame os := by
                                cases hq : os.qty <;> simp [slotFrame, osNew, slotEffectivePerm, host, hsc0, hq]
                              simp only [hsame]
                              have hd := hinv.disj k1 owner hk1o
                              simpa [ho] using hd
                        · rw [lookupSlot_update_other hk2o]
                          by_cases hk1l : k1 = loan
                          · subst hk1l
                            rw [lookupSlot_update_same hl]; simp only [hframeDead]
                            exact FrameDisjoint.empty_left _
                          · rw [lookupSlot_update_other hk1l]
                            by_cases hk2l : k2 = loan
                            · subst hk2l
                              rw [lookupSlot_update_same hl]; simp only [hframeDead]
                              exact FrameDisjoint.empty_right _
                            · rw [lookupSlot_update_other hk2l]
                              exact hinv.disj k1 k2 hne
                    have hfoot' : ∀ nid x, lookupSlot slots2 nid = some x →
                        (slotEffectivePerm x = .exclusive →
                          ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
                        (∀ sc0 mb0, x.status = .owned sc0 mb0 → x.qty ≠ .Zero →
                          ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
                        (∀ l r, x.status = .split l r → x.qty ≠ .Zero →
                          ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) := by
                      intro nid x hlook
                      by_cases hko : nid = owner
                      · subst nid
                        rw [lookupSlot_update_same ho1] at hlook
                        simp only [Option.some.injEq] at hlook; subst hlook
                        refine ⟨?_, ?_, fun _ _ hs _ => by simp [osNew] at hs⟩
                        · intro hex a ha
                          have hqnz : os.qty ≠ .Zero := by
                            intro hz; simp [osNew, slotEffectivePerm, hz] at hex
                          exact (hinv.foot owner os ho).2.1 (sc' + 1) false host hqnz a ha
                        · intro _ _ _ hqnz a ha
                          exact (hinv.foot owner os ho).2.1 (sc' + 1) false host hqnz a ha
                      · rw [lookupSlot_update_other hko] at hlook
                        by_cases hkl : nid = loan
                        · subst hkl
                          rw [lookupSlot_update_same hl] at hlook
                          simp only [Option.some.injEq] at hlook; subst hlook
                          refine ⟨(fun hex => by cases hq : ls.qty <;> simp [lsDead, slotEffectivePerm, hq] at hex),
                            (fun _ _ hs _ => by simp [lsDead] at hs),
                            (fun _ _ hs _ => by simp [lsDead] at hs)⟩
                        · rw [lookupSlot_update_other hkl] at hlook
                          exact hinv.foot nid x hlook
                    refine ⟨⟨hnoDup', hdisj', hfoot'⟩, ?_, fun _ _ => rfl⟩
                    simp only [SafeOpObligation, stateToSemConfig]
                    rw [lookupSlot_update_other (Ne.symm hneOL), lookupSlot_update_same hl]
                    exact hframeDead
            | sharedInput =>
              simp only [host] at hstep; simp only [Option.some.injEq] at hstep; subst hstep
              let lsDead : SlotInfo := { ls with status := .dead }
              let slots1 := updateSlot st.slots loan lsDead
              have hframeDead : slotFrame lsDead = emptyFrame := by
                cases hq : ls.qty <;> simp [slotFrame, lsDead, slotEffectivePerm, hq, rangeFrame_none]
              have hnoDup' : noDupNats (slots1.map Prod.fst) = true := by
                rw [updateSlot_keys]; exact hinv.noDup
              have hdisj' : SemPairwiseDisjoint (fun nid =>
                  match lookupSlot slots1 nid with
                  | none => emptyFrame
                  | some x => slotFrame x) := by
                intro k1 k2 hne; dsimp only
                by_cases hk1 : k1 = loan
                · subst hk1; rw [lookupSlot_update_same hl]; simp only [hframeDead]; exact FrameDisjoint.empty_left _
                · rw [lookupSlot_update_other hk1]
                  by_cases hk2 : k2 = loan
                  · subst hk2; rw [lookupSlot_update_same hl]; simp only [hframeDead]; exact FrameDisjoint.empty_right _
                  · rw [lookupSlot_update_other hk2]; exact hinv.disj k1 k2 hne
              have hfoot' : ∀ nid x, lookupSlot slots1 nid = some x →
                  (slotEffectivePerm x = .exclusive →
                    ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
                  (∀ sc0 mb0, x.status = .owned sc0 mb0 → x.qty ≠ .Zero →
                    ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
                  (∀ l r, x.status = .split l r → x.qty ≠ .Zero →
                    ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) := by
                intro nid x hlook
                by_cases hk : nid = loan
                · subst hk
                  rw [lookupSlot_update_same hl] at hlook
                  simp only [Option.some.injEq] at hlook; subst hlook
                  refine ⟨(fun hex => by cases hq : ls.qty <;> simp [lsDead, slotEffectivePerm, hq] at hex),
                    (fun _ _ hs _ => by simp [lsDead] at hs),
                    (fun _ _ hs _ => by simp [lsDead] at hs)⟩
                · rw [lookupSlot_update_other hk] at hlook
                  exact hinv.foot nid x hlook
              refine ⟨⟨hnoDup', hdisj', hfoot'⟩, ?_, fun _ _ => rfl⟩
              simp only [SafeOpObligation, stateToSemConfig]
              rw [lookupSlot_update_same hl]; exact hframeDead
            | sharedBorrow _ | mutBorrow _ | split _ _ | moved | dead =>
              simp only [host] at hstep; cases hstep
      | mutBorrow owner =>
        simp only [hlst] at hstep
        cases ho : lookupSlot st.slots owner with
        | none => simp only [ho] at hstep; cases hstep
        | some os =>
          simp only [ho] at hstep
          split at hstep
          · rename_i hcond
            simp only [Option.some.injEq] at hstep; subst hstep
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨⟨⟨hneOL, host⟩, hloEq⟩, hhiEq⟩, hqtyEq⟩
            let lsDead : SlotInfo := { ls with status := .dead }
            let osNew : SlotInfo := { os with status := .owned 0 false }
            let slots1 := updateSlot st.slots loan lsDead
            let slots2 := updateSlot slots1 owner osNew
            have hframeDead : slotFrame lsDead = emptyFrame := by
              cases hq : ls.qty <;> simp [slotFrame, lsDead, slotEffectivePerm, hq, rangeFrame_none]
            have hframeMatch : slotFrame osNew = slotFrame ls := by
              cases hq : ls.qty <;>
                simp [slotFrame, osNew, slotEffectivePerm, hloEq, hhiEq, hqtyEq, hlst, hq]
            have ho1 : lookupSlot slots1 owner = some os := by
              rw [lookupSlot_update_other hneOL]; exact ho
            have hnoDup' : noDupNats (slots2.map Prod.fst) = true := by
              rw [updateSlot_keys, updateSlot_keys]; exact hinv.noDup
            have hdisj' : SemPairwiseDisjoint (fun nid =>
                match lookupSlot slots2 nid with
                | none => emptyFrame
                | some x => slotFrame x) := by
              intro k1 k2 hne; dsimp only
              by_cases hk1o : k1 = owner
              · subst hk1o
                rw [lookupSlot_update_same ho1, lookupSlot_update_other (Ne.symm hne)]
                by_cases hk2l : k2 = loan
                · subst hk2l
                  rw [lookupSlot_update_same hl]; simp only [hframeDead]
                  exact FrameDisjoint.empty_right _
                · rw [lookupSlot_update_other hk2l]; simp only [hframeMatch]
                  have hd := hinv.disj loan k2 (Ne.symm hk2l)
                  simpa [hl] using hd
              · rw [lookupSlot_update_other hk1o]
                by_cases hk2o : k2 = owner
                · subst hk2o
                  rw [lookupSlot_update_same ho1]
                  by_cases hk1l : k1 = loan
                  · subst hk1l
                    rw [lookupSlot_update_same hl]; simp only [hframeDead]
                    exact FrameDisjoint.empty_left _
                  · rw [lookupSlot_update_other hk1l]; simp only [hframeMatch]
                    have hd := hinv.disj k1 loan hk1l
                    simpa [hl] using hd
                · rw [lookupSlot_update_other hk2o]
                  by_cases hk1l : k1 = loan
                  · subst hk1l
                    rw [lookupSlot_update_same hl]; simp only [hframeDead]
                    exact FrameDisjoint.empty_left _
                  · rw [lookupSlot_update_other hk1l]
                    by_cases hk2l : k2 = loan
                    · subst hk2l
                      rw [lookupSlot_update_same hl]; simp only [hframeDead]
                      exact FrameDisjoint.empty_right _
                    · rw [lookupSlot_update_other hk2l]
                      exact hinv.disj k1 k2 hne
            have hfoot' : ∀ nid x, lookupSlot slots2 nid = some x →
                (slotEffectivePerm x = .exclusive →
                  ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
                (∀ sc0 mb0, x.status = .owned sc0 mb0 → x.qty ≠ .Zero →
                  ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
                (∀ l r, x.status = .split l r → x.qty ≠ .Zero →
                  ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) := by
              intro nid x hlook
              by_cases hko : nid = owner
              · subst nid
                rw [lookupSlot_update_same ho1] at hlook
                simp only [Option.some.injEq] at hlook; subst hlook
                refine ⟨?_, ?_, fun _ _ hs _ => by simp [osNew] at hs⟩
                · intro hex a ha
                  have hqnz : os.qty ≠ .Zero := by
                    intro hz; simp [osNew, slotEffectivePerm, hz] at hex
                  exact (hinv.foot owner os ho).2.1 0 true host hqnz a ha
                · intro _ _ _ hqnz a ha
                  exact (hinv.foot owner os ho).2.1 0 true host hqnz a ha
              · rw [lookupSlot_update_other hko] at hlook
                by_cases hkl : nid = loan
                · subst hkl
                  rw [lookupSlot_update_same hl] at hlook
                  simp only [Option.some.injEq] at hlook; subst hlook
                  refine ⟨(fun hex => by cases hq : ls.qty <;> simp [lsDead, slotEffectivePerm, hq] at hex),
                    (fun _ _ hs _ => by simp [lsDead] at hs),
                    (fun _ _ hs _ => by simp [lsDead] at hs)⟩
                · rw [lookupSlot_update_other hkl] at hlook
                  exact hinv.foot nid x hlook
            refine ⟨⟨hnoDup', hdisj', hfoot'⟩, ?_, fun _ _ => rfl⟩
            simp only [SafeOpObligation, stateToSemConfig]
            rw [lookupSlot_update_other (Ne.symm hneOL), lookupSlot_update_same hl]
            exact hframeDead
          · cases hstep
      | owned _ _ | sharedInput | split _ _ | moved | dead =>
        simp only [hlst] at hstep; cases hstep

  | RegionEnter rid =>
    simp only [stepQttOp] at hstep
    split at hstep
    · simp only [Option.some.injEq] at hstep; subst hstep
      refine ⟨⟨hinv.noDup, hinv.disj, hinv.foot⟩, ?_, fun _ _ => rfl⟩
      simp [SafeOpObligation, stateToSemConfig]
    · cases hstep

  | RegionExit rid =>
    simp only [stepQttOp] at hstep
    cases hact : st.activeRegions with
    | nil => simp only [hact] at hstep; cases hstep
    | cons top rest =>
      simp only [hact] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨htop, _⟩, hnotRest⟩
        let slots' := st.slots.map fun (k, s) =>
          if s.region == rid then (k, { s with status := .dead }) else (k, s)
        have hnoDup' : noDupNats (slots'.map Prod.fst) = true := by
          rw [map_region_exit_keys]; exact hinv.noDup
        have hdisj' : SemPairwiseDisjoint (fun nid =>
            match lookupSlot slots' nid with
            | none => emptyFrame
            | some x => slotFrame x) := by
          intro k1 k2 hne; dsimp only
          rw [lookupSlot_map_region_exit, lookupSlot_map_region_exit]
          have hd := hinv.disj k1 k2 hne
          cases hl1 : lookupSlot st.slots k1 <;> cases hl2 : lookupSlot st.slots k2
          · exact FrameDisjoint.empty_left _
          · exact FrameDisjoint.empty_left _
          · exact FrameDisjoint.empty_right _
          · rename_i s1 s2
            simp only [hl1, hl2] at hd
            simp only [Option.map_some]
            split
            · have hf1 : slotFrame { s1 with status := .dead } = emptyFrame := by
                cases s1.qty <;> simp [slotFrame, slotEffectivePerm, rangeFrame_none]
              rw [hf1]; exact FrameDisjoint.empty_left _
            · split
              · have hf2 : slotFrame { s2 with status := .dead } = emptyFrame := by
                  cases s2.qty <;> simp [slotFrame, slotEffectivePerm, rangeFrame_none]
                rw [hf2]; exact FrameDisjoint.empty_right _
              · exact hd
        have hfoot' : ∀ nid x, lookupSlot slots' nid = some x →
            (slotEffectivePerm x = .exclusive →
              ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
            (∀ sc0 mb0, x.status = .owned sc0 mb0 → x.qty ≠ .Zero →
              ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
            (∀ l r, x.status = .split l r → x.qty ≠ .Zero →
              ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) := by
          intro nid x hlook
          rw [lookupSlot_map_region_exit] at hlook
          cases hl0 : lookupSlot st.slots nid with
          | none => rw [hl0] at hlook; cases hlook
          | some s0 =>
            rw [hl0] at hlook
            simp only [Option.map_some, Option.some.injEq] at hlook
            split at hlook
            · subst hlook
              refine ⟨(fun hex => by cases hq : s0.qty <;> simp [slotEffectivePerm, hq] at hex),
                (fun _ _ hs _ => by cases hs),
                (fun _ _ hs _ => by cases hs)⟩
            · subst hlook; exact hinv.foot nid s0 hl0
        refine ⟨⟨hnoDup', hdisj', hfoot'⟩, ?_, fun _ _ => rfl⟩
        simp only [SafeOpObligation, stateToSemConfig]
        refine ⟨by rw [hnotRest]; decide, ?_⟩
        intro k hk
        rw [lookupSlot_map_region_exit]
        cases hlk : lookupSlot st.slots k with
        | none => rfl
        | some sk =>
          simp only [hlk] at hk
          simp only [Option.map_some, hk, beq_self_eq_true, ↓reduceIte]
          cases sk.qty <;> simp [slotFrame, slotEffectivePerm, rangeFrame_none]
      · cases hstep

  | SplitFrame parent left right lLo lHi rLo rHi =>
    simp only [stepQttOp] at hstep
    cases hl : lookupSlot st.slots parent with
    | none => simp only [hl] at hstep; cases hstep
    | some ps =>
      simp only [hl] at hstep
      split at hstep
      · rename_i hcond
        simp only [Option.some.injEq] at hstep; subst hstep
        simp only [Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none, beq_iff_eq,
          decide_eq_true_eq, rangesDisjoint] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨hneLR, hnoneL⟩, hnoneR⟩, hrid⟩, hqnz⟩, hpst⟩,
          hlLt, hrLt⟩, hplLo, hplHi, hprLo, hprHi⟩, hdisjLR⟩
        have hneLP : left ≠ parent := fun h => by rw [h, hl] at hnoneL; cases hnoneL
        have hneRP : right ≠ parent := fun h => by rw [h, hl] at hnoneR; cases hnoneR
        have hpermOld : slotEffectivePerm ps = .exclusive := by
          cases hq : ps.qty with
          | Zero => exact False.elim (hqnz hq)
          | One | Many => simp [slotEffectivePerm, hq, hpst]
        let psSplit : SlotInfo := { ps with status := .split left right }
        let sL : SlotInfo := { ps with lo := lLo, hi := lHi, status := .owned 0 false }
        let sR : SlotInfo := { ps with lo := rLo, hi := rHi, status := .owned 0 false }
        have hframeSplit : slotFrame psSplit = emptyFrame := by
          cases hq : ps.qty <;> simp [slotFrame, psSplit, slotEffectivePerm, hq, rangeFrame_none]
        have hpermL : slotEffectivePerm sL = .exclusive := by
          cases hq : ps.qty with
          | Zero => exact False.elim (hqnz hq)
          | One | Many => simp [sL, slotEffectivePerm, hq]
        have hpermR : slotEffectivePerm sR = .exclusive := by
          cases hq : ps.qty with
          | Zero => exact False.elim (hqnz hq)
          | One | Many => simp [sR, slotEffectivePerm, hq]
        let slots1 := updateSlot st.slots parent psSplit
        let slots2 := insertSlot slots1 left sL
        let slots3 := insertSlot slots2 right sR
        have hnoneL1 : lookupSlot slots1 left = none := by
          rw [lookupSlot_update_other hneLP]; exact hnoneL
        have hnoneR2 : lookupSlot slots2 right = none := by
          rw [lookupSlot_insert_other _ _ (Ne.symm hneLR), lookupSlot_update_other hneRP]
          exact hnoneR
        have hnoDup' : noDupNats (slots3.map Prod.fst) = true := by
          apply insertSlot_noDup _ hnoneR2
          apply insertSlot_noDup _ hnoneL1
          rw [updateSlot_keys]; exact hinv.noDup
        have hdisjOtherL : ∀ k, k ≠ parent → FrameDisjoint (slotFrame sL)
            (match lookupSlot st.slots k with | none => emptyFrame | some x => slotFrame x) := by
          intro k hkp
          have hd := hinv.disj parent k (Ne.symm hkp)
          simp only [hl, slotFrame, hpermOld] at hd
          simpa [slotFrame, hpermL, sL] using
            rangeFrame_subrange_disjoint (p1 := .exclusive) ⟨hplLo, hplHi⟩ hd
        have hdisjOtherR : ∀ k, k ≠ parent → FrameDisjoint (slotFrame sR)
            (match lookupSlot st.slots k with | none => emptyFrame | some x => slotFrame x) := by
          intro k hkp
          have hd := hinv.disj parent k (Ne.symm hkp)
          simp only [hl, slotFrame, hpermOld] at hd
          simpa [slotFrame, hpermR, sR] using
            rangeFrame_subrange_disjoint (p1 := .exclusive) ⟨hprLo, hprHi⟩ hd
        have hdisj' : SemPairwiseDisjoint (fun nid =>
            match lookupSlot slots3 nid with
            | none => emptyFrame
            | some x => slotFrame x) := by
          intro k1 k2 hne; dsimp only
          by_cases hk1r : k1 = right
          · subst hk1r
            rw [lookupSlot_insert_same, lookupSlot_insert_other _ _ (Ne.symm hne)]
            by_cases hk2l : k2 = left
            · subst hk2l
              rw [lookupSlot_insert_same]
              simp only [slotFrame, hpermR, hpermL, sR, sL]
              exact (rangeFrame_disjoint_of_bounds hdisjLR).symm
            · rw [lookupSlot_insert_other _ _ hk2l]
              by_cases hk2p : k2 = parent
              · subst hk2p; rw [lookupSlot_update_same hl]; simp only [hframeSplit]; exact FrameDisjoint.empty_right _
              · rw [lookupSlot_update_other hk2p]; exact hdisjOtherR k2 hk2p
          · rw [lookupSlot_insert_other _ _ hk1r]
            by_cases hk2r : k2 = right
            · subst hk2r
              rw [lookupSlot_insert_same]
              by_cases hk1l : k1 = left
              · subst hk1l
                rw [lookupSlot_insert_same]
                simp only [slotFrame, hpermL, hpermR, sL, sR]
                exact rangeFrame_disjoint_of_bounds hdisjLR
              · rw [lookupSlot_insert_other _ _ hk1l]
                by_cases hk1p : k1 = parent
                · subst hk1p; rw [lookupSlot_update_same hl]; simp only [hframeSplit]; exact FrameDisjoint.empty_left _
                · rw [lookupSlot_update_other hk1p]; exact (hdisjOtherR k1 hk1p).symm
            · rw [lookupSlot_insert_other _ _ hk2r]
              by_cases hk1l : k1 = left
              · subst hk1l
                rw [lookupSlot_insert_same, lookupSlot_insert_other _ _ (Ne.symm hne)]
                by_cases hk2p : k2 = parent
                · subst hk2p; rw [lookupSlot_update_same hl]; simp only [hframeSplit]; exact FrameDisjoint.empty_right _
                · rw [lookupSlot_update_other hk2p]; exact hdisjOtherL k2 hk2p
              · rw [lookupSlot_insert_other _ _ hk1l]
                by_cases hk2l : k2 = left
                · subst hk2l
                  rw [lookupSlot_insert_same]
                  by_cases hk1p : k1 = parent
                  · subst hk1p; rw [lookupSlot_update_same hl]; simp only [hframeSplit]; exact FrameDisjoint.empty_left _
                  · rw [lookupSlot_update_other hk1p]; exact (hdisjOtherL k1 hk1p).symm
                · rw [lookupSlot_insert_other _ _ hk2l]
                  by_cases hk1p : k1 = parent
                  · subst hk1p; rw [lookupSlot_update_same hl]; simp only [hframeSplit]; exact FrameDisjoint.empty_left _
                  · rw [lookupSlot_update_other hk1p]
                    by_cases hk2p : k2 = parent
                    · subst hk2p; rw [lookupSlot_update_same hl]; simp only [hframeSplit]; exact FrameDisjoint.empty_right _
                    · rw [lookupSlot_update_other hk2p]; exact hinv.disj k1 k2 hne
        have hfoot' : ∀ nid x, lookupSlot slots3 nid = some x →
            (slotEffectivePerm x = .exclusive →
              ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
            (∀ sc0 mb0, x.status = .owned sc0 mb0 → x.qty ≠ .Zero →
              ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
            (∀ l r, x.status = .split l r → x.qty ≠ .Zero →
              ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) := by
          intro nid x hlook
          have hsrc := (hinv.foot parent ps hl).1 hpermOld
          by_cases hkr : nid = right
          · subst hkr
            rw [lookupSlot_insert_same] at hlook
            simp only [Option.some.injEq] at hlook; subst hlook
            refine ⟨fun _ a ha => hsrc a ⟨Nat.le_trans hprLo ha.1, Nat.lt_of_lt_of_le ha.2 hprHi⟩,
              fun _ _ _ _ a ha => hsrc a ⟨Nat.le_trans hprLo ha.1, Nat.lt_of_lt_of_le ha.2 hprHi⟩,
              fun _ _ hs _ => by simp [sR] at hs⟩
          · rw [lookupSlot_insert_other _ _ hkr] at hlook
            by_cases hkl : nid = left
            · subst hkl
              rw [lookupSlot_insert_same] at hlook
              simp only [Option.some.injEq] at hlook; subst hlook
              refine ⟨fun _ a ha => hsrc a ⟨Nat.le_trans hplLo ha.1, Nat.lt_of_lt_of_le ha.2 hplHi⟩,
                fun _ _ _ _ a ha => hsrc a ⟨Nat.le_trans hplLo ha.1, Nat.lt_of_lt_of_le ha.2 hplHi⟩,
                fun _ _ hs _ => by simp [sL] at hs⟩
            · rw [lookupSlot_insert_other _ _ hkl] at hlook
              by_cases hkp : nid = parent
              · subst hkp
                rw [lookupSlot_update_same hl] at hlook
                simp only [Option.some.injEq] at hlook; subst hlook
                refine ⟨(fun hex => by cases hq : ps.qty <;> simp [psSplit, slotEffectivePerm, hq] at hex),
                  (fun _ _ hs _ => by simp [psSplit] at hs),
                  fun _ _ _ _ => hsrc⟩
              · rw [lookupSlot_update_other hkp] at hlook
                exact hinv.foot nid x hlook
        refine ⟨⟨hnoDup', hdisj', hfoot'⟩, ?_, fun _ _ => rfl⟩
        simp only [SafeOpObligation, stateToSemConfig, hl]
        refine ⟨hrid, ?_, ?_, ?_, ?_⟩
        · rw [lookupSlot_insert_other _ _ hneLR, lookupSlot_insert_same, lookupSlot_insert_same]
          simp only [slotFrame, hpermL, hpermR, sL, sR]
          exact rangeFrame_disjoint_of_bounds hdisjLR
        · intro a ha
          rw [lookupSlot_insert_other _ _ hneLR, lookupSlot_insert_same]
          exact ⟨by simp [Exclusive, slotFrame, hpermOld, rangeFrame,
                      Nat.le_trans hplLo ha.1, Nat.lt_of_lt_of_le ha.2 hplHi],
                 by simp [Exclusive, slotFrame, hpermL, sL, rangeFrame, ha]⟩
        · intro a ha
          rw [lookupSlot_insert_same]
          exact ⟨by simp [Exclusive, slotFrame, hpermOld, rangeFrame,
                      Nat.le_trans hprLo ha.1, Nat.lt_of_lt_of_le ha.2 hprHi],
                 by simp [Exclusive, slotFrame, hpermR, sR, rangeFrame, ha]⟩
        · rw [lookupSlot_insert_other _ _ (Ne.symm hneRP),
            lookupSlot_insert_other _ _ (Ne.symm hneLP), lookupSlot_update_same hl]
          exact hframeSplit
      · cases hstep

  | JoinFrame left right parent =>
    simp only [stepQttOp] at hstep
    cases hp : lookupSlot st.slots parent with
    | none => rw [hp] at hstep; cases hstep
    | some ps =>
      cases hl : lookupSlot st.slots left with
      | none => rw [hp, hl] at hstep; cases hstep
      | some ls =>
        cases hr : lookupSlot st.slots right with
        | none => simp only [hp, hl, hr] at hstep; cases hstep
        | some rs =>
          simp only [hp, hl, hr] at hstep
          split at hstep
          · rename_i hcond
            simp only [Option.some.injEq] at hstep; subst hstep
            simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hneLR, hnePL⟩, hnePR⟩, hrid⟩, hpst⟩, hlst⟩, hrst⟩, hnoOv⟩
            let lsDead : SlotInfo := { ls with status := .dead }
            let rsDead : SlotInfo := { rs with status := .dead }
            let psNew : SlotInfo := { ps with status := .owned 0 false }
            have hframeLDead : slotFrame lsDead = emptyFrame := by
              cases hq : ls.qty <;> simp [slotFrame, lsDead, slotEffectivePerm, hq, rangeFrame_none]
            have hframeRDead : slotFrame rsDead = emptyFrame := by
              cases hq : rs.qty <;> simp [slotFrame, rsDead, slotEffectivePerm, hq, rangeFrame_none]
            let slots1 := updateSlot st.slots left lsDead
            let slots2 := updateSlot slots1 right rsDead
            let slots3 := updateSlot slots2 parent psNew
            have hr1 : lookupSlot slots1 right = some rs := by
              rw [lookupSlot_update_other (Ne.symm hneLR)]; exact hr
            have hp2 : lookupSlot slots2 parent = some ps := by
              rw [lookupSlot_update_other hnePR, lookupSlot_update_other hnePL]; exact hp
            have hnoDup' : noDupNats (slots3.map Prod.fst) = true := by
              rw [updateSlot_keys, updateSlot_keys, updateSlot_keys]; exact hinv.noDup
            have hdisj' : SemPairwiseDisjoint (fun nid =>
                match lookupSlot slots3 nid with
                | none => emptyFrame
                | some x => slotFrame x) := by
              intro k1 k2 hne; dsimp only
              by_cases hk1p : k1 = parent
              · subst k1
                rw [lookupSlot_update_same hp2, lookupSlot_update_other (Ne.symm hne)]
                by_cases hk2r : k2 = right
                · subst k2; rw [lookupSlot_update_same hr1]; simp only [hframeRDead]; exact FrameDisjoint.empty_right _
                · rw [lookupSlot_update_other hk2r]
                  by_cases hk2l : k2 = left
                  · subst k2; rw [lookupSlot_update_same hl]; simp only [hframeLDead]; exact FrameDisjoint.empty_right _
                  · rw [lookupSlot_update_other hk2l]
                    cases hlk2 : lookupSlot st.slots k2 with
                    | none => exact FrameDisjoint.empty_right _
                    | some s2 =>
                      have hnotMem : ([parent, left, right] : List NodeId).contains k2 = false := by
                        simp only [List.contains_cons, List.contains_nil, Bool.or_false,
                          Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                        exact ⟨Ne.symm hne, hk2l, hk2r⟩
                      exact noActiveOverlapExcept_sound hnoOv hlk2 hnotMem (slotEffectivePerm psNew)
              · rw [lookupSlot_update_other hk1p]
                by_cases hk2p : k2 = parent
                · subst k2
                  rw [lookupSlot_update_same hp2]
                  by_cases hk1r : k1 = right
                  · subst k1; rw [lookupSlot_update_same hr1]; simp only [hframeRDead]; exact FrameDisjoint.empty_left _
                  · rw [lookupSlot_update_other hk1r]
                    by_cases hk1l : k1 = left
                    · subst k1; rw [lookupSlot_update_same hl]; simp only [hframeLDead]; exact FrameDisjoint.empty_left _
                    · rw [lookupSlot_update_other hk1l]
                      cases hlk1 : lookupSlot st.slots k1 with
                      | none => exact FrameDisjoint.empty_left _
                      | some s1 =>
                        have hnotMem : ([parent, left, right] : List NodeId).contains k1 = false := by
                          simp only [List.contains_cons, List.contains_nil, Bool.or_false,
                            Bool.or_eq_false_iff, beq_eq_false_iff_ne]
                          exact ⟨hk1p, hk1l, hk1r⟩
                        exact (noActiveOverlapExcept_sound hnoOv hlk1 hnotMem (slotEffectivePerm psNew)).symm
                · rw [lookupSlot_update_other hk2p]
                  by_cases hk1r : k1 = right
                  · subst hk1r; rw [lookupSlot_update_same hr1]; simp only [hframeRDead]; exact FrameDisjoint.empty_left _
                  · rw [lookupSlot_update_other hk1r]
                    by_cases hk2r : k2 = right
                    · subst hk2r; rw [lookupSlot_update_same hr1]; simp only [hframeRDead]; exact FrameDisjoint.empty_right _
                    · rw [lookupSlot_update_other hk2r]
                      by_cases hk1l : k1 = left
                      · subst hk1l; rw [lookupSlot_update_same hl]; simp only [hframeLDead]; exact FrameDisjoint.empty_left _
                      · rw [lookupSlot_update_other hk1l]
                        by_cases hk2l : k2 = left
                        · subst hk2l; rw [lookupSlot_update_same hl]; simp only [hframeLDead]; exact FrameDisjoint.empty_right _
                        · rw [lookupSlot_update_other hk2l]; exact hinv.disj k1 k2 hne
            have hfoot' : ∀ nid x, lookupSlot slots3 nid = some x →
                (slotEffectivePerm x = .exclusive →
                  ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
                (∀ sc0 mb0, x.status = .owned sc0 mb0 → x.qty ≠ .Zero →
                  ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) ∧
                (∀ l r, x.status = .split l r → x.qty ≠ .Zero →
                  ∀ a, x.lo ≤ a ∧ a < x.hi → specFootprint spec a = .exclusive) := by
              intro nid x hlook
              by_cases hkp : nid = parent
              · subst nid
                rw [lookupSlot_update_same hp2] at hlook
                simp only [Option.some.injEq] at hlook; subst hlook
                refine ⟨?_, ?_, fun _ _ hs _ => by simp [psNew] at hs⟩
                · intro hex a ha
                  have hqnz : ps.qty ≠ .Zero := by
                    intro hz; simp [psNew, slotEffectivePerm, hz] at hex
                  exact (hinv.foot parent ps hp).2.2 left right hpst hqnz a ha
                · intro _ _ _ hqnz a ha
                  exact (hinv.foot parent ps hp).2.2 left right hpst hqnz a ha
              · rw [lookupSlot_update_other hkp] at hlook
                by_cases hkr : nid = right
                · subst hkr
                  rw [lookupSlot_update_same hr1] at hlook
                  simp only [Option.some.injEq] at hlook; subst hlook
                  refine ⟨(fun hex => by cases hq : rs.qty <;> simp [rsDead, slotEffectivePerm, hq] at hex),
                    (fun _ _ hs _ => by simp [rsDead] at hs),
                    (fun _ _ hs _ => by simp [rsDead] at hs)⟩
                · rw [lookupSlot_update_other hkr] at hlook
                  by_cases hkl : nid = left
                  · subst hkl
                    rw [lookupSlot_update_same hl] at hlook
                    simp only [Option.some.injEq] at hlook; subst hlook
                    refine ⟨(fun hex => by cases hq : ls.qty <;> simp [lsDead, slotEffectivePerm, hq] at hex),
                      (fun _ _ hs _ => by simp [lsDead] at hs),
                      (fun _ _ hs _ => by simp [lsDead] at hs)⟩
                  · rw [lookupSlot_update_other hkl] at hlook
                    exact hinv.foot nid x hlook
            refine ⟨⟨hnoDup', hdisj', hfoot'⟩, ?_, fun _ _ => rfl⟩
            simp only [SafeOpObligation, stateToSemConfig]
            refine ⟨?_, ?_, ?_⟩
            · have hd := hinv.disj left right hneLR
              simpa [hl, hr] using hd
            · rw [lookupSlot_update_other (Ne.symm hnePL), lookupSlot_update_other hneLR,
                lookupSlot_update_same hl]
              exact hframeLDead
            · rw [lookupSlot_update_other (Ne.symm hnePR), lookupSlot_update_same hr1]
              exact hframeRDead
          · cases hstep

  | Call cid cspec argNodes =>
    simp only [stepQttOp] at hstep
    split at hstep
    · rename_i hcond
      simp only [Option.some.injEq] at hstep; subst hstep
      simp only [Bool.and_eq_true] at hcond
      rcases hcond with ⟨⟨hargs, _⟩, hloc⟩
      simp only [checkCallArgs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hargs
      rcases hargs with ⟨⟨hlen, _⟩, hallArgs⟩
      refine ⟨hinv, ?_, ?_⟩
      · simp only [SafeOpObligation, stateToSemConfig]
        refine ⟨?_, ?_⟩
        · intro pair hmem hqnz
          have hok := hallArgs pair hmem
          rcases pair with ⟨argId, cap⟩
          cases hq : cap.qty with
          | Zero => exact False.elim (hqnz hq)
          | One | Many =>
            simp only [hq] at hok
            cases hla : lookupSlot st.slots argId with
            | none => simp only [hla] at hok; cases hok
            | some sa =>
              simp only [hla] at hok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
              rcases hok with ⟨⟨hrid, hlo, hhi⟩, hperm⟩
              refine ⟨by simpa [hla] using hrid, ?_, ?_⟩
              · intro hex a ha
                rw [hex] at hperm
                simp only [beq_iff_eq] at hperm
                simp [Exclusive, slotFrame, hperm, rangeFrame,
                  Nat.le_trans hlo ha.1, Nat.lt_of_lt_of_le ha.2 hhi]
              · intro hsh a ha
                rw [hsh] at hperm
                simp only [bne_iff_ne] at hperm
                cases hp : slotEffectivePerm sa with
                | none => exact False.elim (hperm hp)
                | exclusive =>
                  left; simp [Exclusive, slotFrame, hp, rangeFrame,
                    Nat.le_trans hlo ha.1, Nat.lt_of_lt_of_le ha.2 hhi]
                | shared =>
                  right; simp [Shared, slotFrame, hp, rangeFrame,
                    Nat.le_trans hlo ha.1, Nat.lt_of_lt_of_le ha.2 hhi]
        · intro k
          by_cases hemp : cspec.localHi ≤ cspec.localLo
          · rw [rangeFrame_empty_bounds hemp]; exact FrameDisjoint.empty_left _
          · simp only [hemp, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hloc
            cases hlk : lookupSlot st.slots k with
            | none => exact FrameDisjoint.empty_right _
            | some sk => exact noActiveOverlapExcept_sound hloc.2 hlk rfl .exclusive
      · intro a hne
        simp only [stepOpErased, eraseOp, stepRuntime]
        apply hcall.1 m a
        intro hexCallee
        apply hne
        simp only [specFootprint, FrameUnion] at hexCallee
        cases h1 : capsFrame cspec.inputs a with
        | exclusive =>
          rcases mem_of_capsFrame_exclusive h1 with ⟨cap, hmemCap, hqnz, hpex, hlo, hhi⟩
          rcases mem_zip_of_mem_right hlen hmemCap with ⟨argId, hmemZip⟩
          have hok := hallArgs (argId, cap) hmemZip
          cases hq : cap.qty with
          | Zero => exact False.elim (hqnz hq)
          | One | Many =>
            simp only [hq] at hok
            cases hla : lookupSlot st.slots argId with
            | none => rw [hla] at hok; cases hok
            | some sa =>
              rw [hla] at hok
              simp only [hpex, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
              rcases hok with ⟨⟨_, hslo, hshi⟩, hexSlot⟩
              exact (hinv.foot argId sa hla).1 hexSlot a
                ⟨Nat.le_trans hslo hlo, Nat.lt_of_lt_of_le hhi hshi⟩
        | none | shared =>
          cases h2 : rangeFrame cspec.localLo cspec.localHi .exclusive a with
          | none | shared => rw [h1, h2] at hexCallee; cases hexCallee
          | exclusive =>
            simp only [rangeFrame] at h2
            split at h2
            · rename_i hin
              have hnotEmp : ¬ (cspec.localHi ≤ cspec.localLo) := by
                intro hle; exact Nat.not_lt.mpr (Nat.le_trans hle hin.1) hin.2
              simp only [hnotEmp, decide_false, Bool.false_or, Bool.and_eq_true,
                decide_eq_true_eq] at hloc
              exact specFootprint_exclusive_of_local
                ⟨Nat.le_trans hloc.1.1 hin.1, Nat.lt_of_lt_of_le hin.2 hloc.1.2⟩
            · cases h2
    · cases hstep

private theorem stepQtt_sound {spec : QttSpec} {env : CalleeEnv} {st st' : QttState}
    {node : GraphNode} {m : Mem}
    (hinv : QttInv spec st)
    (hcall : node.qty ≠ .Zero →
      match node.op with
      | .Call cid cspec _ => RefinesSpec (env cid) cspec
      | _ => True)
    (hstep : stepQtt spec st node = some st') :
    QttInv spec st' ∧
    SafeStep env (stateToSemConfig st m) node (stateToSemConfig st' (stepNodeErased env m node)) ∧
    (∀ a, specFootprint spec a ≠ .exclusive → stepNodeErased env m node a = m a) := by
  cases hq : node.qty with
  | Zero =>
    simp only [stepQtt, hq, Option.some.injEq] at hstep; subst hstep
    refine ⟨hinv, ⟨hinv.disj, rfl, ?_⟩, ?_⟩
    · simp [hq, stateToSemConfig]
    · intro a _; simp [stepNodeErased, eraseNode, hq]
  | One | Many =>
    have hqnz : node.qty ≠ .Zero := by simp [hq]
    simp only [stepQtt, hq] at hstep
    have hcore := stepQttOp_sound (m := m) hinv (hcall hqnz) hstep
    have hmemEq : stepNodeErased env m node = stepOpErased env m node.op :=
      stepNodeErased_nonzero env m node hqnz
    rw [← hmemEq] at hcore
    refine ⟨hcore.1, ⟨hcore.1.disj, rfl, ?_⟩, hcore.2.2⟩
    simpa [SafeStep, hq] using hcore.2.1

private theorem runQtt_sound {spec : QttSpec} {env : CalleeEnv} :
    ∀ (nodes : List GraphNode) (st st' : QttState) (m : Mem),
      QttInv spec st →
      (∀ n ∈ nodes, n.qty ≠ .Zero →
        match n.op with | .Call cid cspec _ => RefinesSpec (env cid) cspec | _ => True) →
      runQtt spec st nodes = some st' →
      ∃ cfgEnd,
        SafeRun env (stateToSemConfig st m) nodes cfgEnd ∧
        cfgEnd.mem = runNodesErased env m nodes ∧
        (∀ a, specFootprint spec a ≠ .exclusive → runNodesErased env m nodes a = m a)
  | [], st, st', m, hinv, _, hrun => by
    simp only [runQtt, Option.some.injEq] at hrun; subst hrun
    exact ⟨stateToSemConfig st m, SafeRun.nil hinv.disj, rfl, fun _ _ => rfl⟩
  | n :: rest, st, st', m, hinv, hcalls, hrun => by
    simp only [runQtt] at hrun
    cases hs : stepQtt spec st n with
    | none => rw [hs] at hrun; cases hrun
    | some st1 =>
      rw [hs] at hrun
      have h1 := stepQtt_sound (m := m) hinv (hcalls n List.mem_cons_self) hs
      have hrest := runQtt_sound rest st1 st' (stepNodeErased env m n) h1.1
        (fun x hx => hcalls x (List.mem_cons_of_mem _ hx)) hrun
      rcases hrest with ⟨cfgEnd, hrunEnd, hmemEnd, hframeEnd⟩
      refine ⟨cfgEnd, SafeRun.cons h1.2.1 hrunEnd, ?_, ?_⟩
      · simpa [runNodesErased, List.foldl_cons] using hmemEnd
      · intro a hne
        unfold runNodesErased at hframeEnd ⊢
        simp only [List.foldl_cons]
        rw [hframeEnd a hne, h1.2.2 a hne]

/--
**Master Verified-Reflection Theorem #1 (`checkQtt_sound`)**:
If the executable flat-graph QTT checker `checkQtt g` returns `true`, then `g` is
pure-DTT memory safe (`MemSafe g`).
-/
theorem checkQtt_sound : ∀ g : GraphIR, checkQtt g = true → MemSafe g := by
  intro g hchk env henv m0
  simp only [checkQtt, Bool.and_eq_true, Option.isSome_iff_exists] at hchk
  rcases hchk with ⟨hbc, stEnd, hrun⟩
  have hinv := initQttState_inv g hbc
  rcases runQtt_sound g.nodes (initQttState g) stEnd m0 hinv henv hrun with
    ⟨cfgEnd, hsafe, hmem, _⟩
  rw [initQttState_semConfig_eq] at hsafe
  rw [← runErased_eq_runNodesErased] at hmem
  exact ⟨cfgEnd, hsafe, hmem⟩

/--
**Master Verified-Reflection Theorem #1b (`checkQtt_boundary_sound`)**:
If `checkQtt g = true`, then `g` satisfies the full universal `QttBoundaryValid g` contract
(`MemSafe g` AND `RefinesSpec (fun m => runErased env m g) g.spec` for every valid `env`).
-/
theorem checkQtt_boundary_sound : ∀ g : GraphIR, checkQtt g = true → QttBoundaryValid g := by
  intro g hchk
  refine ⟨checkQtt_sound g hchk, ?_⟩
  intro env henv
  simp only [checkQtt, Bool.and_eq_true, Option.isSome_iff_exists] at hchk
  rcases hchk with ⟨hbc, stEnd, hrun⟩
  have houts : checkSpecOutputs g.spec = true := by
    simp only [checkBoundaryCaps, Bool.and_eq_true] at hbc
    exact hbc.1.2
  have hinv := initQttState_inv g hbc
  refine ⟨?_, checkSpecOutputs_sound houts⟩
  intro m0 a hne
  rcases runQtt_sound g.nodes (initQttState g) stEnd m0 hinv henv hrun with
    ⟨_, _, _, hframe⟩
  dsimp only
  rw [runErased_eq_runNodesErased]
  exact hframe a hne

/-! ### Section 7: Reflection Embeddings & Soundness of Games #2–#4 -/

/-! #### Reflection #2: `checkRustBorrow` ⊑ `checkQtt` → `QttBoundaryValid` -/

private theorem lookupSlot_borrowToQtt (bst : BorrowState) (id : NodeId) :
    lookupSlot (borrowStateToQtt bst).slots id = (lookupBorrow bst id).map borrowSlotToQtt := by
  induction bst with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    simp only [borrowStateToQtt, List.map_cons, lookupSlot, lookupBorrow] at ih ⊢
    split
    · rfl
    · exact ih

private theorem updateSlot_borrowToQtt (bst : BorrowState) (id : NodeId) (s' : BorrowSlot) :
    updateSlot (borrowStateToQtt bst).slots id (borrowSlotToQtt s') =
      (borrowStateToQtt (updateBorrow bst id s')).slots := by
  induction bst with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    simp only [borrowStateToQtt, updateBorrow, updateSlot, List.map_cons] at ih ⊢
    by_cases h : (k0 == id) = true
    · simp only [h, ↓reduceIte]; exact congrArg ((k0, borrowSlotToQtt s') :: ·) ih
    · have hf : (k0 == id) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact congrArg ((k0, borrowSlotToQtt s0) :: ·) ih

private theorem noOverlap_borrowToQtt (bst : BorrowState) (ex : List NodeId) (lo hi : Addr) :
    noActiveOverlapExcept (borrowStateToQtt bst).slots ex lo hi =
      noBorrowOverlapExcept bst ex lo hi := by
  induction bst with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    simp only [borrowStateToQtt, noActiveOverlapExcept, noBorrowOverlapExcept,
      List.map_cons, List.all_cons, borrowEffectivePerm, borrowSlotToQtt] at ih ⊢
    rw [ih]

private theorem checkCallArgs_borrowToQtt (bst : BorrowState) (args : List NodeId)
    (inputs : List BoundaryCap) :
    checkCallArgs (borrowStateToQtt bst) args inputs = checkBorrowCallArgs bst args inputs := by
  simp only [checkCallArgs, checkBorrowCallArgs]
  congr 1
  suffices ∀ (ps : List (NodeId × BoundaryCap)),
      (ps.all fun (argId, cap) =>
        match cap.qty with
        | .Zero => true
        | .One | .Many =>
          match lookupSlot (borrowStateToQtt bst).slots argId with
          | none => false
          | some s =>
            (borrowStateToQtt bst).activeRegions.contains s.region &&
            decide (s.lo ≤ cap.addrLo ∧ cap.addrHi ≤ s.hi) &&
            match cap.perm with
            | .none => true
            | .exclusive => slotEffectivePerm s == .exclusive
            | .shared => slotEffectivePerm s != .none) =
      (ps.all fun (argId, cap) =>
        match cap.qty with
        | .Zero => true
        | .One | .Many =>
          match lookupBorrow bst argId with
          | none => false
          | some s =>
            decide (s.lo ≤ cap.addrLo ∧ cap.addrHi ≤ s.hi) &&
            match cap.perm with
            | .none => true
            | .exclusive => borrowEffectivePerm s == .exclusive
            | .shared => borrowEffectivePerm s != .none) from this (args.zip inputs)
  intro ps
  induction ps with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨argId, cap⟩
    simp only [List.all_cons]
    rw [ih]
    congr 1
    cases cap.qty with
    | Zero => rfl
    | One | Many =>
      rw [lookupSlot_borrowToQtt]
      cases lookupBorrow bst argId with
      | none => rfl
      | some s =>
        simp [borrowStateToQtt, borrowSlotToQtt, borrowEffectivePerm]

private theorem initBorrow_toQtt (g : GraphIR) :
    borrowStateToQtt (initBorrowState g) = initQttState g := by
  simp only [borrowStateToQtt, initBorrowState, initQttState, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  rcases p with ⟨nid, c⟩
  cases hq : c.qty <;> cases hp : c.perm <;> simp [borrowSlotToQtt, capToSlot, hq, hp]

private theorem stepRustBorrowOp_refines_stepQttOp (spec : QttSpec) (bst bst' : BorrowState) (op : Op)
    (h : stepRustBorrowOp spec bst op = some bst') :
    stepQttOp spec (borrowStateToQtt bst) op = some (borrowStateToQtt bst') := by
  cases op with
  | Alloc dst addr len initVal rid qty =>
    simp only [stepRustBorrowOp, Bool.and_eq_true, beq_iff_eq] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      rcases hc with ⟨⟨⟨⟨⟨hrid, hnone⟩, hqnz⟩, hlen⟩, hloc⟩, hnoOv⟩
      subst hrid
      simp only [stepQttOp]
      rw [lookupSlot_borrowToQtt, noOverlap_borrowToQtt]
      have hreg : (borrowStateToQtt bst).activeRegions.contains 0 = true := by simp [borrowStateToQtt]
      simp only [Option.isNone_map, hnone, hqnz, hlen, hreg, hloc, hnoOv, Bool.and_self, ↓reduceIte]
      rfl
    · cases h
  | Read src addr =>
    simp only [stepRustBorrowOp] at h
    cases hl : lookupBorrow bst src with
    | none => simp only [hl] at h; cases h
    | some s =>
      simp only [hl] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [stepQttOp]
        rw [lookupSlot_borrowToQtt, hl]
        have h1 : (borrowStateToQtt bst).activeRegions.contains (borrowSlotToQtt s).region = true := by
          simp [borrowStateToQtt, borrowSlotToQtt]
        simp only [Option.map_some, h1, Bool.true_and]
        have hc' : (decide ((borrowSlotToQtt s).lo ≤ addr ∧ addr < (borrowSlotToQtt s).hi) &&
            (slotEffectivePerm (borrowSlotToQtt s) != .none)) = true := hc
        simp only [hc', ↓reduceIte]
      · cases h
  | Write dst addr val =>
    simp only [stepRustBorrowOp] at h
    cases hl : lookupBorrow bst dst with
    | none => simp only [hl] at h; cases h
    | some s =>
      simp only [hl] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [stepQttOp]
        rw [lookupSlot_borrowToQtt, hl]
        have h1 : (borrowStateToQtt bst).activeRegions.contains (borrowSlotToQtt s).region = true := by
          simp [borrowStateToQtt, borrowSlotToQtt]
        simp only [Option.map_some, h1, Bool.true_and]
        have hc' : (decide ((borrowSlotToQtt s).lo ≤ addr ∧ addr < (borrowSlotToQtt s).hi) &&
            (slotEffectivePerm (borrowSlotToQtt s) == .exclusive)) = true := hc
        simp only [hc', ↓reduceIte]
      · cases h
  | Move src dst =>
    simp only [stepRustBorrowOp] at h
    cases hl : lookupBorrow bst src with
    | none => simp only [hl] at h; cases h
    | some s =>
      simp only [hl] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨hnone, hqnz⟩, hst⟩, hlt⟩
        simp only [stepQttOp, lookupSlot_borrowToQtt, hl, Option.map_some, Option.isNone_map, hnone]
        simp only [hqnz, beq_self_eq_true, hlt, borrowSlotToQtt, hst]
        congr 1
        simp only [borrowStateToQtt, insertSlot, List.map_cons]
        congr 1
        have hu := updateSlot_borrowToQtt bst src { s with status := .moved }
        simpa [borrowStateToQtt, borrowSlotToQtt] using hu
      · cases h
  | BorrowShared owner loan =>
    simp only [stepRustBorrowOp] at h
    cases hl : lookupBorrow bst owner with
    | none => simp only [hl] at h; cases h
    | some s =>
      simp only [hl] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        rcases hc with ⟨hnone, hqnz⟩
        cases hst : s.status with
        | owned sc mb =>
          cases mb with
          | true => simp only [hst] at h; cases h
          | false =>
            simp only [hst] at h; simp only [Option.some.injEq] at h; subst h
            simp only [stepQttOp, lookupSlot_borrowToQtt, hl, Option.map_some, Option.isNone_map,
              hnone, hqnz, borrowSlotToQtt, hst]
            congr 1
            simp only [borrowStateToQtt, insertSlot, List.map_cons]
            congr 1
            have hu := updateSlot_borrowToQtt bst owner { s with status := .owned (sc + 1) false }
            simpa [borrowStateToQtt, borrowSlotToQtt] using hu
        | sharedInput =>
          simp only [hst] at h; simp only [Option.some.injEq] at h; subst h
          simp only [stepQttOp, lookupSlot_borrowToQtt, hl, Option.map_some, Option.isNone_map,
            hnone, hqnz, borrowSlotToQtt, hst]
          rfl
        | sharedBorrow _ | mutBorrow _ | moved | dead => simp only [hst] at h; cases h
      · cases h
  | BorrowMut owner loan =>
    simp only [stepRustBorrowOp] at h
    cases hl : lookupBorrow bst owner with
    | none => simp only [hl] at h; cases h
    | some s =>
      simp only [hl] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨hnone, hqnz⟩, hst⟩, hlt⟩
        simp only [stepQttOp, lookupSlot_borrowToQtt, hl, Option.map_some, Option.isNone_map,
          hnone, hqnz, borrowSlotToQtt, hst, beq_self_eq_true, hlt]
        congr 1
        simp only [borrowStateToQtt, insertSlot, List.map_cons]
        congr 1
        have hu := updateSlot_borrowToQtt bst owner { s with status := .owned 0 true }
        simpa [borrowStateToQtt, borrowSlotToQtt] using hu
      · cases h
  | EndBorrow loan =>
    simp only [stepRustBorrowOp] at h
    cases hl : lookupBorrow bst loan with
    | none => simp only [hl] at h; cases h
    | some ls =>
      simp only [hl] at h
      cases hlst : ls.status with
      | sharedBorrow owner =>
        simp only [hlst] at h
        cases ho : lookupBorrow bst owner with
        | none => simp only [ho] at h; cases h
        | some os =>
          simp only [ho] at h
          by_cases heqOL : (owner == loan) = true
          · simp [heqOL] at h
          · have heqOLf : (owner == loan) = false := Bool.eq_false_iff.mpr heqOL
            simp only [heqOLf, Bool.false_eq_true, ↓reduceIte] at h
            cases host : os.status with
            | owned sc mb =>
              cases sc with
              | zero => simp only [host] at h; cases h
              | succ sc' =>
                cases mb with
                | true => simp only [host] at h; cases h
                | false =>
                  simp only [host] at h
                  split at h
                  · cases h
                  · rename_i hok
                    simp only [Option.some.injEq] at h; subst h
                    simp only [stepQttOp, lookupSlot_borrowToQtt, hl, ho, Option.map_some,
                      borrowSlotToQtt, hlst, host, heqOLf, Bool.false_eq_true, ↓reduceIte,
                      noOverlap_borrowToQtt, hok]
                    congr 1
                    have hu1 := updateSlot_borrowToQtt bst loan { ls with status := .dead }
                    have hu2 := updateSlot_borrowToQtt (updateBorrow bst loan { ls with status := .dead })
                      owner { os with status := .owned sc' false }
                    simp only [borrowStateToQtt, borrowSlotToQtt] at hu1 hu2 ⊢
                    rw [hu1, hu2]
            | sharedInput =>
              simp only [host] at h; simp only [Option.some.injEq] at h; subst h
              simp only [stepQttOp, lookupSlot_borrowToQtt, hl, ho, Option.map_some,
                borrowSlotToQtt, hlst, host, heqOLf, Bool.false_eq_true, ↓reduceIte]
              congr 1
              have hu1 := updateSlot_borrowToQtt bst loan { ls with status := .dead }
              simpa [borrowStateToQtt, borrowSlotToQtt] using hu1
            | sharedBorrow _ | mutBorrow _ | moved | dead => simp only [host] at h; cases h
      | mutBorrow owner =>
        simp only [hlst] at h
        cases ho : lookupBorrow bst owner with
        | none => simp only [ho] at h; cases h
        | some os =>
          simp only [ho] at h
          split at h
          · rename_i hc
            simp only [Option.some.injEq] at h; subst h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            rcases hc with ⟨⟨⟨⟨hneOL, host⟩, hlo⟩, hhi⟩, hq⟩
            simp only [stepQttOp, lookupSlot_borrowToQtt, hl, ho, Option.map_some,
              borrowSlotToQtt, hlst, host, hneOL, hlo, hhi, hq, beq_self_eq_true,
              Bool.and_self, ↓reduceIte]
            congr 1
            have hu1 := updateSlot_borrowToQtt bst loan { ls with status := .dead }
            have hu2 := updateSlot_borrowToQtt (updateBorrow bst loan { ls with status := .dead })
              owner { os with status := .owned 0 false }
            simp only [borrowStateToQtt] at hu1 hu2 ⊢
            congr 1
            have h1' : updateSlot (List.map (fun x => (x.fst, borrowSlotToQtt x.snd)) bst) loan
                { lo := ls.lo, hi := ls.hi, qty := ls.qty, region := 0, status := .dead } =
                List.map (fun x => (x.fst, borrowSlotToQtt x.snd)) (updateBorrow bst loan { ls with status := .dead }) := hu1
            rw [h1']
            simpa [borrowSlotToQtt, hlo, hhi, hq] using hu2
          · cases h
      | owned _ _ | sharedInput | moved | dead => simp only [hlst] at h; cases h
  | Call cid cspec argNodes =>
    simp only [stepRustBorrowOp] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [stepQttOp, checkCallArgs_borrowToQtt, noOverlap_borrowToQtt, hc, ↓reduceIte]
    · cases h
  | RegionEnter _ | RegionExit _ | SplitFrame _ _ _ _ _ _ _ | JoinFrame _ _ _ => cases h

private theorem runRustBorrow_refines_runQtt (spec : QttSpec) :
    ∀ (nodes : List GraphNode) (bst bst' : BorrowState),
      runRustBorrow spec bst nodes = some bst' →
      runQtt spec (borrowStateToQtt bst) nodes = some (borrowStateToQtt bst')
  | [], bst, bst', h => by
    simp only [runRustBorrow, Option.some.injEq] at h; subst h; rfl
  | n :: rest, bst, bst', h => by
    simp only [runRustBorrow] at h
    cases hs : stepRustBorrow spec bst n with
    | none => rw [hs] at h; cases h
    | some bst1 =>
      rw [hs] at h
      have hqStep : stepQtt spec (borrowStateToQtt bst) n = some (borrowStateToQtt bst1) := by
        cases hq : n.qty with
        | Zero => simp [stepRustBorrow, hq] at hs; subst hs; simp [stepQtt, hq]
        | One | Many =>
          simp only [stepRustBorrow, hq] at hs
          simp only [stepQtt, hq]
          exact stepRustBorrowOp_refines_stepQttOp spec bst bst1 n.op hs
      simp only [runQtt, hqStep]
      exact runRustBorrow_refines_runQtt spec rest bst1 bst' h

/-- Verified reflection embedding: every `checkRustBorrow`-accepted graph reflects into `checkQtt`. -/
theorem checkRustBorrow_implies_checkQtt (g : GraphIR) (h : checkRustBorrow g = true) :
    checkQtt g = true := by
  simp only [checkRustBorrow, Bool.and_eq_true, Option.isSome_iff_exists] at h
  rcases h with ⟨hbc, bst', hrun⟩
  simp only [checkQtt, hbc, Bool.true_and, Option.isSome_iff_exists]
  refine ⟨borrowStateToQtt bst', ?_⟩
  rw [← initBorrow_toQtt]
  exact runRustBorrow_refines_runQtt g.spec g.nodes (initBorrowState g) bst' hrun

/--
**Master Verified-Reflection Theorem #2 (`checkRustBorrow_sound`)**:
If the executable Rust Borrow-Checker game `checkRustBorrow g` returns `true`, then `g`
satisfies `QttBoundaryValid g`.
-/
theorem checkRustBorrow_sound : ∀ g : GraphIR, checkRustBorrow g = true → QttBoundaryValid g :=
  fun g h => checkQtt_boundary_sound g (checkRustBorrow_implies_checkQtt g h)

/-! #### Reflection #3: `checkRegionGame` ⊑ `checkQtt` → `QttBoundaryValid` -/

private theorem lookupSlot_regionToQtt (slots : List (NodeId × RegionSlot)) (id : NodeId) :
    lookupSlot (slots.map fun (k, s) => (k, regionSlotToQtt s)) id =
      (lookupRegion slots id).map regionSlotToQtt := by
  induction slots with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    simp only [List.map_cons, lookupSlot, lookupRegion] at ih ⊢
    split
    · rfl
    · exact ih

private theorem updateSlot_regionToQtt (slots : List (NodeId × RegionSlot)) (id : NodeId) (s' : RegionSlot) :
    updateSlot (slots.map fun (k, s) => (k, regionSlotToQtt s)) id (regionSlotToQtt s') =
      (updateRegion slots id s').map fun (k, s) => (k, regionSlotToQtt s) := by
  induction slots with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    simp only [updateRegion, updateSlot, List.map_cons] at ih ⊢
    by_cases h : (k0 == id) = true
    · simp only [h, ↓reduceIte]; exact congrArg ((k0, regionSlotToQtt s') :: ·) ih
    · have hf : (k0 == id) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact congrArg ((k0, regionSlotToQtt s0) :: ·) ih

private theorem noOverlap_regionToQtt (slots : List (NodeId × RegionSlot)) (lo hi : Addr) :
    noActiveOverlapExcept (slots.map fun (k, s) => (k, regionSlotToQtt s)) [] lo hi =
      noRegionOverlap slots lo hi := by
  induction slots with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    simp only [noActiveOverlapExcept, noRegionOverlap, List.map_cons, List.all_cons,
      List.contains_nil, Bool.false_or, regionEffectivePerm, regionSlotToQtt] at ih ⊢
    rw [ih]

private theorem checkCallArgs_regionToQtt (rst : RegionState) (args : List NodeId)
    (inputs : List BoundaryCap) :
    checkCallArgs (regionStateToQtt rst) args inputs = checkRegionCallArgs rst args inputs := by
  simp only [checkCallArgs, checkRegionCallArgs]
  congr 1
  suffices ∀ (ps : List (NodeId × BoundaryCap)),
      (ps.all fun (argId, cap) =>
        match cap.qty with
        | .Zero => true
        | .One | .Many =>
          match lookupSlot (regionStateToQtt rst).slots argId with
          | none => false
          | some s =>
            (regionStateToQtt rst).activeRegions.contains s.region &&
            decide (s.lo ≤ cap.addrLo ∧ cap.addrHi ≤ s.hi) &&
            match cap.perm with
            | .none => true
            | .exclusive => slotEffectivePerm s == .exclusive
            | .shared => slotEffectivePerm s != .none) =
      (ps.all fun (argId, cap) =>
        match cap.qty with
        | .Zero => true
        | .One | .Many =>
          match lookupRegion rst.slots argId with
          | none => false
          | some s =>
            rst.activeRegions.contains s.region &&
            decide (s.lo ≤ cap.addrLo ∧ cap.addrHi ≤ s.hi) &&
            match cap.perm with
            | .none => true
            | .exclusive => regionEffectivePerm s == .exclusive
            | .shared => regionEffectivePerm s != .none) from this (args.zip inputs)
  intro ps
  induction ps with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨argId, cap⟩
    simp only [List.all_cons]
    rw [ih]
    congr 1
    cases cap.qty with
    | Zero => rfl
    | One | Many =>
      simp only [regionStateToQtt, lookupSlot_regionToQtt]
      cases lookupRegion rst.slots argId with
      | none => rfl
      | some s => simp [regionSlotToQtt, regionEffectivePerm]

private theorem initRegion_toQtt (g : GraphIR) :
    regionStateToQtt (initRegionState g) = initQttState g := by
  simp only [regionStateToQtt, initRegionState, initQttState, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  rcases p with ⟨nid, c⟩
  cases hq : c.qty <;> cases hp : c.perm <;> simp [regionSlotToQtt, capToSlot, hq, hp]

private theorem stepRegionGameOp_refines_stepQttOp (spec : QttSpec) (rst rst' : RegionState) (op : Op)
    (h : stepRegionGameOp spec rst op = some rst') :
    stepQttOp spec (regionStateToQtt rst) op = some (regionStateToQtt rst') := by
  cases op with
  | RegionEnter rid =>
    simp only [stepRegionGameOp] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [stepQttOp, regionStateToQtt, hc, ↓reduceIte]
    · cases h
  | RegionExit rid =>
    simp only [stepRegionGameOp] at h
    cases hact : rst.activeRegions with
    | nil => simp only [hact] at h; cases h
    | cons top rest =>
      simp only [hact] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [stepQttOp, regionStateToQtt, hact, hc, ↓reduceIte, List.map_map]
        congr 1; congr 1
        apply List.map_congr_left
        intro p _
        rcases p with ⟨k, s⟩
        simp only [Function.comp_def, regionSlotToQtt]
        split <;> rfl
      · cases h
  | Alloc dst addr len initVal rid qty =>
    simp only [stepRegionGameOp] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true] at hc
      rcases hc with ⟨⟨⟨⟨⟨hnone, hqnz⟩, hlen⟩, hrid⟩, hloc⟩, hnoOv⟩
      simp only [stepQttOp, regionStateToQtt, lookupSlot_regionToQtt, noOverlap_regionToQtt,
        Option.isNone_map, hnone, hqnz, hlen, hrid, hloc, hnoOv, Bool.and_self, ↓reduceIte]
      rfl
    · cases h
  | Read src addr =>
    simp only [stepRegionGameOp] at h
    cases hl : lookupRegion rst.slots src with
    | none => simp only [hl] at h; cases h
    | some s =>
      simp only [hl] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [stepQttOp, regionStateToQtt]
        rw [lookupSlot_regionToQtt, hl]
        simp only [Option.map_some]
        have hc' : (rst.activeRegions.contains (regionSlotToQtt s).region &&
            decide ((regionSlotToQtt s).lo ≤ addr ∧ addr < (regionSlotToQtt s).hi) &&
            (slotEffectivePerm (regionSlotToQtt s) != .none)) = true := hc
        simp only [hc', ↓reduceIte]
      · cases h
  | Write dst addr val =>
    simp only [stepRegionGameOp] at h
    cases hl : lookupRegion rst.slots dst with
    | none => simp only [hl] at h; cases h
    | some s =>
      simp only [hl] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [stepQttOp, regionStateToQtt]
        rw [lookupSlot_regionToQtt, hl]
        simp only [Option.map_some]
        have hc' : (rst.activeRegions.contains (regionSlotToQtt s).region &&
            decide ((regionSlotToQtt s).lo ≤ addr ∧ addr < (regionSlotToQtt s).hi) &&
            (slotEffectivePerm (regionSlotToQtt s) == .exclusive)) = true := hc
        simp only [hc', ↓reduceIte]
      · cases h
  | Move src dst =>
    simp only [stepRegionGameOp] at h
    cases hl : lookupRegion rst.slots src with
    | none => simp only [hl] at h; cases h
    | some s =>
      simp only [hl] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨⟨hnone, hrid⟩, hqnz⟩, hst⟩, hlt⟩
        simp only [stepQttOp, regionStateToQtt, lookupSlot_regionToQtt, hl, Option.map_some,
          Option.isNone_map, hnone]
        simp only [regionSlotToQtt, hrid, hqnz, hst, beq_self_eq_true, hlt, Bool.and_self, ↓reduceIte]
        congr 1; simp only [insertSlot, List.map_cons]; congr 1
        have hu := updateSlot_regionToQtt rst.slots src { s with status := .moved }
        simp only [regionSlotToQtt] at hu ⊢
        exact congrArg _ hu
      · cases h
  | Call cid cspec argNodes =>
    simp only [stepRegionGameOp] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [stepQttOp, checkCallArgs_regionToQtt]
      simp only [regionStateToQtt, noOverlap_regionToQtt, hc, ↓reduceIte]
    · cases h
  | BorrowShared _ _ | BorrowMut _ _ | EndBorrow _
  | SplitFrame _ _ _ _ _ _ _ | JoinFrame _ _ _ => cases h

private theorem runRegionGame_refines_runQtt (spec : QttSpec) :
    ∀ (nodes : List GraphNode) (rst rst' : RegionState),
      runRegionGame spec rst nodes = some rst' →
      runQtt spec (regionStateToQtt rst) nodes = some (regionStateToQtt rst')
  | [], rst, rst', h => by
    simp only [runRegionGame, Option.some.injEq] at h; subst h; rfl
  | n :: rest, rst, rst', h => by
    simp only [runRegionGame] at h
    cases hs : stepRegionGame spec rst n with
    | none => rw [hs] at h; cases h
    | some rst1 =>
      rw [hs] at h
      have hqStep : stepQtt spec (regionStateToQtt rst) n = some (regionStateToQtt rst1) := by
        cases hq : n.qty with
        | Zero => simp [stepRegionGame, hq] at hs; subst hs; simp [stepQtt, hq]
        | One | Many =>
          simp only [stepRegionGame, hq] at hs
          simp only [stepQtt, hq]
          exact stepRegionGameOp_refines_stepQttOp spec rst rst1 n.op hs
      simp only [runQtt, hqStep]
      exact runRegionGame_refines_runQtt spec rest rst1 rst' h

/-- Verified reflection embedding: every `checkRegionGame`-accepted graph reflects into `checkQtt`. -/
theorem checkRegionGame_implies_checkQtt (g : GraphIR) (h : checkRegionGame g = true) :
    checkQtt g = true := by
  simp only [checkRegionGame, Bool.and_eq_true, Option.isSome_iff_exists] at h
  rcases h with ⟨hbc, rst', hrun⟩
  simp only [checkQtt, hbc, Bool.true_and, Option.isSome_iff_exists]
  refine ⟨regionStateToQtt rst', ?_⟩
  rw [← initRegion_toQtt]
  exact runRegionGame_refines_runQtt g.spec g.nodes (initRegionState g) rst' hrun

/--
**Master Verified-Reflection Theorem #3 (`checkRegionGame_sound`)**:
If the executable Region Calculus game `checkRegionGame g` returns `true`, then `g`
satisfies `QttBoundaryValid g`.
-/
theorem checkRegionGame_sound : ∀ g : GraphIR, checkRegionGame g = true → QttBoundaryValid g :=
  fun g h => checkQtt_boundary_sound g (checkRegionGame_implies_checkQtt g h)

/-! #### Reflection #4: `checkSepLogicGame` ⊑ `checkQtt` → `QttBoundaryValid` -/

private theorem lookupSlot_sepToQtt (sst : SepState) (id : NodeId) :
    lookupSlot (sepStateToQtt sst).slots id = (lookupSep sst id).map sepSlotToQtt := by
  induction sst with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    simp only [sepStateToQtt, List.map_cons, lookupSlot, lookupSep] at ih ⊢
    split
    · rfl
    · exact ih

private theorem updateSlot_sepToQtt (sst : SepState) (id : NodeId) (s' : SepSlot) :
    updateSlot (sepStateToQtt sst).slots id (sepSlotToQtt s') =
      (sepStateToQtt (updateSep sst id s')).slots := by
  induction sst with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    simp only [sepStateToQtt, updateSep, updateSlot, List.map_cons] at ih ⊢
    by_cases h : (k0 == id) = true
    · simp only [h, ↓reduceIte]; exact congrArg ((k0, sepSlotToQtt s') :: ·) ih
    · have hf : (k0 == id) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact congrArg ((k0, sepSlotToQtt s0) :: ·) ih

private theorem noOverlap_sepToQtt (sst : SepState) (ex : List NodeId) (lo hi : Addr) :
    noActiveOverlapExcept (sepStateToQtt sst).slots ex lo hi =
      noSepOverlapExcept sst ex lo hi := by
  induction sst with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k0, s0⟩
    simp only [sepStateToQtt, noActiveOverlapExcept, noSepOverlapExcept,
      List.map_cons, List.all_cons, sepEffectivePerm, sepSlotToQtt] at ih ⊢
    rw [ih]

private theorem checkCallArgs_sepToQtt (sst : SepState) (args : List NodeId)
    (inputs : List BoundaryCap) :
    checkCallArgs (sepStateToQtt sst) args inputs = checkSepCallArgs sst args inputs := by
  simp only [checkCallArgs, checkSepCallArgs]
  congr 1
  suffices ∀ (ps : List (NodeId × BoundaryCap)),
      (ps.all fun (argId, cap) =>
        match cap.qty with
        | .Zero => true
        | .One | .Many =>
          match lookupSlot (sepStateToQtt sst).slots argId with
          | none => false
          | some s =>
            (sepStateToQtt sst).activeRegions.contains s.region &&
            decide (s.lo ≤ cap.addrLo ∧ cap.addrHi ≤ s.hi) &&
            match cap.perm with
            | .none => true
            | .exclusive => slotEffectivePerm s == .exclusive
            | .shared => slotEffectivePerm s != .none) =
      (ps.all fun (argId, cap) =>
        match cap.qty with
        | .Zero => true
        | .One | .Many =>
          match lookupSep sst argId with
          | none => false
          | some s =>
            decide (s.lo ≤ cap.addrLo ∧ cap.addrHi ≤ s.hi) &&
            match cap.perm with
            | .none => true
            | .exclusive => sepEffectivePerm s == .exclusive
            | .shared => sepEffectivePerm s != .none) from this (args.zip inputs)
  intro ps
  induction ps with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨argId, cap⟩
    simp only [List.all_cons]
    rw [ih]
    congr 1
    cases cap.qty with
    | Zero => rfl
    | One | Many =>
      rw [lookupSlot_sepToQtt]
      cases lookupSep sst argId with
      | none => rfl
      | some s => simp [sepStateToQtt, sepSlotToQtt, sepEffectivePerm]

private theorem initSep_toQtt (g : GraphIR) :
    sepStateToQtt (initSepState g) = initQttState g := by
  simp only [sepStateToQtt, initSepState, initQttState, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  rcases p with ⟨nid, c⟩
  cases hq : c.qty <;> cases hp : c.perm <;> simp [sepSlotToQtt, capToSlot, hq, hp]

private theorem stepSepLogicGameOp_refines_stepQttOp (spec : QttSpec) (sst sst' : SepState) (op : Op)
    (h : stepSepLogicGameOp spec sst op = some sst') :
    stepQttOp spec (sepStateToQtt sst) op = some (sepStateToQtt sst') := by
  cases op with
  | Alloc dst addr len initVal rid qty =>
    simp only [stepSepLogicGameOp, Bool.and_eq_true, beq_iff_eq] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      rcases hc with ⟨⟨⟨⟨⟨hrid, hnone⟩, hqnz⟩, hlen⟩, hloc⟩, hnoOv⟩
      subst hrid
      simp only [stepQttOp]
      rw [lookupSlot_sepToQtt, noOverlap_sepToQtt]
      have hreg : (sepStateToQtt sst).activeRegions.contains 0 = true := by simp [sepStateToQtt]
      simp only [Option.isNone_map, hnone, hqnz, hlen, hreg, hloc, hnoOv, Bool.and_self, ↓reduceIte]
      rfl
    · cases h
  | Read src addr =>
    simp only [stepSepLogicGameOp] at h
    cases hl : lookupSep sst src with
    | none => simp only [hl] at h; cases h
    | some s =>
      simp only [hl] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [stepQttOp]
        rw [lookupSlot_sepToQtt, hl]
        have h1 : (sepStateToQtt sst).activeRegions.contains (sepSlotToQtt s).region = true := by
          simp [sepStateToQtt, sepSlotToQtt]
        simp only [Option.map_some, h1, Bool.true_and]
        have hc' : (decide ((sepSlotToQtt s).lo ≤ addr ∧ addr < (sepSlotToQtt s).hi) &&
            (slotEffectivePerm (sepSlotToQtt s) != .none)) = true := hc
        simp only [hc', ↓reduceIte]
      · cases h
  | Write dst addr val =>
    simp only [stepSepLogicGameOp] at h
    cases hl : lookupSep sst dst with
    | none => simp only [hl] at h; cases h
    | some s =>
      simp only [hl] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [stepQttOp]
        rw [lookupSlot_sepToQtt, hl]
        have h1 : (sepStateToQtt sst).activeRegions.contains (sepSlotToQtt s).region = true := by
          simp [sepStateToQtt, sepSlotToQtt]
        simp only [Option.map_some, h1, Bool.true_and]
        have hc' : (decide ((sepSlotToQtt s).lo ≤ addr ∧ addr < (sepSlotToQtt s).hi) &&
            (slotEffectivePerm (sepSlotToQtt s) == .exclusive)) = true := hc
        simp only [hc', ↓reduceIte]
      · cases h
  | Move src dst =>
    simp only [stepSepLogicGameOp] at h
    cases hl : lookupSep sst src with
    | none => simp only [hl] at h; cases h
    | some s =>
      simp only [hl] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨hnone, hqnz⟩, hst⟩, hlt⟩
        simp only [stepQttOp, lookupSlot_sepToQtt, hl, Option.map_some, Option.isNone_map,
          hnone, hqnz, sepSlotToQtt, hst, beq_self_eq_true, hlt]
        congr 1
        simp only [sepStateToQtt, insertSlot, List.map_cons]
        congr 1
        have hu := updateSlot_sepToQtt sst src { s with status := .moved }
        simpa [sepStateToQtt, sepSlotToQtt] using hu
      · cases h
  | SplitFrame parent left right lLo lHi rLo rHi =>
    simp only [stepSepLogicGameOp] at h
    cases hl : lookupSep sst parent with
    | none => simp only [hl] at h; cases h
    | some ps =>
      simp only [hl] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨hneLR, hnoneL⟩, hnoneR⟩, hqnz⟩, hpst⟩, hlt⟩, hsub⟩, hdisj⟩
        simp only [stepQttOp, lookupSlot_sepToQtt, hl, Option.map_some, Option.isNone_map,
          hneLR, hnoneL, hnoneR, hqnz, sepSlotToQtt, hpst, beq_self_eq_true,
          hlt, hsub, hdisj, Bool.and_self]
        congr 1
        simp only [sepStateToQtt, insertSlot, List.map_cons]
        congr 1; congr 1
        have hu := updateSlot_sepToQtt sst parent { ps with status := .split left right }
        simpa [sepStateToQtt, sepSlotToQtt] using hu
      · cases h
  | JoinFrame left right parent =>
    simp only [stepSepLogicGameOp] at h
    cases hp : lookupSep sst parent with
    | none => simp only [hp] at h; cases h
    | some ps =>
      cases hl : lookupSep sst left with
      | none => simp only [hp, hl] at h; cases h
      | some ls =>
        cases hr : lookupSep sst right with
        | none => simp only [hp, hl, hr] at h; cases h
        | some rs =>
          simp only [hp, hl, hr] at h
          split at h
          · rename_i hc
            simp only [Option.some.injEq] at h; subst h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            rcases hc with ⟨⟨⟨⟨⟨⟨hneLR, hnePL⟩, hnePR⟩, hpst⟩, hlst⟩, hrst⟩, hnoOv⟩
            have hreg : (sepStateToQtt sst).activeRegions.contains (sepSlotToQtt ps).region = true := by
              simp [sepStateToQtt, sepSlotToQtt]
            simp only [stepQttOp, lookupSlot_sepToQtt, hp, hl, hr, Option.map_some,
              hneLR, hnePL, hnePR, hreg, noOverlap_sepToQtt]
            simp only [sepSlotToQtt, hpst, hlst, hrst, hnoOv, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            congr 1
            have hu1 := updateSlot_sepToQtt sst left { ls with status := .dead }
            have hu2 := updateSlot_sepToQtt (updateSep sst left { ls with status := .dead })
              right { rs with status := .dead }
            have hu3 := updateSlot_sepToQtt
              (updateSep (updateSep sst left { ls with status := .dead }) right { rs with status := .dead })
              parent { ps with status := .owned }
            simp only [sepStateToQtt] at hu1 hu2 hu3 ⊢
            congr 1
            have h1' : updateSlot (List.map (fun x => (x.fst, sepSlotToQtt x.snd)) sst) left
                { lo := ls.lo, hi := ls.hi, qty := ls.qty, region := 0, status := .dead } =
                List.map (fun x => (x.fst, sepSlotToQtt x.snd)) (updateSep sst left { ls with status := .dead }) := hu1
            have h2' : updateSlot (List.map (fun x => (x.fst, sepSlotToQtt x.snd)) (updateSep sst left { ls with status := .dead })) right
                { lo := rs.lo, hi := rs.hi, qty := rs.qty, region := 0, status := .dead } =
                List.map (fun x => (x.fst, sepSlotToQtt x.snd))
                  (updateSep (updateSep sst left { ls with status := .dead }) right { rs with status := .dead }) := hu2
            rw [h1', h2']
            simpa [sepSlotToQtt] using hu3
          · cases h
  | Call cid cspec argNodes =>
    simp only [stepSepLogicGameOp] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      simp only [stepQttOp, checkCallArgs_sepToQtt, noOverlap_sepToQtt, hc, ↓reduceIte]
    · cases h
  | BorrowShared _ _ | BorrowMut _ _ | EndBorrow _ | RegionEnter _ | RegionExit _ => cases h

private theorem runSepLogicGame_refines_runQtt (spec : QttSpec) :
    ∀ (nodes : List GraphNode) (sst sst' : SepState),
      runSepLogicGame spec sst nodes = some sst' →
      runQtt spec (sepStateToQtt sst) nodes = some (sepStateToQtt sst')
  | [], sst, sst', h => by
    simp only [runSepLogicGame, Option.some.injEq] at h; subst h; rfl
  | n :: rest, sst, sst', h => by
    simp only [runSepLogicGame] at h
    cases hs : stepSepLogicGame spec sst n with
    | none => rw [hs] at h; cases h
    | some sst1 =>
      rw [hs] at h
      have hqStep : stepQtt spec (sepStateToQtt sst) n = some (sepStateToQtt sst1) := by
        cases hq : n.qty with
        | Zero => simp [stepSepLogicGame, hq] at hs; subst hs; simp [stepQtt, hq]
        | One | Many =>
          simp only [stepSepLogicGame, hq] at hs
          simp only [stepQtt, hq]
          exact stepSepLogicGameOp_refines_stepQttOp spec sst sst1 n.op hs
      simp only [runQtt, hqStep]
      exact runSepLogicGame_refines_runQtt spec rest sst1 sst' h

/-- Verified reflection embedding: every `checkSepLogicGame`-accepted graph reflects into `checkQtt`. -/
theorem checkSepLogicGame_implies_checkQtt (g : GraphIR) (h : checkSepLogicGame g = true) :
    checkQtt g = true := by
  simp only [checkSepLogicGame, Bool.and_eq_true, Option.isSome_iff_exists] at h
  rcases h with ⟨hbc, sst', hrun⟩
  simp only [checkQtt, hbc, Bool.true_and, Option.isSome_iff_exists]
  refine ⟨sepStateToQtt sst', ?_⟩
  rw [← initSep_toQtt]
  exact runSepLogicGame_refines_runQtt g.spec g.nodes (initSepState g) sst' hrun

/--
**Master Verified-Reflection Theorem #4 (`checkSepLogicGame_sound`)**:
If the executable Separation Logic game `checkSepLogicGame g` returns `true`, then `g`
satisfies `QttBoundaryValid g`.
-/
theorem checkSepLogicGame_sound : ∀ g : GraphIR, checkSepLogicGame g = true → QttBoundaryValid g :=
  fun g h => checkQtt_boundary_sound g (checkSepLogicGame_implies_checkQtt g h)

/-! ### Section 8: Polymorphic Cross-Game Composition & Raw-Asm Escape Hatch -/

/-- Every call site targeting `cid` inside `caller` declares the exact boundary spec `expectedSpec`. -/
def CallSitesMatchSpec (caller : GraphIR) (cid : CalleeId) (expectedSpec : QttSpec) : Prop :=
  ∀ n ∈ caller.nodes, n.qty ≠ .Zero →
    match n.op with
    | .Call cid' cspec _ => cid' = cid → cspec = expectedSpec
    | _ => True

/-- Every call site targeting any OTHER callee `cid' ≠ cid` is already refined in `baseEnv`. -/
def OtherCalleesRefine (baseEnv : CalleeEnv) (caller : GraphIR) (cid : CalleeId) : Prop :=
  ∀ n ∈ caller.nodes, n.qty ≠ .Zero →
    match n.op with
    | .Call cid' cspec _ => cid' ≠ cid → RefinesSpec (baseEnv cid') cspec
    | _ => True

private theorem linkCallee_refines_env {baseEnv : CalleeEnv} {caller : GraphIR}
    {cid : CalleeId} {spec : QttSpec} {impl : Mem → Mem}
    (hmatch : CallSitesMatchSpec caller cid spec)
    (hother : OtherCalleesRefine baseEnv caller cid)
    (himpl : RefinesSpec impl spec) :
    CalleeEnvRefines (linkCallee baseEnv cid impl) caller := by
  intro n hmem hqnz
  have hm := hmatch n hmem hqnz
  have ho := hother n hmem hqnz
  cases hop : n.op with
  | Call cid' cspec argNodes =>
    simp only [hop] at hm ho ⊢
    by_cases heq : cid' = cid
    · subst heq
      have hspec := hm rfl
      subst hspec
      simpa [linkCallee] using himpl
    · have hb : (cid' == cid) = false := beq_false_of_ne heq
      simpa [linkCallee, hb] using ho heq
  | _ => trivial

/--
**Master Theorem #5 — Polymorphic Cross-Game Composition (`cross_game_composition_sound`)**:

For ANY two safety games `G1`, `G2 : GraphIR → Bool` whose checkers imply `QttBoundaryValid`
(e.g. `checkRustBorrow`, `checkRegionGame`, `checkSepLogicGame`, `checkQtt`, or ANY future
third-party library game!), composing a `G1`-checked `caller` with a `G2`-checked `callee`
whose boundary `QttSpec`s match:
1. Produces a linked environment `linkedEnv` satisfying `CalleeEnvRefines linkedEnv caller`,
2. Preserves full pure-DTT `MemSafe caller` AND `MemSafe callee`,
3. Preserves `RefinesSpec` of the composed tag-free erased execution `runErased linkedEnv · caller`
   (ZERO runtime tags: `Qty.Zero` capabilities and all borrow/region/frame annotations erased!),
4. Preserves every caller-external `Own ptr val` assertion across the entire composed execution!
-/
theorem cross_game_composition_sound
    (G1 G2 : GraphIR → Bool)
    (hG1 : ∀ g, G1 g = true → QttBoundaryValid g)
    (hG2 : ∀ g, G2 g = true → QttBoundaryValid g)
    (caller callee : GraphIR)
    (cid : CalleeId)
    (baseEnv calleeEnv : CalleeEnv)
    (hCaller : G1 caller = true)
    (hCallee : G2 callee = true)
    (hCalleeEnv : CalleeEnvRefines calleeEnv callee)
    (hMatch : CallSitesMatchSpec caller cid callee.spec)
    (hOther : OtherCalleesRefine baseEnv caller cid) :
    let calleeSem : Mem → Mem := fun m => runErased calleeEnv m callee
    let linkedEnv : CalleeEnv := linkCallee baseEnv cid calleeSem
    CalleeEnvRefines linkedEnv caller ∧
    MemSafe caller ∧
    MemSafe callee ∧
    RefinesSpec (fun m => runErased linkedEnv m caller) caller.spec ∧
    (∀ (m0 : Mem) (extFrame : Frame) (ptr val : Nat),
      FrameDisjoint (specFootprint caller.spec) extFrame →
      Own ptr val m0 extFrame →
      Own ptr val (runErased linkedEnv m0 caller) extFrame) ∧
    (capsFrame (eraseZeroCaps callee.spec.inputs) = capsFrame callee.spec.inputs) := by
  have hv1 := hG1 caller hCaller
  have hv2 := hG2 callee hCallee
  have hCalleeRef : RefinesSpec (fun m => runErased calleeEnv m callee) callee.spec :=
    hv2.2 calleeEnv hCalleeEnv
  have hLinkedEnv : CalleeEnvRefines (linkCallee baseEnv cid (fun m => runErased calleeEnv m callee)) caller :=
    linkCallee_refines_env hMatch hOther hCalleeRef
  have hCompRef : RefinesSpec (fun m => runErased (linkCallee baseEnv cid (fun m => runErased calleeEnv m callee)) m caller) caller.spec :=
    hv1.2 _ hLinkedEnv
  refine ⟨hLinkedEnv, hv1.1, hv2.1, hCompRef, ?_, capsFrame_eraseZeroCaps callee.spec.inputs⟩
  intro m0 extFrame ptr val hdisj hOwn
  have hnotEx : specFootprint caller.spec ptr ≠ .exclusive := by
    intro hex
    exact Exclusive_sep_Exclusive_disjoint hdisj hex hOwn.2
  have hsame := hCompRef.1 m0 ptr hnotEx
  dsimp only at hsame
  exact ⟨by rw [hsame]; exact hOwn.1, hOwn.2⟩

/--
**Master Theorem #6 — Direct Raw-Asm Escape Hatch (`raw_asm_refines_spec_composes`)**:

A raw machine-level implementation `asm : Mem → Mem` (e.g., hand-tuned AArch64 SIMD,
lock-free atomics, or kernel driver code) does NOT need to be represented in `GraphIR` and
does NOT need `checkRustBorrow`, `checkRegionGame`, `checkSepLogicGame`, or `checkQtt`
internally!

As long as `asm` directly satisfies `AsmRefinesSpec asm spec` (`Asm ⊑ Spec`), linking `asm`
into ANY `QttBoundaryValid` caller `caller` (checked by ANY game `G1`!) preserves full
`MemSafe caller`, full `RefinesSpec` of the composed tag-free execution, and every external
`Own ptr val` invariant!
-/
theorem raw_asm_refines_spec_composes
    (G1 : GraphIR → Bool)
    (hG1 : ∀ g, G1 g = true → QttBoundaryValid g)
    (caller : GraphIR)
    (cid : CalleeId)
    (spec : QttSpec)
    (asm : Mem → Mem)
    (baseEnv : CalleeEnv)
    (hCaller : G1 caller = true)
    (hAsm : AsmRefinesSpec asm spec)
    (hMatch : CallSitesMatchSpec caller cid spec)
    (hOther : OtherCalleesRefine baseEnv caller cid) :
    let linkedEnv : CalleeEnv := linkCallee baseEnv cid asm
    CalleeEnvRefines linkedEnv caller ∧
    MemSafe caller ∧
    RefinesSpec (fun m => runErased linkedEnv m caller) caller.spec ∧
    (∀ (m0 : Mem) (extFrame : Frame) (ptr val : Nat),
      FrameDisjoint (specFootprint caller.spec) extFrame →
      Own ptr val m0 extFrame →
      Own ptr val (runErased linkedEnv m0 caller) extFrame) := by
  have hv1 := hG1 caller hCaller
  have hLinkedEnv : CalleeEnvRefines (linkCallee baseEnv cid asm) caller :=
    linkCallee_refines_env hMatch hOther hAsm
  have hCompRef : RefinesSpec (fun m => runErased (linkCallee baseEnv cid asm) m caller) caller.spec :=
    hv1.2 _ hLinkedEnv
  refine ⟨hLinkedEnv, hv1.1, hCompRef, ?_⟩
  intro m0 extFrame ptr val hdisj hOwn
  have hnotEx : specFootprint caller.spec ptr ≠ .exclusive := by
    intro hex
    exact Exclusive_sep_Exclusive_disjoint hdisj hex hOwn.2
  have hsame := hCompRef.1 m0 ptr hnotEx
  dsimp only at hsame
  exact ⟨by rw [hsame]; exact hOwn.1, hOwn.2⟩

/-! ### Section 9: Concrete `decide`-Verified Positive & Negative End-to-End Tests -/

/-- Positive Test 1: Full universal QTT program combining regions, `Qty.One` linear alloc,
    shared borrow, exclusive `&mut` borrow, `P * Q` `SplitFrame`/`JoinFrame`, `Move`, and
    an erased `Qty.Zero` ghost proof node. -/
def progQttFullValid : GraphIR where
  spec   := { inputs := [], outputs := [], localLo := 0, localHi := 16 }
  params := []
  nodes  :=
    [ ⟨0,  .One,  .RegionEnter 1⟩
    , ⟨1,  .One,  .Alloc 10 0 8 0 1 .One⟩           -- allocate [0, 8) in region 1
    , ⟨2,  .Zero, .Write 999 999 12345⟩             -- Qty.Zero ghost witness: 100% erased!
    , ⟨3,  .One,  .BorrowShared 10 11⟩              -- &T shared loan 11
    , ⟨4,  .One,  .Read 11 0⟩                       -- read via &T
    , ⟨5,  .One,  .Read 10 1⟩                       -- owner can also read while shared-borrowed
    , ⟨6,  .One,  .EndBorrow 11⟩                    -- end &T loan
    , ⟨7,  .One,  .BorrowMut 10 12⟩                 -- &mut T exclusive loan 12
    , ⟨8,  .One,  .Write 12 0 42⟩                   -- write via &mut T
    , ⟨9,  .One,  .EndBorrow 12⟩                    -- end &mut T loan
    , ⟨10, .One,  .SplitFrame 10 13 14 0 4 4 8⟩     -- P * Q split into [0,4) and [4,8)
    , ⟨11, .One,  .Write 13 2 100⟩                  -- write left frame
    , ⟨12, .One,  .Write 14 6 200⟩                  -- write right frame
    , ⟨13, .One,  .JoinFrame 13 14 10⟩              -- join back into 10
    , ⟨14, .One,  .Move 10 15⟩                      -- linear move 10 -> 15
    , ⟨15, .One,  .Read 15 6⟩                       -- read via moved handle 15
    , ⟨16, .One,  .RegionExit 1⟩                    -- exit region 1
    ]

theorem test_pos_qtt_full_valid : checkQtt progQttFullValid = true := by decide

theorem test_pos_qtt_full_memsafe : MemSafe progQttFullValid :=
  checkQtt_sound progQttFullValid test_pos_qtt_full_valid

/-- Zero-tag erasure witness: `Qty.Zero` + all borrow/region/frame/move ops erase completely. -/
theorem test_pos_zero_tag_erasure :
    eraseGraph progQttFullValid =
      [ .initRange 0 8 0
      , .readAddr 0
      , .readAddr 1
      , .writeAddr 0 42
      , .writeAddr 2 100
      , .writeAddr 6 200
      , .readAddr 6
      ] := by decide

/-- Positive Test 2: Rust Borrow-Checker game (`&T` x2, NLL `EndBorrow`, `&mut T`, `Move`). -/
def progRustBorrowValid : GraphIR where
  spec   := { inputs := [], outputs := [], localLo := 0, localHi := 8 }
  params := []
  nodes  :=
    [ ⟨0, .One, .Alloc 1 0 4 7 0 .One⟩
    , ⟨1, .One, .BorrowShared 1 2⟩
    , ⟨2, .One, .BorrowShared 1 3⟩
    , ⟨3, .One, .Read 2 0⟩
    , ⟨4, .One, .Read 3 1⟩
    , ⟨5, .One, .EndBorrow 2⟩
    , ⟨6, .One, .EndBorrow 3⟩
    , ⟨7, .One, .BorrowMut 1 4⟩
    , ⟨8, .One, .Write 4 0 99⟩
    , ⟨9, .One, .EndBorrow 4⟩
    , ⟨10, .One, .Move 1 5⟩
    , ⟨11, .One, .Write 5 1 55⟩
    ]

theorem test_pos_rust_borrow_valid : checkRustBorrow progRustBorrowValid = true := by decide

theorem test_pos_rust_borrow_boundary_valid : QttBoundaryValid progRustBorrowValid :=
  checkRustBorrow_sound progRustBorrowValid test_pos_rust_borrow_valid

/-- Positive Test 3: Region Calculus game (`T in r` nested lexical arenas). -/
def progRegionValid : GraphIR where
  spec   := { inputs := [], outputs := [], localLo := 0, localHi := 16 }
  params := []
  nodes  :=
    [ ⟨0, .One, .RegionEnter 1⟩
    , ⟨1, .One, .Alloc 1 0 4 10 1 .One⟩
    , ⟨2, .One, .RegionEnter 2⟩
    , ⟨3, .One, .Alloc 2 4 4 20 2 .One⟩
    , ⟨4, .One, .Write 2 5 77⟩
    , ⟨5, .One, .Read 1 0⟩
    , ⟨6, .One, .RegionExit 2⟩
    , ⟨7, .One, .Write 1 2 88⟩
    , ⟨8, .One, .RegionExit 1⟩
    ]

theorem test_pos_region_valid : checkRegionGame progRegionValid = true := by decide

theorem test_pos_region_boundary_valid : QttBoundaryValid progRegionValid :=
  checkRegionGame_sound progRegionValid test_pos_region_valid

/-- Positive Test 4: Separation Logic `P * Q` Frame game (`SplitFrame` + disjoint writes + `JoinFrame`). -/
def progSepLogicValid : GraphIR where
  spec   :=
    { inputs  := [⟨0, 8, .One, .exclusive⟩]
    , outputs := [⟨0, 8, .One, .exclusive⟩]
    , localLo := 0
    , localHi := 0 }
  params := [(0, ⟨0, 8, .One, .exclusive⟩)]
  nodes  :=
    [ ⟨0, .One, .SplitFrame 0 1 2 0 4 4 8⟩
    , ⟨1, .One, .Write 1 1 111⟩
    , ⟨2, .One, .Write 2 5 222⟩
    , ⟨3, .One, .JoinFrame 1 2 0⟩
    , ⟨4, .One, .Read 0 1⟩
    ]

theorem test_pos_seplogic_valid : checkSepLogicGame progSepLogicValid = true := by decide

theorem test_pos_seplogic_boundary_valid : QttBoundaryValid progSepLogicValid :=
  checkSepLogicGame_sound progSepLogicValid test_pos_seplogic_valid

/-- Positive Test 5: Concrete Cross-Game Composition (`RustBorrow` caller calling
    `SepLogicGame` callee `progSepLogicValid` at `cid = 7` with an erased `Qty.Zero` boundary tag!). -/
def progCrossGameCaller : GraphIR where
  spec   :=
    { inputs  := [⟨0, 8, .One, .exclusive⟩, ⟨100, 104, .Zero, .exclusive⟩]
    , outputs := [⟨0, 8, .One, .exclusive⟩]
    , localLo := 0
    , localHi := 0 }
  params := [(0, ⟨0, 8, .One, .exclusive⟩), (1, ⟨100, 104, .Zero, .exclusive⟩)]
  nodes  :=
    [ ⟨0, .One, .BorrowMut 0 2⟩
    , ⟨1, .One, .Call 7 progSepLogicValid.spec [2]⟩
    , ⟨2, .One, .EndBorrow 2⟩
    , ⟨3, .One, .Read 0 5⟩
    ]

theorem test_pos_cross_game_caller_valid : checkRustBorrow progCrossGameCaller = true := by decide

theorem test_pos_cross_game_composition_e2e :
    let baseEnv : CalleeEnv := fun _ m => m
    let linked := linkCallee baseEnv 7 (fun m => runErased baseEnv m progSepLogicValid)
    MemSafe progCrossGameCaller ∧
    MemSafe progSepLogicValid ∧
    RefinesSpec (fun m => runErased linked m progCrossGameCaller) progCrossGameCaller.spec := by
  have h := cross_game_composition_sound
    checkRustBorrow checkSepLogicGame
    checkRustBorrow_sound checkSepLogicGame_sound
    progCrossGameCaller progSepLogicValid 7 (fun _ m => m) (fun _ m => m)
    test_pos_cross_game_caller_valid
    test_pos_seplogic_valid
    (by intro n hn _; simp [progSepLogicValid] at hn; rcases hn with rfl | rfl | rfl | rfl | rfl <;> trivial)
    (by intro n hn _; simp [progCrossGameCaller] at hn; rcases hn with rfl | rfl | rfl | rfl <;> simp)
    (by intro n hn _; simp [progCrossGameCaller] at hn; rcases hn with rfl | rfl | rfl | rfl <;> simp)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Positive Test 6: Direct Raw-Asm Escape Hatch (`rawAsmBumpCell0` directly refines `spec`
    without `GraphIR`, `RustBorrow`, or QTT internally, and composes into `progCrossGameCaller`!). -/
def rawAsmBumpCell0 (m : Mem) : Mem :=
  fun a => if a = 0 then m 0 + 1 else m a

theorem rawAsmBumpCell0_refines_spec : AsmRefinesSpec rawAsmBumpCell0 progSepLogicValid.spec := by
  refine ⟨?_, ?_, ?_⟩
  · intro m a hne
    simp only [rawAsmBumpCell0]
    split
    · rename_i ha0; subst ha0
      exfalso; apply hne
      decide
    · rfl
  · intro a ha; exact ha
  · intro a ha
    have hEq : progSepLogicValid.spec.inputs = progSepLogicValid.spec.outputs := rfl
    rw [hEq, ha]; decide

theorem test_pos_raw_asm_composes_e2e :
    let baseEnv : CalleeEnv := fun _ m => m
    let linked := linkCallee baseEnv 7 rawAsmBumpCell0
    MemSafe progCrossGameCaller ∧
    RefinesSpec (fun m => runErased linked m progCrossGameCaller) progCrossGameCaller.spec := by
  have h := raw_asm_refines_spec_composes
    checkRustBorrow checkRustBorrow_sound
    progCrossGameCaller 7 progSepLogicValid.spec rawAsmBumpCell0 (fun _ m => m)
    test_pos_cross_game_caller_valid
    rawAsmBumpCell0_refines_spec
    (by intro n hn _; simp [progCrossGameCaller] at hn; rcases hn with rfl | rfl | rfl | rfl <;> simp)
    (by intro n hn _; simp [progCrossGameCaller] at hn; rcases hn with rfl | rfl | rfl | rfl <;> simp)
  exact ⟨h.2.1, h.2.2.1⟩

/-! #### Negative Tests (Soundness Rejection Witnesses, All Verified by `decide`) -/

/-- Negative Test 1: Aliased `&mut` (two simultaneous mutable borrows of the same owner). -/
def progBadAliasedMut : GraphIR where
  spec   := { inputs := [], outputs := [], localLo := 0, localHi := 8 }
  params := []
  nodes  :=
    [ ⟨0, .One, .Alloc 1 0 4 0 0 .One⟩
    , ⟨1, .One, .BorrowMut 1 2⟩
    , ⟨2, .One, .BorrowMut 1 3⟩  -- ILLEGAL: aliased &mut!
    ]

theorem test_neg_aliased_mut_rust : checkRustBorrow progBadAliasedMut = false := by decide
theorem test_neg_aliased_mut_qtt  : checkQtt progBadAliasedMut = false := by decide

/-- Negative Test 2: Simultaneous `&T` shared borrow and `&mut T` exclusive borrow. -/
def progBadSharedAndMut : GraphIR where
  spec   := { inputs := [], outputs := [], localLo := 0, localHi := 8 }
  params := []
  nodes  :=
    [ ⟨0, .One, .Alloc 1 0 4 0 0 .One⟩
    , ⟨1, .One, .BorrowShared 1 2⟩
    , ⟨2, .One, .BorrowMut 1 3⟩  -- ILLEGAL: &mut while &T active!
    ]

theorem test_neg_shared_and_mut_rust : checkRustBorrow progBadSharedAndMut = false := by decide
theorem test_neg_shared_and_mut_qtt  : checkQtt progBadSharedAndMut = false := by decide

/-- Negative Test 3: Double-move of a `Qty.One` linear handle. -/
def progBadDoubleMove : GraphIR where
  spec   := { inputs := [], outputs := [], localLo := 0, localHi := 8 }
  params := []
  nodes  :=
    [ ⟨0, .One, .Alloc 1 0 4 0 0 .One⟩
    , ⟨1, .One, .Move 1 2⟩
    , ⟨2, .One, .Move 1 3⟩       -- ILLEGAL: double-move of Qty.One!
    ]

theorem test_neg_double_move_qtt  : checkQtt progBadDoubleMove = false := by decide
theorem test_neg_double_move_rust : checkRustBorrow progBadDoubleMove = false := by decide

/-- Negative Test 4: Use-after-region-exit (writing a handle after its region exited). -/
def progBadUseAfterRegionExit : GraphIR where
  spec   := { inputs := [], outputs := [], localLo := 0, localHi := 8 }
  params := []
  nodes  :=
    [ ⟨0, .One, .RegionEnter 1⟩
    , ⟨1, .One, .Alloc 1 0 4 0 1 .One⟩
    , ⟨2, .One, .RegionExit 1⟩
    , ⟨3, .One, .Write 1 0 42⟩   -- ILLEGAL: use-after-region-exit!
    ]

theorem test_neg_use_after_region_exit_region : checkRegionGame progBadUseAfterRegionExit = false := by decide
theorem test_neg_use_after_region_exit_qtt    : checkQtt progBadUseAfterRegionExit = false := by decide

/-- Negative Test 5: Overlapping `P * Q` frame (`[0, 6)` overlaps `[4, 8)` on `[4, 6)`!). -/
def progBadOverlappingFrame : GraphIR where
  spec   := { inputs := [], outputs := [], localLo := 0, localHi := 8 }
  params := []
  nodes  :=
    [ ⟨0, .One, .Alloc 1 0 8 0 0 .One⟩
    , ⟨1, .One, .SplitFrame 1 2 3 0 6 4 8⟩  -- ILLEGAL: overlapping P * Q frame!
    ]

theorem test_neg_overlapping_frame_seplogic : checkSepLogicGame progBadOverlappingFrame = false := by decide
theorem test_neg_overlapping_frame_qtt      : checkQtt progBadOverlappingFrame = false := by decide

/-- Negative Test 6: Writing through a `&T` shared borrow. -/
def progBadWriteShared : GraphIR where
  spec   := { inputs := [], outputs := [], localLo := 0, localHi := 8 }
  params := []
  nodes  :=
    [ ⟨0, .One, .Alloc 1 0 4 0 0 .One⟩
    , ⟨1, .One, .BorrowShared 1 2⟩
    , ⟨2, .One, .Write 2 0 99⟩   -- ILLEGAL: write through &T!
    ]

theorem test_neg_write_shared_rust : checkRustBorrow progBadWriteShared = false := by decide
theorem test_neg_write_shared_qtt  : checkQtt progBadWriteShared = false := by decide

end BlazeVerifiedBootstrap.QttReflection
