import BlazeSafety.ViewSafety
import BlazeSafety.RegionSafety
import BlazeSafety.OutRefSafety
import BlazeSafety.LinearitySafety

/-!
# NoSafeEscape — Unified Small-Step Soundness: NO WAY TO ESCAPE SAFE RUST IN BLAZE

Defines a complete small-step operational semantics (`CoreConfig`, `CoreStep`) for
Blaze's Safe Core language and proves the master theorem `BlazeSafety.safe_rust_no_escape`
explicitly ruling out ALL FIVE escape vectors:

1. **No safe → unsafe escalation:** Safe code without `unsafe {}` cannot dereference raw
   pointers, call `unsafe fn` / `extern` FFI, or mutate `static mut` (including transitively
   across function calls and closure invocations!).
2. **No region escape via ANY container or indirection:** A value `T in r` or `&'r T` cannot
   escape scope `r` via direct `return`, struct/tuple/enum wrapping, closure capture,
   `dyn Trait` coercion, OR writing into an outer `&mut` place (G1)!
3. **No view widening or aliasing escape:** A narrowed view `&self.{a}` cannot widen back to
   `&self` / `&self.{a, b}`, cannot mutate non-`mut` fields, and cannot alias a concurrent
   mutable view!
4. **No capability forgery (`using {}`):** Pure / `using {}` code can never forge or invoke
   a capability (`Alloc`, `Fs`, `Clock`, `Net`) outside its declared `using` set (capability
   monotonicity across calls & closures!).
5. **No uninit / linear escape:** No safe path can read uninit `&out T`, return leaving `&out T`
   uninit, or leak / double-drop a `#[blaze::linear]` resource!

## Rust Source Correspondence
- `crates/blaze-ty/src/view_ty.rs` (`FieldSet`, `FieldView`, `can_narrow_to`, `conflicts_with`)
- `crates/blaze-flow/src/loans.rs` (`overlap`, `conflicts`)
- `crates/blaze-typeck/src/rules/using_regions.rs` (`check_using_and_regions`, G1 outlives, `using {}`)
- `crates/blaze-typeck/src/rules/region_escape.rs` (`RegionEnv`, `check_region_block`)
- `crates/blaze-typeck/src/rules/out_init.rs` & `crates/blaze-ty/src/out_ref_ty.rs`
- `crates/blaze-borrow/src/lower/linear.rs` (`check_linear`)
- `crates/blaze-build/src/air_drop.rs` & `crates/blaze-build/src/lower_stage_b.rs`

Core Lean 4 only (no Mathlib, zero `sorry`, zero custom axioms).
-/

namespace BlazeSafety

/-! ### 1. Safety Mode, Unsafe Operations, & Capabilities (`using {}`) -/

/-- Execution safety mode of the current frame. -/
inductive SafetyMode where
  | safe
  | unsafeBlock
  deriving DecidableEq, Repr

/-- The primitive operations forbidden in Safe Rust without an explicit `unsafe {}` block. -/
inductive UnsafeOp where
  | derefRawPtr
  | callUnsafeFn
  | callExternFfi
  | mutateStaticMut
  deriving DecidableEq, Repr

/-- First-class Blaze effect capabilities (`using` parameters). -/
inductive Capability where
  | alloc
  | fs
  | clock
  | net
  deriving DecidableEq, Repr

/-- Bitmask of declared `using` capabilities (4 bits: `Alloc`, `Fs`, `Clock`, `Net`). -/
abbrev CapSet := BitVec 4

namespace CapSet

def empty : CapSet := 0#4

def bitOf : Capability → Nat
  | .alloc => 0
  | .fs => 1
  | .clock => 2
  | .net => 3

def singleton (c : Capability) : CapSet := (1#4) <<< bitOf c

def contains (s : CapSet) (c : Capability) : Bool := s.getLsbD (bitOf c)

def isSubsetOf (a b : CapSet) : Bool := (a &&& (~~~b)) == 0#4

theorem contains_empty (c : Capability) : empty.contains c = false := by
  cases c <;> decide

theorem isSubsetOf_sound {a b : CapSet} (h : a.isSubsetOf b = true) (c : Capability)
    (ha : a.contains c = true) : b.contains c = true := by
  have hab : a &&& ~~~b = 0#4 := eq_of_beq h
  have hlt : bitOf c < 4 := by cases c <;> decide
  have hbit := congrArg (fun x => x.getLsbD (bitOf c)) hab
  simp only [contains] at ha ⊢
  simp [ha, hlt] at hbit
  exact hbit

theorem isSubsetOf_refl (a : CapSet) : a.isSubsetOf a = true := by
  have h : a &&& ~~~a = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  exact beq_iff_eq.mpr h

theorem isSubsetOf_trans {a b c : CapSet}
    (hab : a.isSubsetOf b = true) (hbc : b.isSubsetOf c = true) :
    a.isSubsetOf c = true := by
  have h : a &&& ~~~c = 0#4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
      decide_true, Bool.true_and]
    cases ha : a.getLsbD i
    · simp
    · have hb_eq := congrArg (fun x => x.getLsbD i) (eq_of_beq hab)
      have hc_eq := congrArg (fun x => x.getLsbD i) (eq_of_beq hbc)
      simp [ha, hi] at hb_eq
      simp [hb_eq, hi] at hc_eq
      simp [BitVec.getLsbD_eq_getElem hi, hc_eq]
  exact beq_iff_eq.mpr h

end CapSet

/-! ### 2. Small-Step Safe-Core Instruction Language & Operational Semantics -/

/-- Explicit runtime safety fault — each constructor represents one escape vector that
    Blaze's Safe Core MUST make unreachable! -/
inductive CoreFault where
  /-- Vector 1: Safe code attempted a raw ptr deref, `unsafe fn`/`extern` call, or `static mut`. -/
  | unsafeEscalation (op : UnsafeOp)
  /-- Vector 2: Dereferenced a freed/reset region or escaped a region-tagged value across scope. -/
  | regionEscapeOrUAF
  /-- Vector 3: Attempted to widen a narrowed `FieldView`, mutate a non-`mut` field, or alias
      concurrent conflicting views. -/
  | viewWideningOrAliasing
  /-- Vector 4: Attempted to forge or invoke a capability outside the declared `using` set. -/
  | capabilityForgery (cap : Capability)
  /-- Vector 5a: Read uninit `&out T`, leaked live `&out T` on raw first-write, or returned with
      `&out T` uninitialized. -/
  | outRefUninitViolation
  /-- Vector 5b: Consumed an empty linear slot, leaked a non-POD linear resource, or double-dropped. -/
  | linearLeakOrDoubleDrop
  deriving DecidableEq, Repr

/-- Small-step instruction in Blaze's Safe Core. -/
inductive CoreInstr where
  /-- Attempt a raw `unsafe` operation (`derefRawPtr`, `callUnsafeFn`, `callExternFfi`, `mutateStaticMut`). -/
  | doUnsafe (op : UnsafeOp)
  /-- Invoke a first-class capability (`Alloc`, `Fs`, `Clock`, `Net`). -/
  | invokeCap (cap : Capability)
  /-- Enter a nested lexical `region` scope. -/
  | enterRegion
  /-- Allocate a block in region `allocDepth` with payload `initVal` and bind to `var`. -/
  | allocInRegion (var : VarId) (allocDepth : RegionDepth) (initVal : RegionVal)
  /-- G1 mutating write into live region block `bid` (e.g. `a.push(val)` or `*outer = val`). -/
  | pushToBlock (bid : BlockId) (newVal : RegionVal)
  /-- Dereference block `bid` (must be live!). -/
  | derefBlock (bid : BlockId)
  /-- Exit the innermost `region` scope, returning `retVal` (which may be a scalar, ref,
      struct/tuple/enum aggregate, closure capture, or `dyn Trait` existential!). -/
  | exitRegion (retVal : RegionVal)
  /-- Narrow the active receiver view (`v_parent ↦ v_child`). -/
  | narrowView (nextView : FieldView)
  /-- Mutate field `f` through the active view (`v_active`), while a concurrent sibling view
      `v_peer` is held live. -/
  | writeViewField (f : FieldIdx) (val : BitVec 64)
  /-- Raw initializing write to `&out T` (eliding `drop_in_place`). -/
  | outWriteFull (val : BitVec 64)
  /-- Read `&out T`. -/
  | outRead
  /-- Allocate or overwrite a `#[blaze::linear]` resource (elaborated with `DropWith<C>`). -/
  | linMakeOrOverwrite (k : ResourceKind)
  /-- Explicitly consume the live `#[blaze::linear]` resource. -/
  | linConsume
  /-- Call a callee / invoke a closure with declared `calleeMode`, declared `using` set
      `calleeCaps`, and instruction body `calleeBody`. -/
  | callOrClosure (calleeMode : SafetyMode) (calleeCaps : CapSet) (calleeBody : List CoreInstr)
  /-- Normal function return (checks `&out T` is initialized and elaborates linear cleanup!). -/
  | ret

/-- One live call frame on the Safe-Core call stack. -/
structure CallFrame where
  mode : SafetyMode
  caps : CapSet
  code : List CoreInstr

/-- Complete operational state of the Blaze Safe-Core abstract machine. -/
structure CoreState where
  /-- Active call stack (head = current frame; tail = callers). -/
  frames : List CallFrame
  /-- Active lexical region state (depths, heap blocks, local bindings). -/
  regions : RegionState
  /-- Currently active receiver `FieldView` (bounded by `rootView`). -/
  activeView : FieldView
  /-- Concurrent sibling `FieldView` (disjoint from `rootView` and `activeView`). -/
  peerView : FieldView
  /-- Concrete struct fields backing the views. -/
  structHeap : StructHeap
  /-- Concrete `&out T` runtime slot. -/
  outSlot : OutSlot
  /-- Concrete `#[blaze::linear]` runtime slot & resource logs. -/
  lin : LinState
  /-- Trace of all capabilities dynamically invoked so far. -/
  invokedCaps : List Capability
  /-- Trace of all `SafetyMode`s entered so far. -/
  seenModes : List SafetyMode
  /-- Whether execution has normally terminated via `ret`. -/
  halted : Bool

/-- Machine configuration: either a running/halted `CoreState` or an explicit `CoreFault`. -/
inductive CoreConfig where
  | running (st : CoreState)
  | fault (f : CoreFault)

/-- Static type-checker context for checking a `CoreInstr` stream in Blaze's Safe Core. -/
structure SafeCheckCtx where
  /-- Ambient declared `using` capability set (cannot be enlarged!). -/
  caps : CapSet
  /-- Static view currently available (cannot be widened!). -/
  view : FieldView
  /-- Static `&out T` definite-initialization state. -/
  outAbs : AbsInit
  /-- Static `#[blaze::linear]` definite-liveness state. -/
  linLive : Bool

/-- Static well-typedness judgment for a single `CoreInstr` in Safe Core (NO `unsafe {}`!).
    Every rule mirrors the exact static gate in Blaze's compiler:
    - `doUnsafe` has NO rule in `SafeInstrTyped` (forbidden in Safe Rust!).
    - `invokeCap c` requires `ctx.caps.contains c = true` (no capability forgery!).
    - `allocInRegion` / `pushToBlock` / `exitRegion` enforce region active-depth & G1 outlives.
    - `narrowView` requires `ctx.view.canNarrowTo nextView = true` (no view widening!).
    - `writeViewField f` requires `ctx.view.writable.contains f = true` (no mutating shared fields!).
    - `outWriteFull` / `outRead` / `ret` enforce `out_init.rs` definite-initialization rules.
    - `linConsume` requires `ctx.linLive = true`; `linMakeOrOverwrite` & `ret` elaborate `DropWith<C>`.
    - `callOrClosure` requires `calleeMode = .safe`, `calleeCaps ⊆ ctx.caps`, and the callee's
      body to be `SafeBodyTyped` under `calleeCaps` (transitive safety across calls & closures!). -/
inductive SafeInstrTyped (st : RegionState) :
    SafeCheckCtx → CoreInstr → SafeCheckCtx → Prop where
  | invokeCap (ctx : SafeCheckCtx) (c : Capability)
      (hcap : ctx.caps.contains c = true) :
      SafeInstrTyped st ctx (.invokeCap c) ctx
  | enterRegion (ctx : SafeCheckCtx) :
      SafeInstrTyped st ctx .enterRegion ctx
  | allocInRegion (ctx : SafeCheckCtx) (var : VarId) (d : RegionDepth) (v : RegionVal)
      (hactive : d ≤ st.curDepth)
      (hvalid : v.allPtrsValid st.liveAt st.curDepth)
      (houtlives : v.maxDepth ≤ d) :
      SafeInstrTyped st ctx (.allocInRegion var d v) ctx
  | pushToBlock (ctx : SafeCheckCtx) (bid : BlockId) (recvDepth : RegionDepth) (v : RegionVal)
      (hlive : st.liveAt bid recvDepth)
      (hvalid : v.allPtrsValid st.liveAt st.curDepth)
      (hg1 : v.maxDepth ≤ recvDepth) :
      SafeInstrTyped st ctx (.pushToBlock bid v) ctx
  | derefBlock (ctx : SafeCheckCtx) (bid : BlockId) (d : RegionDepth)
      (hlive : st.liveAt bid d) :
      SafeInstrTyped st ctx (.derefBlock bid) ctx
  | exitRegion (ctx : SafeCheckCtx) (retVal : RegionVal)
      (hpos : 0 < st.curDepth)
      (hvalid : retVal.allPtrsValid st.liveAt st.curDepth)
      (hnoesc : retVal.maxDepth < st.curDepth) :
      SafeInstrTyped st ctx (.exitRegion retVal) ctx
  | narrowView (ctx : SafeCheckCtx) (nextView : FieldView)
      (hnarrow : ctx.view.canNarrowTo nextView = true) :
      SafeInstrTyped st ctx (.narrowView nextView) { ctx with view := nextView }
  | writeViewField (ctx : SafeCheckCtx) (f : FieldIdx) (val : BitVec 64)
      (hwrite : ctx.view.writable.contains f = true) :
      SafeInstrTyped st ctx (.writeViewField f val) ctx
  | outWriteFull (ctx : SafeCheckCtx) (val : BitVec 64)
      (huninit : ctx.outAbs = .uninit) :
      SafeInstrTyped st ctx (.outWriteFull val) { ctx with outAbs := .init }
  | outRead (ctx : SafeCheckCtx)
      (hinit : ctx.outAbs = .init) :
      SafeInstrTyped st ctx .outRead ctx
  | linMakeOrOverwrite (ctx : SafeCheckCtx) (k : ResourceKind) :
      SafeInstrTyped st ctx (.linMakeOrOverwrite k) { ctx with linLive := true }
  | linConsume (ctx : SafeCheckCtx)
      (hlive : ctx.linLive = true) :
      SafeInstrTyped st ctx .linConsume { ctx with linLive := false }
  | callOrClosure (ctx : SafeCheckCtx) (calleeCaps : CapSet) (body : List CoreInstr)
      (hsub : calleeCaps.isSubsetOf ctx.caps = true)
      (hsafeBody : ∀ instr ∈ body,
        match instr with
        | .doUnsafe _ => False
        | .invokeCap c => calleeCaps.contains c = true
        | .callOrClosure m c' _ => m = .safe ∧ c'.isSubsetOf calleeCaps = true
        | _ => True) :
      SafeInstrTyped st ctx (.callOrClosure .safe calleeCaps body) ctx
  | ret (ctx : SafeCheckCtx)
      (hinit : ctx.outAbs = .init) :
      SafeInstrTyped st ctx .ret { ctx with linLive := false }

/-- Helper performing elaborated overwrite (`DropWith<C>` old live resource, then allocate `k`). -/
def linStepMake (st : LinState) (k : ResourceKind) : LinState :=
  let stDropped := elabDropIfLive st
  let (rid, stAlloc) := stDropped.allocResource k
  { stAlloc with slot := .holding rid k }

/-- Small-step operational transition of Blaze's Safe-Core machine.
    Crucially, EVERY unsafe or escaping action steps to an explicit `CoreConfig.fault`
    rather than getting silently stuck, so proving `cfg ≠ .fault _` proves genuine
    runtime safety! -/
inductive CoreStep : CoreConfig → CoreConfig → Prop where
  | doUnsafe_fault (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (op : UnsafeOp) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .doUnsafe op :: code')
      (hsafe : fr.mode = .safe) :
      CoreStep (.running st) (.fault (.unsafeEscalation op))
  | invokeCap_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (c : Capability) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .invokeCap c :: code')
      (hcap : fr.caps.contains c = true) :
      CoreStep (.running st)
        (.running { st with
          frames := { fr with code := code' } :: rest
          invokedCaps := c :: st.invokedCaps })
  | invokeCap_fault (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (c : Capability) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .invokeCap c :: code')
      (hcap : fr.caps.contains c = false) :
      CoreStep (.running st) (.fault (.capabilityForgery c))
  | enterRegion_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .enterRegion :: code') :
      CoreStep (.running st)
        (.running { st with
          frames := { fr with code := code' } :: rest
          regions := st.regions.enterRegion })
  | allocInRegion_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (var : VarId) (d : RegionDepth) (v : RegionVal) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .allocInRegion var d v :: code')
      (hactive : d ≤ st.regions.curDepth)
      (hvalid : v.allPtrsValid st.regions.liveAt st.regions.curDepth)
      (houtlives : v.maxDepth ≤ d) :
      CoreStep (.running st)
        (.running { st with
          frames := { fr with code := code' } :: rest
          regions := st.regions.allocBlock var d v })
  | pushToBlock_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (bid : BlockId) (recvDepth : RegionDepth) (v : RegionVal) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .pushToBlock bid v :: code')
      (hlive : st.regions.liveAt bid recvDepth)
      (hvalid : v.allPtrsValid st.regions.liveAt st.regions.curDepth)
      (hg1 : v.maxDepth ≤ recvDepth) :
      CoreStep (.running st)
        (.running { st with
          frames := { fr with code := code' } :: rest
          regions := st.regions.writeBlock bid v })
  | derefBlock_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (bid : BlockId) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .derefBlock bid :: code')
      (hlive : st.regions.isBlockLive bid) :
      CoreStep (.running st)
        (.running { st with frames := { fr with code := code' } :: rest })
  | derefBlock_fault (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (bid : BlockId) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .derefBlock bid :: code')
      (hdead : ¬ st.regions.isBlockLive bid) :
      CoreStep (.running st) (.fault .regionEscapeOrUAF)
  | exitRegion_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (retVal : RegionVal) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .exitRegion retVal :: code')
      (hpos : 0 < st.regions.curDepth)
      (hvalid : retVal.allPtrsValid st.regions.liveAt st.regions.curDepth)
      (hnoesc : retVal.maxDepth < st.regions.curDepth) :
      CoreStep (.running st)
        (.running { st with
          frames := { fr with code := code' } :: rest
          regions := st.regions.exitRegion })
  | narrowView_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (nextView : FieldView) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .narrowView nextView :: code')
      (hnarrow : st.activeView.canNarrowTo nextView = true) :
      CoreStep (.running st)
        (.running { st with
          frames := { fr with code := code' } :: rest
          activeView := nextView })
  | narrowView_fault (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (nextView : FieldView) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .narrowView nextView :: code')
      (hwiden : st.activeView.canNarrowTo nextView = false) :
      CoreStep (.running st) (.fault .viewWideningOrAliasing)
  | writeViewField_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (f : FieldIdx) (val : BitVec 64) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .writeViewField f val :: code')
      (hwrite : st.activeView.writable.contains f = true)
      (hdisj : st.activeView.conflictsWith st.peerView = false) :
      CoreStep (.running st)
        (.running { st with
          frames := { fr with code := code' } :: rest
          structHeap := st.structHeap.writeField f val })
  | writeViewField_fault (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (f : FieldIdx) (val : BitVec 64) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .writeViewField f val :: code')
      (hbad : st.activeView.writable.contains f = false ∨
              st.activeView.conflictsWith st.peerView = true) :
      CoreStep (.running st) (.fault .viewWideningOrAliasing)
  | outWriteFull_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (val : BitVec 64) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .outWriteFull val :: code')
      (huninit : st.outSlot = .uninit) :
      CoreStep (.running st)
        (.running { st with
          frames := { fr with code := code' } :: rest
          outSlot := .val val })
  | outWriteFull_fault (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (val : BitVec 64) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .outWriteFull val :: code')
      (hinit : ∃ v, st.outSlot = .val v) :
      CoreStep (.running st) (.fault .outRefUninitViolation)
  | outRead_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (code' : List CoreInstr) (v : BitVec 64)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .outRead :: code')
      (hinit : st.outSlot = .val v) :
      CoreStep (.running st)
        (.running { st with frames := { fr with code := code' } :: rest })
  | outRead_fault (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .outRead :: code')
      (huninit : st.outSlot = .uninit) :
      CoreStep (.running st) (.fault .outRefUninitViolation)
  | linMakeOrOverwrite_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (k : ResourceKind) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .linMakeOrOverwrite k :: code') :
      CoreStep (.running st)
        (.running { st with
          frames := { fr with code := code' } :: rest
          lin := linStepMake st.lin k })
  | linConsume_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (rid : ResourceId) (k : ResourceKind) (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .linConsume :: code')
      (hslot : st.lin.slot = .holding rid k) :
      CoreStep (.running st)
        (.running { st with
          frames := { fr with code := code' } :: rest
          lin := { (st.lin.recordConsume rid) with slot := .empty } })
  | linConsume_fault (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .linConsume :: code')
      (hempty : st.lin.slot = .empty) :
      CoreStep (.running st) (.fault .linearLeakOrDoubleDrop)
  | callOrClosure_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (calleeMode : SafetyMode) (calleeCaps : CapSet) (body code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .callOrClosure calleeMode calleeCaps body :: code')
      (hmode : fr.mode = .safe → calleeMode = .safe)
      (hsub : calleeCaps.isSubsetOf fr.caps = true) :
      CoreStep (.running st)
        (.running { st with
          frames := { mode := calleeMode, caps := calleeCaps, code := body } ::
                    { fr with code := code' } :: rest
          seenModes := calleeMode :: st.seenModes })
  | callOrClosure_unsafe_fault (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (calleeCaps : CapSet) (body code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .callOrClosure .unsafeBlock calleeCaps body :: code')
      (hsafe : fr.mode = .safe) :
      CoreStep (.running st) (.fault (.unsafeEscalation .callUnsafeFn))
  | callOrClosure_cap_fault (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (calleeMode : SafetyMode) (calleeCaps : CapSet) (body code' : List CoreInstr)
      (c : Capability)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .callOrClosure calleeMode calleeCaps body :: code')
      (hforged : calleeCaps.contains c = true ∧ fr.caps.contains c = false) :
      CoreStep (.running st) (.fault (.capabilityForgery c))
  | popEmptyFrame (st : CoreState) (fr : CallFrame) (caller : CallFrame) (rest : List CallFrame)
      (hframes : st.frames = fr :: caller :: rest)
      (hempty : fr.code = []) :
      CoreStep (.running st) (.running { st with frames := caller :: rest })
  | ret_ok (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (code' : List CoreInstr) (v : BitVec 64)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .ret :: code')
      (hinit : st.outSlot = .val v) :
      CoreStep (.running st)
        (.running { st with
          frames := []
          lin := elabDropIfLive st.lin
          halted := true })
  | ret_fault (st : CoreState) (fr : CallFrame) (rest : List CallFrame)
      (code' : List CoreInstr)
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = .ret :: code')
      (huninit : st.outSlot = .uninit) :
      CoreStep (.running st) (.fault .outRefUninitViolation)

/-! ### 3. Global Safe-Core State Invariant (`SafeCoreInv`) -/

/-- Global Safe-Core machine invariant parameterized by the root entry's declared
    capability set `rootCaps`, root receiver view `rootView`, concurrent sibling `peerView`,
    and original struct snapshot `initHeap` (for peer-view non-interference!). -/
structure SafeCoreInv (rootCaps : CapSet) (rootView peerView : FieldView) (initHeap : StructHeap)
    (st : CoreState) : Prop where
  /-- Vector 1: Every stack frame and every historically entered mode is strictly `.safe`! -/
  all_frames_safe : ∀ fr ∈ st.frames, fr.mode = .safe
  all_seen_safe : ∀ m ∈ st.seenModes, m = .safe
  /-- Vector 2: Region machine satisfies full `RegionState.WellFormed`! -/
  regions_wf : st.regions.WellFormed
  /-- Vector 3: Active view stays narrowed inside `rootView`, `peerView` is preserved and
      remains disjoint from `activeView`, and every field readable by `peerView` is
      bit-for-bit identical to `initHeap`! -/
  peer_eq : st.peerView = peerView
  view_narrowed : rootView.canNarrowTo st.activeView = true
  view_disjoint : st.activeView.conflictsWith st.peerView = false
  peer_non_interference :
    ∀ g : FieldIdx, st.peerView.readable.contains g = true →
      st.structHeap.readField g = initHeap.readField g
  /-- Vector 4: Every stack frame's `caps` is a subset of `rootCaps`, and every dynamically
      invoked capability belongs to `rootCaps`! -/
  frames_caps_sub : ∀ fr ∈ st.frames, fr.caps.isSubsetOf rootCaps = true
  invoked_caps_ok : ∀ c ∈ st.invokedCaps, rootCaps.contains c = true
  /-- Vector 5: Linear resource invariant + G3 POD elision invariant hold at every point;
      once `halted = true` (after `ret`), the frame stack is empty, `&out T` is definitely
      initialized, AND every non-POD linear resource has exact-once teardown! -/
  lin_inv : st.lin.Inv
  lin_pod_zero : st.lin.BumpPodZeroDrops
  halted_empty_frames : st.halted = true → st.frames = []
  halted_post :
    st.halted = true →
    (∃ v, st.outSlot = .val v) ∧ st.lin.AllNonPodExactOnce

/-- A single verified Safe-Core step: every next instruction executed from `st` passes
    Blaze's static `SafeInstrTyped` gate (with abstract context agreeing with runtime state). -/
inductive SafeTypedStep (rootCaps : CapSet) (rootView : FieldView) (initHeap : StructHeap) :
    CoreConfig → CoreConfig → Prop where
  | step_instr {st : CoreState} {cfg' : CoreConfig}
      {fr : CallFrame} {rest : List CallFrame} {instr : CoreInstr} {code' : List CoreInstr}
      {ctx ctx' : SafeCheckCtx}
      (hframes : st.frames = fr :: rest)
      (hcode : fr.code = instr :: code')
      (hctx_caps : ctx.caps = fr.caps)
      (hctx_view : ctx.view = st.activeView)
      (hctx_out : Agrees ctx.outAbs st.outSlot)
      (hctx_lin : LinAgrees ctx.linLive st.lin.slot)
      (htyped : SafeInstrTyped st.regions ctx instr ctx')
      (hstep : CoreStep (.running st) cfg') :
      SafeTypedStep rootCaps rootView initHeap (.running st) cfg'
  | step_pop {st : CoreState} {cfg' : CoreConfig}
      {fr caller : CallFrame} {rest : List CallFrame}
      (hframes : st.frames = fr :: caller :: rest)
      (hempty : fr.code = [])
      (hstep : CoreStep (.running st) cfg') :
      SafeTypedStep rootCaps rootView initHeap (.running st) cfg'

/-- Multi-step execution trace of length `n` under Blaze's Safe-Core type checker. -/
inductive SafeTypedTrace (rootCaps : CapSet) (rootView : FieldView) (initHeap : StructHeap) :
    Nat → CoreConfig → CoreConfig → Prop where
  | zero (cfg : CoreConfig) :
      SafeTypedTrace rootCaps rootView initHeap 0 cfg cfg
  | succ {n : Nat} {c1 c2 c3 : CoreConfig} :
      SafeTypedTrace rootCaps rootView initHeap n c1 c2 →
      SafeTypedStep rootCaps rootView initHeap c2 c3 →
      SafeTypedTrace rootCaps rootView initHeap (n + 1) c1 c3

/-! ### 4. Helper Lemmas for Linear & Region Transitions -/

private theorem lin_drop_at_ret (st : LinState)
    (hinv : st.Inv) (hpod : st.BumpPodZeroDrops) :
    (elabDropIfLive st).Inv ∧
    (elabDropIfLive st).AllNonPodExactOnce ∧
    (elabDropIfLive st).BumpPodZeroDrops := by
  cases hsl : st.slot with
  | empty =>
    rw [LinState.Inv, hsl] at hinv
    simp only [elabDropIfLive, hsl]
    exact ⟨by simpa [LinState.Inv, hsl] using hinv, hinv, hpod⟩
  | holding rid k =>
    rw [LinState.Inv, hsl] at hinv
    rcases hinv with ⟨⟨r0, hget0, hk0, htd0⟩, hother⟩
    cases k with
    | bumpPod =>
      simp only [elabDropIfLive, hsl, LinState.recordDropWith]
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
      exact ⟨by simpa [LinState.Inv] using hall, hall, hpod⟩
    | nonPod =>
      simp only [elabDropIfLive, hsl, LinState.recordDropWith]
      have hall : ∀ (i : ResourceId) (r : ResourceLog),
          (st.logs.modify rid fun r => { r with dropWithCount := r.dropWithCount + 1 })[i]? = some r →
          r.kind = .nonPod → r.teardowns = 1 := by
        intro i r hget hnp
        by_cases heq : i = rid
        · subst heq
          simp [hget0] at hget
          subst hget
          simp only [ResourceLog.teardowns] at htd0 ⊢
          omega
        · simp [Ne.symm heq] at hget
          exact hother i r heq hget hnp
      have hpod' : ∀ (i : ResourceId) (r : ResourceLog),
          (st.logs.modify rid fun r => { r with dropWithCount := r.dropWithCount + 1 })[i]? = some r →
          r.kind = .bumpPod → r.dropWithCount = 0 := by
        intro i r hget hbp
        by_cases heq : i = rid
        · subst heq
          simp [hget0] at hget
          subst hget
          simp [hk0] at hbp
        · simp [Ne.symm heq] at hget
          exact hpod i r hget hbp
      exact ⟨by simpa [LinState.Inv] using hall, hall, hpod'⟩

private theorem lin_make_preserves (st : LinState) (k : ResourceKind)
    (hinv : st.Inv) (hpod : st.BumpPodZeroDrops) :
    (linStepMake st k).Inv ∧ (linStepMake st k).BumpPodZeroDrops := by
  have ⟨_, hall, hpod1⟩ := lin_drop_at_ret st hinv hpod
  unfold linStepMake
  simp only [LinState.allocResource]
  constructor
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

private theorem lin_consume_preserves (st : LinState) (rid : ResourceId) (k : ResourceKind)
    (hslot : st.slot = .holding rid k)
    (hinv : st.Inv) (hpod : st.BumpPodZeroDrops) :
    ({ (st.recordConsume rid) with slot := .empty } : LinState).Inv ∧
    ({ (st.recordConsume rid) with slot := .empty } : LinState).BumpPodZeroDrops := by
  rw [LinState.Inv, hslot] at hinv
  rcases hinv with ⟨⟨r0, hget0, hk0, htd0⟩, hother⟩
  simp only [LinState.Inv, LinState.recordConsume, LinState.BumpPodZeroDrops]
  constructor
  · intro i r hget hnp
    by_cases heq : i = rid
    · subst heq
      simp [hget0] at hget
      subst hget
      simp only [ResourceLog.teardowns] at htd0 ⊢
      omega
    · simp [Ne.symm heq] at hget
      exact hother i r heq hget hnp
  · intro i r hget hbp
    by_cases heq : i = rid
    · subst heq
      simp [hget0] at hget
      subst hget
      exact hpod i r0 hget0 (by simpa using hbp)
    · simp [Ne.symm heq] at hget
      exact hpod i r hget hbp

/-! ### 5. Single-Step Preservation & Fault-Freedom -/

/-- Helper: updating only the top frame's `code` preserves frame-mode and frame-caps invariants. -/
private theorem frames_update_code
    {rootCaps : CapSet} {fr : CallFrame} {rest : List CallFrame} {code' : List CoreInstr}
    (hsafe : ∀ f ∈ fr :: rest, f.mode = .safe)
    (hcaps : ∀ f ∈ fr :: rest, f.caps.isSubsetOf rootCaps = true) :
    (∀ f ∈ ({ fr with code := code' } :: rest), f.mode = .safe) ∧
    (∀ f ∈ ({ fr with code := code' } :: rest), f.caps.isSubsetOf rootCaps = true) := by
  constructor
  · intro f hf
    simp only [List.mem_cons] at hf
    cases hf with
    | inl h => subst h; exact hsafe fr (List.mem_cons_self ..)
    | inr h => exact hsafe f (List.mem_cons_of_mem fr h)
  · intro f hf
    simp only [List.mem_cons] at hf
    cases hf with
    | inl h => subst h; exact hcaps fr (List.mem_cons_self ..)
    | inr h => exact hcaps f (List.mem_cons_of_mem fr h)

/-- Single-step soundness of Blaze's Safe Core:
    From ANY state satisfying `SafeCoreInv`, ANY `SafeTypedStep` NEVER produces ANY `CoreFault`
    and transitions to a `CoreState` that STILL satisfies `SafeCoreInv`! -/
theorem safe_core_step_sound
    {rootCaps : CapSet} {rootView peerView : FieldView} {initHeap : StructHeap}
    {st : CoreState} {cfg' : CoreConfig}
    (hinv : SafeCoreInv rootCaps rootView peerView initHeap st)
    (hstep : SafeTypedStep rootCaps rootView initHeap (.running st) cfg') :
    ∃ st', cfg' = .running st' ∧ SafeCoreInv rootCaps rootView peerView initHeap st' := by
  cases hstep with
  | step_pop hframes hempty hcs =>
    cases hcs with
    | popEmptyFrame _ fr' caller' rest' hfr' _ =>
      rw [hframes] at hfr'
      cases hfr'
      refine ⟨_, rfl, ?_⟩
      exact {
        all_frames_safe := fun f hf => hinv.all_frames_safe f (by rw [hframes]; exact List.mem_cons_of_mem _ hf)
        all_seen_safe := hinv.all_seen_safe
        regions_wf := hinv.regions_wf
        peer_eq := hinv.peer_eq
        view_narrowed := hinv.view_narrowed
        view_disjoint := hinv.view_disjoint
        peer_non_interference := hinv.peer_non_interference
        frames_caps_sub := fun f hf => hinv.frames_caps_sub f (by rw [hframes]; exact List.mem_cons_of_mem _ hf)
        invoked_caps_ok := hinv.invoked_caps_ok
        lin_inv := hinv.lin_inv
        lin_pod_zero := hinv.lin_pod_zero
        halted_empty_frames := fun h => by
          have hem := hinv.halted_empty_frames h
          rw [hframes] at hem
          cases hem
        halted_post := hinv.halted_post
      }
    | callOrClosure_cap_fault _ _ _ _ _ _ _ _ hfr' hcd' _ =>
      rw [hframes] at hfr'; cases hfr'; rw [hempty] at hcd'; cases hcd'
    | doUnsafe_fault _ _ _ _ _ hfr' hcd' _
    | invokeCap_ok _ _ _ _ _ hfr' hcd' _
    | invokeCap_fault _ _ _ _ _ hfr' hcd' _
    | enterRegion_ok _ _ _ _ hfr' hcd'
    | allocInRegion_ok _ _ _ _ _ _ _ hfr' hcd' _ _ _
    | pushToBlock_ok _ _ _ _ _ _ _ hfr' hcd' _ _ _
    | derefBlock_ok _ _ _ _ _ hfr' hcd' _
    | derefBlock_fault _ _ _ _ _ hfr' hcd' _
    | exitRegion_ok _ _ _ _ _ hfr' hcd' _ _ _
    | narrowView_ok _ _ _ _ _ hfr' hcd' _
    | narrowView_fault _ _ _ _ _ hfr' hcd' _
    | writeViewField_ok _ _ _ _ _ _ hfr' hcd' _ _
    | writeViewField_fault _ _ _ _ _ _ hfr' hcd' _
    | outWriteFull_ok _ _ _ _ _ hfr' hcd' _
    | outWriteFull_fault _ _ _ _ _ hfr' hcd' _
    | outRead_ok _ _ _ _ _ hfr' hcd' _
    | outRead_fault _ _ _ _ hfr' hcd' _
    | linMakeOrOverwrite_ok _ _ _ _ _ hfr' hcd'
    | linConsume_ok _ _ _ _ _ _ hfr' hcd' _
    | linConsume_fault _ _ _ _ hfr' hcd' _
    | callOrClosure_ok _ _ _ _ _ _ _ hfr' hcd' _ _
    | callOrClosure_unsafe_fault _ _ _ _ _ _ hfr' hcd' _
    | ret_ok _ _ _ _ _ hfr' hcd' _
    | ret_fault _ _ _ _ hfr' hcd' _ =>
      rw [hframes] at hfr'; cases hfr'; rw [hempty] at hcd'; cases hcd'
  | @step_instr _ _ fr rest instr code' ctx ctx' hframes hcode hctx_caps hctx_view hctx_out hctx_lin htyped hcs =>
    have hnot_halted : st.halted = true → False := fun h => by
      have hem := hinv.halted_empty_frames h
      rw [hframes] at hem
      cases hem
    have hfr_safe : ∀ f ∈ fr :: rest, f.mode = .safe := by rw [← hframes]; exact hinv.all_frames_safe
    have hfr_caps : ∀ f ∈ fr :: rest, f.caps.isSubsetOf rootCaps = true := by rw [← hframes]; exact hinv.frames_caps_sub
    have htop_caps : fr.caps.isSubsetOf rootCaps = true := hfr_caps fr (List.mem_cons_self ..)
    cases hcs with
    | doUnsafe_fault _ _ _ op _ hfr' hcd' _ =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      cases htyped
    | popEmptyFrame _ _ _ _ hfr' hempty =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hempty; cases hempty
    | invokeCap_fault _ _ _ c _ hfr' hcd' hbad =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      cases htyped with
      | invokeCap _ hcap =>
        rw [hctx_caps] at hcap
        simp [hcap] at hbad
    | invokeCap_ok _ _ _ c _ hfr' hcd' hcap =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      have hroot_c : rootCaps.contains c = true := CapSet.isSubsetOf_sound htop_caps c hcap
      refine ⟨_, rfl, { hinv with
        all_frames_safe := hfs
        frames_caps_sub := hfc
        invoked_caps_ok := fun c' hc' => by
          simp only [List.mem_cons] at hc'
          cases hc' with
          | inl heq => subst heq; exact hroot_c
          | inr hold => exact hinv.invoked_caps_ok c' hold
        halted_empty_frames := fun h => False.elim (hnot_halted h) }⟩
    | enterRegion_ok _ _ _ _ hfr' hcd' =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      refine ⟨_, rfl, { hinv with
        all_frames_safe := hfs
        frames_caps_sub := hfc
        regions_wf := region_step_preservation hinv.regions_wf (.enter st.regions)
        halted_empty_frames := fun h => False.elim (hnot_halted h) }⟩
    | allocInRegion_ok _ _ _ var d v _ hfr' hcd' hact hval hout =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      refine ⟨_, rfl, { hinv with
        all_frames_safe := hfs
        frames_caps_sub := hfc
        regions_wf := region_step_preservation hinv.regions_wf
          (.alloc st.regions var d v hact hval hout)
        halted_empty_frames := fun h => False.elim (hnot_halted h) }⟩
    | pushToBlock_ok _ _ _ bid recvDepth v _ hfr' hcd' hlive hval hg1 =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      refine ⟨_, rfl, { hinv with
        all_frames_safe := hfs
        frames_caps_sub := hfc
        regions_wf := region_step_preservation hinv.regions_wf
          (.mutPush st.regions bid recvDepth v hlive hval hg1)
        halted_empty_frames := fun h => False.elim (hnot_halted h) }⟩
    | derefBlock_fault _ _ _ bid _ hfr' hcd' hdead =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      cases htyped with
      | derefBlock _ d hlive =>
        rcases hlive with ⟨blk, hget, hbl, _⟩
        exact absurd ⟨blk, hget, hbl⟩ hdead
    | derefBlock_ok _ _ _ bid _ hfr' hcd' _ =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      refine ⟨_, rfl, { hinv with
        all_frames_safe := hfs
        frames_caps_sub := hfc
        halted_empty_frames := fun h => False.elim (hnot_halted h) }⟩
    | exitRegion_ok _ _ _ retVal _ hfr' hcd' hpos hval hnoesc =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      refine ⟨_, rfl, { hinv with
        all_frames_safe := hfs
        frames_caps_sub := hfc
        regions_wf := region_step_preservation hinv.regions_wf
          (.exit st.regions retVal hpos hval hnoesc)
        halted_empty_frames := fun h => False.elim (hnot_halted h) }⟩
    | narrowView_fault _ _ _ nextView _ hfr' hcd' hwiden =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      cases htyped with
      | narrowView _ hnarrow =>
        rw [hctx_view] at hnarrow
        simp [hnarrow] at hwiden
    | narrowView_ok _ _ _ nextView _ hfr' hcd' hnarrow =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      refine ⟨_, rfl, { hinv with
        all_frames_safe := hfs
        frames_caps_sub := hfc
        view_narrowed := FieldView.canNarrowTo_trans hinv.view_narrowed hnarrow
        view_disjoint := FieldView.narrow_preserves_non_conflict hinv.view_disjoint
          hnarrow (FieldView.canNarrowTo_refl st.peerView)
        halted_empty_frames := fun h => False.elim (hnot_halted h) }⟩
    | writeViewField_fault _ _ _ f val _ hfr' hcd' hbad =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      cases htyped with
      | writeViewField _ _ hw =>
        rw [hctx_view] at hw
        cases hbad with
        | inl hnw => simp [hw] at hnw
        | inr hconf => simp [hinv.view_disjoint] at hconf
    | writeViewField_ok _ _ _ f val _ hfr' hcd' hwrite hdisj =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      have hdisj' : st.peerView.conflictsWith st.activeView = false := by
        rw [FieldView.conflictsWith_symm]; exact hdisj
      refine ⟨_, rfl, { hinv with
        all_frames_safe := hfs
        frames_caps_sub := hfc
        peer_non_interference := fun g hg => by
          rw [disjoint_views_non_interference st.peerView st.activeView st.structHeap f g val
            hdisj' hwrite hg]
          exact hinv.peer_non_interference g hg
        halted_empty_frames := fun h => False.elim (hnot_halted h) }⟩
    | outWriteFull_fault _ _ _ val _ hfr' hcd' hex =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      cases htyped with
      | outWriteFull _ huninit =>
        rw [huninit] at hctx_out
        rcases hex with ⟨v, hv⟩
        rw [hv] at hctx_out
        exact False.elim hctx_out
    | outWriteFull_ok _ _ _ val _ hfr' hcd' _ =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      refine ⟨_, rfl, { hinv with
        all_frames_safe := hfs
        frames_caps_sub := hfc
        halted_empty_frames := fun h => False.elim (hnot_halted h)
        halted_post := fun h => False.elim (hnot_halted h) }⟩
    | outRead_fault _ _ _ _ hfr' hcd' huninit =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      cases htyped with
      | outRead hinit =>
        rw [hinit, huninit] at hctx_out
        exact False.elim hctx_out
    | outRead_ok _ _ _ _ _ hfr' hcd' _ =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      refine ⟨_, rfl, { hinv with
        all_frames_safe := hfs
        frames_caps_sub := hfc
        halted_empty_frames := fun h => False.elim (hnot_halted h) }⟩
    | linMakeOrOverwrite_ok _ _ _ k _ hfr' hcd' =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      have ⟨hlin', hpod'⟩ := lin_make_preserves st.lin k hinv.lin_inv hinv.lin_pod_zero
      refine ⟨_, rfl, { hinv with
        all_frames_safe := hfs
        frames_caps_sub := hfc
        lin_inv := hlin'
        lin_pod_zero := hpod'
        halted_empty_frames := fun h => False.elim (hnot_halted h)
        halted_post := fun h => False.elim (hnot_halted h) }⟩
    | linConsume_fault _ _ _ _ hfr' hcd' hempty =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      cases htyped with
      | linConsume hlive =>
        rcases hctx_lin hlive with ⟨rid, k, hslot⟩
        rw [hempty] at hslot
        cases hslot
    | linConsume_ok _ _ _ rid k _ hfr' hcd' hslot =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      have ⟨hlin', hpod'⟩ := lin_consume_preserves st.lin rid k hslot hinv.lin_inv hinv.lin_pod_zero
      refine ⟨_, rfl, { hinv with
        all_frames_safe := hfs
        frames_caps_sub := hfc
        lin_inv := hlin'
        lin_pod_zero := hpod'
        halted_empty_frames := fun h => False.elim (hnot_halted h)
        halted_post := fun h => False.elim (hnot_halted h) }⟩
    | callOrClosure_unsafe_fault _ _ _ _ _ _ hfr' hcd' _ =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      cases htyped
    | callOrClosure_cap_fault _ _ _ _ calleeCaps _ _ c hfr' hcd' hforged =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      cases htyped with
      | callOrClosure _ _ hsub _ =>
        rw [hctx_caps] at hsub
        have hok := CapSet.isSubsetOf_sound hsub c hforged.1
        simp [hok] at hforged
    | callOrClosure_ok _ _ _ calleeMode calleeCaps body _ hfr' hcd' hmode hsub =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hfs, hfc⟩ := frames_update_code hfr_safe hfr_caps (code' := code')
      have hcm : calleeMode = .safe := hmode (hfr_safe _ (List.mem_cons_self ..))
      have hsub_root : calleeCaps.isSubsetOf rootCaps = true :=
        CapSet.isSubsetOf_trans hsub htop_caps
      refine ⟨_, rfl, { hinv with
        all_frames_safe := fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hold
          · exact hcm
          · exact hfs f hold
        all_seen_safe := fun m hm => by
          rcases List.mem_cons.mp hm with rfl | hold
          · exact hcm
          · exact hinv.all_seen_safe m hold
        frames_caps_sub := fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hold
          · exact hsub_root
          · exact hfc f hold
        halted_empty_frames := fun h => False.elim (hnot_halted h) }⟩
    | ret_fault _ _ _ _ hfr' hcd' huninit =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      cases htyped with
      | ret hinit =>
        rw [hinit, huninit] at hctx_out
        exact False.elim hctx_out
    | ret_ok _ _ _ _ v hfr' hcd' hinit =>
      rw [hframes] at hfr'; cases hfr'; rw [hcode] at hcd'; cases hcd'
      have ⟨hlin', hall', hpod'⟩ := lin_drop_at_ret st.lin hinv.lin_inv hinv.lin_pod_zero
      refine ⟨_, rfl, { hinv with
        all_frames_safe := fun _ h => by cases h
        frames_caps_sub := fun _ h => by cases h
        lin_inv := hlin'
        lin_pod_zero := hpod'
        halted_empty_frames := fun _ => rfl
        halted_post := fun _ => ⟨⟨v, hinit⟩, hall'⟩ }⟩

/-! ### 6. Initial State Constructor & Multi-Step Preservation -/

/-- Canonical initial Safe-Core state for a Safe Rust entry function with declared
    capability set `rootCaps`, receiver view `rootView`, disjoint concurrent sibling view
    `peerView`, initial struct heap `initHeap`, and instruction stream `entryCode`. -/
def CoreState.initSafe
    (rootCaps : CapSet) (rootView peerView : FieldView)
    (initHeap : StructHeap) (entryCode : List CoreInstr) : CoreState :=
  { frames := [{ mode := .safe, caps := rootCaps, code := entryCode }]
    regions := RegionState.init
    activeView := rootView
    peerView := peerView
    structHeap := initHeap
    outSlot := .uninit
    lin := LinState.init
    invokedCaps := []
    seenModes := [.safe]
    halted := false }

theorem CoreState.initSafe_inv
    (rootCaps : CapSet) (rootView peerView : FieldView)
    (initHeap : StructHeap) (entryCode : List CoreInstr)
    (hdisj : rootView.conflictsWith peerView = false) :
    SafeCoreInv rootCaps rootView peerView initHeap
      (CoreState.initSafe rootCaps rootView peerView initHeap entryCode) :=
  { all_frames_safe := fun f hf => by
      simp only [initSafe, List.mem_singleton] at hf
      subst hf; rfl
    all_seen_safe := fun m hm => by
      simp only [initSafe, List.mem_singleton] at hm
      subst hm; rfl
    regions_wf := RegionState.init_wf
    peer_eq := rfl
    view_narrowed := FieldView.canNarrowTo_refl rootView
    view_disjoint := hdisj
    peer_non_interference := fun _ _ => rfl
    frames_caps_sub := fun f hf => by
      simp only [initSafe, List.mem_singleton] at hf
      subst hf; exact CapSet.isSubsetOf_refl rootCaps
    invoked_caps_ok := fun _ h => by simp [initSafe] at h
    lin_inv := LinState.init_inv
    lin_pod_zero := LinState.init_zero_pod
    halted_empty_frames := fun h => by cases h
    halted_post := fun h => by cases h }

/-- Multi-step induction: every configuration reachable in `n` verified steps from a
    `SafeCoreInv` state is a non-faulting `CoreConfig.running st'` satisfying `SafeCoreInv`. -/
theorem safe_core_trace_sound
    {rootCaps : CapSet} {rootView peerView : FieldView} {initHeap : StructHeap}
    {n : Nat} {st0 : CoreState} {cfg : CoreConfig}
    (hinv0 : SafeCoreInv rootCaps rootView peerView initHeap st0)
    (htrace : SafeTypedTrace rootCaps rootView initHeap n (.running st0) cfg) :
    ∃ st', cfg = .running st' ∧ SafeCoreInv rootCaps rootView peerView initHeap st' := by
  generalize hc0 : CoreConfig.running st0 = c0 at htrace
  induction htrace generalizing st0 with
  | zero _ =>
    subst hc0
    exact ⟨st0, rfl, hinv0⟩
  | succ _ hstep ih =>
    have ⟨stMid, hmid, hinvMid⟩ := ih hinv0 hc0
    subst hmid
    exact safe_core_step_sound hinvMid hstep

/-! ### 7. Unified Master Theorem: `safe_rust_no_escape` -/

/-- **UNIFIED MASTER THEOREM — NO WAY TO ESCAPE SAFE RUST IN BLAZE (`safe_rust_no_escape`):**

    For ANY Safe-Core entry program starting from `CoreState.initSafe rootCaps rootView peerView initHeap code`
    (with non-conflicting concurrent `peerView`) and ANY finite verified execution trace of length `n`
    reaching `cfg`:

    1. **Zero Faults (All 5 Escape Vectors Unreachable):** `cfg` is NEVER any `CoreFault`
       (`unsafeEscalation`, `regionEscapeOrUAF`, `viewWideningOrAliasing`, `capabilityForgery`,
       `outRefUninitViolation`, or `linearLeakOrDoubleDrop`), i.e. `∃ st', cfg = .running st'`.
    2. **Vector 1 — No Safe → Unsafe Escalation:** Every active frame and every historically entered
       mode (including transitively across calls and closures!) is strictly `SafetyMode.safe`.
    3. **Vector 2 — No Region Escape (Any Container / G1):** `st'.regions.WellFormed` holds across
       arbitrary nested `region` scopes, so every pointer in any local or live heap block (including
       inside structs, tuples, enums, closure captures, and `dyn Trait` objects) is live and cannot
       use-after-free.
    4. **Vector 3 — No View Widening or Aliasing Escape:** `rootView.canNarrowTo st'.activeView = true`,
       `st'.activeView.conflictsWith peerView = false`, and every field readable through `peerView`
       is bit-for-bit unchanged from `initHeap`.
    5. **Vector 4 — No Capability Forgery (`using {}`):** Every invoked capability `c` belongs to
       `rootCaps` (in particular, if `rootCaps = CapSet.empty` i.e. `using {}`, then `st'.invokedCaps = []`!).
    6. **Vector 5 — No Uninit `&out T` or Linear Escape:** Every non-POD `#[blaze::linear]` resource
       maintains exact-once tracking (and G3 `bumpPod` emits 0 drops), and on normal return (`halted = true`),
       `&out T` is definitely initialized (`∃ v, st'.outSlot = .val v`) AND every allocated non-POD
       linear resource was consumed or dropped via `DropWith<C>` **exact-once**! -/
theorem safe_rust_no_escape
    (rootCaps : CapSet) (rootView peerView : FieldView)
    (initHeap : StructHeap) (entryCode : List CoreInstr)
    (hdisj : rootView.conflictsWith peerView = false)
    (n : Nat) (cfg : CoreConfig)
    (htrace : SafeTypedTrace rootCaps rootView initHeap n
      (.running (CoreState.initSafe rootCaps rootView peerView initHeap entryCode)) cfg) :
    ∃ st',
      cfg = .running st' ∧
      -- Vector 1: No safe → unsafe escalation (even transitively across calls & closures)
      (∀ fr ∈ st'.frames, fr.mode = .safe) ∧
      (∀ m ∈ st'.seenModes, m = .safe) ∧
      -- Vector 2: No region escape or use-after-free across nested regions & all containers
      st'.regions.WellFormed ∧
      -- Vector 3: No view widening, no mutating shared fields, no peer-view interference
      rootView.canNarrowTo st'.activeView = true ∧
      st'.activeView.conflictsWith peerView = false ∧
      (∀ g : FieldIdx, peerView.readable.contains g = true →
        st'.structHeap.readField g = initHeap.readField g) ∧
      -- Vector 4: No capability forgery (`using {}` invokes ZERO capabilities)
      (∀ c ∈ st'.invokedCaps, rootCaps.contains c = true) ∧
      (rootCaps = CapSet.empty → st'.invokedCaps = []) ∧
      -- Vector 5: No uninit `&out T` read/exit and exact-once linear teardown (+ G3 POD elision)
      st'.lin.Inv ∧
      st'.lin.BumpPodZeroDrops ∧
      (st'.halted = true → (∃ v, st'.outSlot = .val v) ∧ st'.lin.AllNonPodExactOnce) := by
  have hinv0 := CoreState.initSafe_inv rootCaps rootView peerView initHeap entryCode hdisj
  have ⟨st', hcfg, hinv⟩ := safe_core_trace_sound hinv0 htrace
  refine ⟨st', hcfg, hinv.all_frames_safe, hinv.all_seen_safe, hinv.regions_wf,
    hinv.view_narrowed, by simpa [hinv.peer_eq] using hinv.view_disjoint,
    fun g hg => hinv.peer_non_interference g (by simpa [hinv.peer_eq] using hg),
    hinv.invoked_caps_ok, ?_, hinv.lin_inv, hinv.lin_pod_zero, hinv.halted_post⟩
  intro hempty
  cases hcaps : st'.invokedCaps with
  | nil => rfl
  | cons c rest =>
    have hc := hinv.invoked_caps_ok c (by rw [hcaps]; exact List.mem_cons_self ..)
    rw [hempty, CapSet.contains_empty] at hc
    cases hc

/-- Explicit Vector-1 Corollary: Pure Safe-Core code can NEVER directly execute ANY `UnsafeOp`
    (`derefRawPtr`, `callUnsafeFn`, `callExternFfi`, `mutateStaticMut`). -/
theorem safe_cannot_execute_unsafe_op (st : RegionState) (ctx ctx' : SafeCheckCtx) (op : UnsafeOp) :
    ¬ SafeInstrTyped st ctx (.doUnsafe op) ctx' := by
  intro h
  cases h

/-- Explicit Vector-4 Corollary: Pure `using {}` code can NEVER invoke ANY capability
    (`Alloc`, `Fs`, `Clock`, `Net`). -/
theorem using_empty_cannot_invoke_cap (st : RegionState) (ctx ctx' : SafeCheckCtx) (c : Capability)
    (hpure : ctx.caps = CapSet.empty) :
    ¬ SafeInstrTyped st ctx (.invokeCap c) ctx' := by
  intro h
  cases h with
  | invokeCap _ hcap =>
    rw [hpure, CapSet.contains_empty] at hcap
    cases hcap

/-- Non-Vacuity Witness: a concrete 5-step Safe-Core program using `using {}`, mutating field 0
    through a unique partial view disjoint from a sibling shared view on field 1, initializing
    `&out T`, creating and consuming a non-POD `#[blaze::linear]` handle, and returning cleanly
    executes to `halted = true` under `SafeTypedTrace`, proving the premises of
    `safe_rust_no_escape` are 100% satisfiable and non-vacuous! -/
theorem safe_rust_no_escape_non_vacuous :
    let vRoot := FieldView.unique (FieldSet.singleton ⟨0, by decide⟩)
    let vPeer := FieldView.shared (FieldSet.singleton ⟨1, by decide⟩)
    let heap0 : StructHeap := { fields := fun _ => 0#64 }
    let prog : List CoreInstr :=
      [ .writeViewField ⟨0, by decide⟩ 42#64
      , .outWriteFull 99#64
      , .linMakeOrOverwrite .nonPod
      , .linConsume
      , .ret ]
    vRoot.conflictsWith vPeer = false ∧
    ∃ st',
      SafeTypedTrace CapSet.empty vRoot heap0 5
        (.running (CoreState.initSafe CapSet.empty vRoot vPeer heap0 prog))
        (.running st') ∧
      st'.halted = true := by
  intro vRoot vPeer heap0 prog
  have hdisj : vRoot.conflictsWith vPeer = false := by decide
  have hw0 : vRoot.writable.contains ⟨0, by decide⟩ = true := by decide
  refine ⟨hdisj, ?_⟩
  let st0 := CoreState.initSafe CapSet.empty vRoot vPeer heap0 prog
  let st1 : CoreState := { st0 with
    frames := [CallFrame.mk .safe CapSet.empty
      [.outWriteFull 99#64, .linMakeOrOverwrite .nonPod, .linConsume, .ret]],
    structHeap := heap0.writeField ⟨0, by decide⟩ 42#64 }
  let st2 : CoreState := { st1 with
    frames := [CallFrame.mk .safe CapSet.empty
      [.linMakeOrOverwrite .nonPod, .linConsume, .ret]],
    outSlot := .val 99#64 }
  let st3 : CoreState := { st2 with
    frames := [CallFrame.mk .safe CapSet.empty [.linConsume, .ret]],
    lin := linStepMake st2.lin .nonPod }
  let st4 : CoreState := { st3 with
    frames := [CallFrame.mk .safe CapSet.empty [.ret]],
    lin := { (st3.lin.recordConsume 0) with slot := .empty } }
  let st5 : CoreState := { st4 with
    frames := [],
    lin := elabDropIfLive st4.lin,
    halted := true }
  have s1 : SafeTypedStep CapSet.empty vRoot heap0 (.running st0) (.running st1) :=
    .step_instr (ctx := ⟨CapSet.empty, vRoot, .uninit, false⟩)
      (ctx' := ⟨CapSet.empty, vRoot, .uninit, false⟩)
      rfl rfl rfl rfl trivial (fun h => by cases h)
      (.writeViewField _ ⟨0, by decide⟩ 42#64 hw0)
      (.writeViewField_ok st0 _ [] ⟨0, by decide⟩ 42#64 _ rfl rfl hw0 hdisj)
  have s2 : SafeTypedStep CapSet.empty vRoot heap0 (.running st1) (.running st2) :=
    .step_instr (ctx := ⟨CapSet.empty, vRoot, .uninit, false⟩)
      (ctx' := ⟨CapSet.empty, vRoot, .init, false⟩)
      rfl rfl rfl rfl trivial (fun h => by cases h)
      (.outWriteFull _ 99#64 rfl)
      (.outWriteFull_ok st1 _ [] 99#64 _ rfl rfl rfl)
  have s3 : SafeTypedStep CapSet.empty vRoot heap0 (.running st2) (.running st3) :=
    .step_instr (ctx := ⟨CapSet.empty, vRoot, .init, false⟩)
      (ctx' := ⟨CapSet.empty, vRoot, .init, true⟩)
      rfl rfl rfl rfl trivial (fun h => by cases h)
      (.linMakeOrOverwrite _ .nonPod)
      (.linMakeOrOverwrite_ok st2 _ [] .nonPod _ rfl rfl)
  have s4 : SafeTypedStep CapSet.empty vRoot heap0 (.running st3) (.running st4) :=
    .step_instr (ctx := ⟨CapSet.empty, vRoot, .init, true⟩)
      (ctx' := ⟨CapSet.empty, vRoot, .init, false⟩)
      rfl rfl rfl rfl trivial (fun _ => ⟨0, .nonPod, rfl⟩)
      (.linConsume _ rfl)
      (.linConsume_ok st3 _ [] 0 .nonPod _ rfl rfl rfl)
  have s5 : SafeTypedStep CapSet.empty vRoot heap0 (.running st4) (.running st5) :=
    .step_instr (ctx := ⟨CapSet.empty, vRoot, .init, false⟩)
      (ctx' := ⟨CapSet.empty, vRoot, .init, false⟩)
      rfl rfl rfl rfl trivial (fun h => by cases h)
      (.ret _ rfl)
      (.ret_ok st4 _ [] [] 99#64 rfl rfl rfl)
  refine ⟨st5, ?_, rfl⟩
  exact .succ (.succ (.succ (.succ (.succ (.zero _) s1) s2) s3) s4) s5

end BlazeSafety

