---
status: current
summary: Snapshot of Lean theorem statements grouped by their `row` in packages/proofs/theorems.json.
---
# Proofs

The former audit required each theorem in `packages/proofs/` and `packages/proofs/analysis` to rest
only on `propext`, `Classical.choice` and `Quot.sound`. See [formal verification](design/formal-verification.md)
for what each proof still trusts.

202 theorems: 189 in `packages/proofs`, 13 in `packages/proofs/analysis`.

## E3

**`Blaze.TypeAlgebra.typeset_canonical_order_independent`** (`Blaze.TypeAlgebra`, `packages/proofs`): Inserting two erased type keys into a canonical TypeSet in either order produces the same set.

```lean
theorem typeset_canonical_order_independent (s : TypeSet) (a b : TypeKey) :
    (s.insert a).insert b = (s.insert b).insert a
```

**`Blaze.TypeAlgebra.typeset_insert_idempotent`** (`Blaze.TypeAlgebra`, `packages/proofs`): Inserting an erased type key twice into a canonical TypeSet collapses duplicates idempotently.

```lean
theorem typeset_insert_idempotent (s : TypeSet) (a : TypeKey) :
    (s.insert a).insert a = s.insert a
```

**`Blaze.TypeAlgebra.typeset_disjoint_borrow_sound`** (`Blaze.TypeAlgebra`, `packages/proofs`): Distinct erased type keys in a canonical TypeSet always occupy distinct slot indices.

```lean
theorem typeset_disjoint_borrow_sound (s : TypeSet) (a b : TypeKey) (i j : Nat)
    (hne : a ≠ b) (ha : s.slot a = some i) (hb : s.slot b = some j) :
    i ≠ j
```

**`Blaze.TypeAlgebra.union_widen_preserves_member`** (`Blaze.TypeAlgebra`, `packages/proofs`): Widening a structural union U to a superset V preserves membership and guarantees a valid re-tag lookup in V.

```lean
theorem union_widen_preserves_member (u v : UnionTy) (hsub : u.Sub v) (k : TypeKey) (tag : Nat)
    (hu : u.tagOf k = some tag) :
    v.members.mem k ∧ ∃ newTag, v.tagOf k = some newTag
```

**`Blaze.TypeAlgebra.union_narrow_complete`** (`Blaze.TypeAlgebra`, `packages/proofs`): Every member of a structural union U is either the matched member m or remains in U \ {m}, which excludes m.

```lean
theorem union_narrow_complete (u : UnionTy) (m k : TypeKey) (hk : u.members.mem k) :
    (k = m ∨ (u.narrow m).members.mem k) ∧ ¬ (u.narrow m).members.mem m
```

## S1

**`BlazeStd.Capability.dir_narrow_subtree_to_flat_monotone`** (`BlazeStd.Capability`, `packages/proofs`): Narrowing a Dir capability from Subtree to Flat is monotone: every path Flat allows is allowed by Subtree.

```lean
theorem dir_narrow_subtree_to_flat_monotone (p : RelPath)
    (h : allows Scope.Flat p = true) :
    allows Scope.Subtree p = true
```

**`BlazeStd.Capability.dir_flat_rejects_nested`** (`BlazeStd.Capability`, `packages/proofs`): A Flat-scoped Dir capability rejects every nested relative path.

```lean
theorem dir_flat_rejects_nested (p : RelPath)
    (h : nested p = true) :
    allows Scope.Flat p = false
```

**`BlazeStd.Capability.dir_narrow_transitive`** (`BlazeStd.Capability`, `packages/proofs`): Capability scope narrowing composes transitively without ever widening path authority.

```lean
theorem dir_narrow_transitive (s₁ s₂ s₃ : Scope)
    (h12 : Narrowed s₂ s₁) (h23 : Narrowed s₃ s₂) :
    Narrowed s₃ s₁
```

**`BlazeStd.Capability.chan_push_preserves_bound`** (`BlazeStd.Capability`, `packages/proofs`): A successful push into a bounded FIFO channel preserves its fixed capacity invariant.

```lean
theorem chan_push_preserves_bound {α : Type} (c c' : BoundedChan α) (v : α)
    (hpush : c.push v = some c') :
    c'.withinBound
```

**`BlazeStd.Capability.chan_pop_preserves_bound`** (`BlazeStd.Capability`, `packages/proofs`): A successful pop from a bounded FIFO channel preserves its fixed capacity invariant.

```lean
theorem chan_pop_preserves_bound {α : Type} (c c' : BoundedChan α) (v : α)
    (hbound : c.withinBound) (hpop : c.pop = some (v, c')) :
    c'.withinBound
```

**`BlazeStd.Capability.chan_fifo_order`** (`BlazeStd.Capability`, `packages/proofs`): Pushing a then b into an empty bounded channel of capacity at least 2 pops a first and b second.

```lean
theorem chan_fifo_order {α : Type} (cap : Nat) (hcap : 2 ≤ cap) (a b : α) :
    ∃ c1 c2 c3,
      (BoundedChan.empty cap).push a = some c1 ∧
      c1.push b = some c2 ∧
      c2.pop = some (a, c3) ∧
      c3.pop = some (b, BoundedChan.empty cap)
```

## S2

**`BlazeSafety.FieldView.conflictsWith_symm`** (`BlazeSafety.ViewSafety`, `packages/proofs`): The struct-field view conflict relation is symmetric across any two active borrows.

```lean
theorem conflictsWith_symm (v1 v2 : FieldView) :
    v1.conflictsWith v2 = v2.conflictsWith v1
```

**`BlazeSafety.FieldView.canNarrowTo_trans`** (`BlazeSafety.ViewSafety`, `packages/proofs`): Field-view narrowing is transitive across chained reborrows.

```lean
theorem canNarrowTo_trans {v1 v2 v3 : FieldView}
    (h12 : v1.canNarrowTo v2 = true) (h23 : v2.canNarrowTo v3 = true) :
    v1.canNarrowTo v3 = true
```

**`BlazeSafety.FieldView.canNarrowTo_sound`** (`BlazeSafety.ViewSafety`, `packages/proofs`): Narrowing a field view never grants any new readable or writable field permission.

```lean
theorem canNarrowTo_sound {v1 v2 : FieldView} (h : v1.canNarrowTo v2 = true) :
    (∀ f : FieldIdx, v2.readable.contains f = true → v1.readable.contains f = true) ∧
    (∀ f : FieldIdx, v2.writable.contains f = true → v1.writable.contains f = true)
```

**`BlazeSafety.FieldView.narrow_preserves_non_conflict`** (`BlazeSafety.ViewSafety`, `packages/proofs`): Narrowing one of two non-conflicting field views preserves their conflict-freedom.

```lean
theorem narrow_preserves_non_conflict {v1 v2 v1' v2' : FieldView}
    (hdisj : v1.conflictsWith v2 = false)
    (hn1 : v1.canNarrowTo v1' = true)
    (hn2 : v2.canNarrowTo v2' = true) :
    v1'.conflictsWith v2' = false
```

**`BlazeSafety.disjoint_views_non_interference`** (`BlazeSafety.ViewSafety`, `packages/proofs`): When two active views do not conflict, mutating any field writable by the second leaves every field readable by the first bit-for-bit unchanged.

```lean
theorem disjoint_views_non_interference
    (v1 v2 : FieldView) (h : StructHeap)
    (f g : FieldIdx) (val : BitVec 64)
    (hdisj : v1.conflictsWith v2 = false)
    (hwrite : v2.writable.contains f = true)
    (hread : v1.readable.contains g = true) :
    (h.writeField f val).readField g = h.readField g
```

**`BlazeSafety.disjoint_views_trace_non_interference`** (`BlazeSafety.ViewSafety`, `packages/proofs`): Any sequence of mutations through a non-conflicting view preserves every field readable by the peer view bit-for-bit.

```lean
theorem disjoint_views_trace_non_interference
    (v1 v2 : FieldView) (h : StructHeap)
    (writes : List (FieldIdx × BitVec 64)) (g : FieldIdx)
    (hdisj : v1.conflictsWith v2 = false)
    (hperm : ∀ p ∈ writes, v2.writable.contains p.1 = true)
    (hread : v1.readable.contains g = true) :
    (h.applyWrites writes).readField g = h.readField g
```

**`BlazeSafety.region_step_preservation`** (`BlazeSafety.RegionSafety`, `packages/proofs`): Every small step of a region-checked program preserves heap and local region well-formedness without faulting.

```lean
theorem region_step_preservation {s1 s2 : RegionState}
    (hwf : s1.WellFormed) (hstep : RegionStep s1 s2) :
    s2.WellFormed
```

**`BlazeSafety.region_steps_preservation`** (`BlazeSafety.RegionSafety`, `packages/proofs`): Multi-step execution of a region-checked program preserves region well-formedness across arbitrarily nested region scopes.

```lean
theorem region_steps_preservation {s1 s2 : RegionState}
    (hwf : s1.WellFormed) (hsteps : RegionSteps s1 s2) :
    s2.WellFormed
```

**`BlazeSafety.region_no_use_after_free`** (`BlazeSafety.RegionSafety`, `packages/proofs`): A well-typed execution under Blaze's RegionEscape and G1 rules never dereferences a freed or reset region.

```lean
theorem region_no_use_after_free
    {st : RegionState} (hreach : RegionSteps RegionState.init st)
    {var : VarId} {binding : LocalBinding} (hmem : (var, binding) ∈ st.locals)
    {bid : BlockId} {d : RegionDepth} (hptr : binding.val = .ptr bid d) :
    st.isBlockLive bid
```

**`BlazeSafety.region_no_container_escape`** (`BlazeSafety.RegionSafety`, `packages/proofs`): No aggregate, closure capture, dyn Trait object, or outer mutable write can smuggle an inner-region pointer past its region scope.

```lean
theorem region_no_container_escape
    {st : RegionState} {retVal : RegionVal}
    (hpos : 0 < st.curDepth)
    (hvalid : retVal.allPtrsValid st.liveAt st.curDepth)
    (hnoesc : retVal.maxDepth < st.curDepth) :
    retVal.allPtrsValid st.exitRegion.liveAt (st.curDepth - 1)
```

**`BlazeSafety.checkOutStmt_sound`** (`BlazeSafety.OutRefSafety`, `packages/proofs`): The abstract definite-initialization transfer function for &out T statements is sound with respect to concrete slot execution.

```lean
theorem checkOutStmt_sound
    (stmt : OutStmt) (abs : AbsInit) (res : Option AbsInit)
    (slot : OutSlot) (oracle : List Bool)
    (hcheck : checkOutStmt abs stmt = some res)
    (hagree : Agrees abs slot) :
    let out
```

**`BlazeSafety.out_init_safety`** (`BlazeSafety.OutRefSafety`, `packages/proofs`): Every &out T function accepted by out_init never reads uninitialized memory, targets only uninitialized storage on first write (skipping drop_in_place without leaking), and returns with the slot initialized.

```lean
theorem out_init_safety
    (body : OutStmt) (oracle : List Bool)
    (hok : checkOutFn body = true) :
    let out
```

**`BlazeSafety.linear_no_leak_no_double_drop`** (`BlazeSafety.LinearitySafety`, `packages/proofs`): Across normal exit, early return, try, overwrite, and unwind paths, every non-POD linear resource is consumed or dropped via DropWith exactly once and every BumpAlloc POD resource elides teardown with zero drops.

```lean
theorem linear_no_leak_no_double_drop
    (body : LinStmt) (oracle : List Bool)
    (hok : (checkLinStmt false body).isSome = true) :
    ∃ why finalSt,
      evalLinBody body oracle = .exited why finalSt ∧
      finalSt.AllNonPodExactOnce ∧
      finalSt.BumpPodZeroDrops
```

**`BlazeSafety.safe_core_step_sound`** (`BlazeSafety.NoSafeEscape`, `packages/proofs`): Every small step of a well-typed Safe-Core configuration preserves the unified safety invariant without raising any escape fault.

```lean
theorem safe_core_step_sound
    {rootCaps : CapSet} {rootView peerView : FieldView} {initHeap : StructHeap}
    {st : CoreState} {cfg' : CoreConfig}
    (hinv : SafeCoreInv rootCaps rootView peerView initHeap st)
    (hstep : SafeTypedStep rootCaps rootView initHeap (.running st) cfg') :
    ∃ st', cfg' = .running st' ∧ SafeCoreInv rootCaps rootView peerView initHeap st'
```

**`BlazeSafety.safe_core_trace_sound`** (`BlazeSafety.NoSafeEscape`, `packages/proofs`): Every multi-step trace from an initial Safe-Core state preserves the unified safety invariant and never reaches any fault.

```lean
theorem safe_core_trace_sound
    {rootCaps : CapSet} {rootView peerView : FieldView} {initHeap : StructHeap}
    {n : Nat} {st0 : CoreState} {cfg : CoreConfig}
    (hinv0 : SafeCoreInv rootCaps rootView peerView initHeap st0)
    (htrace : SafeTypedTrace rootCaps rootView initHeap n (.running st0) cfg) :
    ∃ st', cfg = .running st' ∧ SafeCoreInv rootCaps rootView peerView initHeap st'
```

**`BlazeSafety.safe_rust_no_escape`** (`BlazeSafety.NoSafeEscape`, `packages/proofs`): Master No-Safe-Escape theorem: well-typed Safe-Core programs can never escalate to unsafe, escape regions via any container or indirection, widen or alias field views, forge capabilities outside their using set, read or return uninit &out slots, or leak or double-drop linear resources.

```lean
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
      (st'.halted = true → (∃ v, st'.outSlot = .val v) ∧ st'.lin.AllNonPodExactOnce)
```

**`BlazeSafety.safe_cannot_execute_unsafe_op`** (`BlazeSafety.NoSafeEscape`, `packages/proofs`): No Safe-Core program can execute a raw pointer dereference, unsafe fn call, extern FFI call, or static mut mutation, even transitively across calls and closures.

```lean
theorem safe_cannot_execute_unsafe_op (st : RegionState) (ctx ctx' : SafeCheckCtx) (op : UnsafeOp) :
    ¬ SafeInstrTyped st ctx (.doUnsafe op) ctx'
```

**`BlazeSafety.using_empty_cannot_invoke_cap`** (`BlazeSafety.NoSafeEscape`, `packages/proofs`): A pure Safe-Core program with using {} can never forge or invoke Alloc, Fs, Clock, or Net capabilities anywhere in its execution.

```lean
theorem using_empty_cannot_invoke_cap (st : RegionState) (ctx ctx' : SafeCheckCtx) (c : Capability)
    (hpure : ctx.caps = CapSet.empty) :
    ¬ SafeInstrTyped st ctx (.invokeCap c) ctx'
```

**`BlazeSafety.safe_rust_no_escape_non_vacuous`** (`BlazeSafety.NoSafeEscape`, `packages/proofs`): Constructive non-vacuity witness showing a nontrivial Safe-Core program with regions, views, capabilities, &out initialization, and linear teardown satisfies safe_rust_no_escape and halts cleanly.

```lean
theorem safe_rust_no_escape_non_vacuous :
    let vRoot
```

## V6

**`Blaze.Mir.step_deterministic`** (`Blaze.Mir.Step`, `packages/proofs`): A state has one next outcome: the semantics of MIR is deterministic.

```lean
theorem step_deterministic (prog : Program) (st : State) (a b : Outcome Next)
    (ha : step prog st = a) (hb : step prog st = b) : a = b
```

**`Blaze.Mir.run_mono`** (`Blaze.Mir.Run`, `packages/proofs`): A run that ends (a value, a panic or undefined behaviour) ends the same with any more fuel.

```lean
theorem run_mono (prog : Program) :
    ∀ (n k : Nat) (st : State) (r : Outcome Value),
      run prog n st = r → r ≠ Outcome.diverge → run prog (n + k) st = r
```

**`Blaze.Mir.run_agree`** (`Blaze.Mir.Run`, `packages/proofs`): Two runs of one state that both end give the same outcome, whatever their fuel.

```lean
theorem run_agree (prog : Program) (st : State) (n m : Nat)
    (hn : run prog n st ≠ Outcome.diverge) (hm : run prog m st ≠ Outcome.diverge) :
    run prog n st = run prog m st
```

**`Blaze.Mir.State.read_write_other`** (`Blaze.Mir.State`, `packages/proofs`): The frame lemma: a write at a place leaves the read of every place in another slot as it was.

```lean
theorem State.read_write_other (st st' : State) (p q : Pointer) (v : Value)
    (hw : st.write p v = Outcome.ok st')
    (hne : ¬ p.frame = q.frame ∨ ¬ p.slot = q.slot) : st'.read q = st.read q
```

## V8

**`Blaze.Mir.run_mapBlocks`** (`Blaze.Mir.Opt.Local`, `packages/proofs`): A rewrite that leaves each block's meaning as it was from every state preserves every run, with the same fuel.

```lean
theorem run_mapBlocks (f : BasicBlock → BasicBlock) (hf : BlockPreserving f)
    (prog : Program) :
    ∀ (fuel : Nat) (st : State), run (prog.mapBlocks f) fuel st = run prog fuel st
```

**`Blaze.Mir.Sim.run`** (`Blaze.Mir.Opt.Sim`, `packages/proofs`): A lockstep simulation through a map on states, under an invariant it keeps, gives equal runs for every fuel.

```lean
theorem Sim.run {src tgt : Program} {f : State → State} {Inv : State → Prop}
    (h : Sim src tgt f Inv) :
    ∀ (fuel : Nat) (st : State), Inv st →
      Blaze.Mir.run tgt fuel (f st) = Blaze.Mir.run src fuel st
```

**`Blaze.Mir.Opt.removeStorageMarkers_correct`** (`Blaze.Mir.Opt.RemoveStorageMarkers`, `packages/proofs`): The program without storage markers runs as the program does, for every fuel and state.

```lean
theorem removeStorageMarkers_correct (prog : Program) (fuel : Nat) (st : State) :
    run (removeStorageMarkers prog) fuel st = run prog fuel st
```

**`Blaze.Mir.Opt.simplifyConstCondition_correct`** (`Blaze.Mir.Opt.SimplifyConstCondition`, `packages/proofs`): A switchInt or an assert on a constant made a goto runs as before, for every fuel and state.

```lean
theorem simplifyConstCondition_correct (prog : Program) (fuel : Nat) (st : State) :
    run (simplifyConstCondition prog) fuel st = run prog fuel st
```

**`Blaze.Mir.Opt.removeNops_correct`** (`Blaze.Mir.Opt.RemoveNops`, `packages/proofs`): The program without nops runs as the program does, for every fuel and state.

```lean
theorem removeNops_correct (prog : Program) (fuel : Nat) (st : State) :
    run (removeNops prog) fuel st = run prog fuel st
```

**`Blaze.Mir.Opt.constFold_correct`** (`Blaze.Mir.Opt.ConstFold`, `packages/proofs`): A binary, checked or unary operation or a cast on constants replaced by its value runs as before; one that panics is left.

```lean
theorem constFold_correct (prog : Program) (fuel : Nat) (st : State) :
    run (constFold prog) fuel st = run prog fuel st
```

**`Blaze.Mir.Opt.validate_sound`** (`Blaze.Mir.Opt.Validate`, `packages/proofs`): The normal-form validator is sound: a pair of programs it accepts runs alike for every fuel and state.

```lean
theorem validate_sound (a b : Program) (h : validate a b = true) (fuel : Nat) (st : State) :
    run b fuel st = run a fuel st
```

**`Blaze.Mir.execStmt_ctl`** (`Blaze.Mir.Opt.Ctl`, `packages/proofs`): A statement leaves control as it was: which function each frame runs, the block it is at, and the block its caller goes on at.

```lean
theorem execStmt_ctl (adts : List AdtDecl) (st : State) :
    ∀ (s : Statement), Outcome.All (fun (st' : State) => st'.ctl = st.ctl) (execStmt adts st s)
  | Statement.assign _ rv =>
    Outcome.all_bind (evalRvalue_ctl adts st rv) (fun r hr =>
      Outcome.all_bind (Outcome.all_true _) (fun ptr _ =>
        Outcome.All.imp (State.write_ctl r.2 ptr r.1) (fun _ h => Eq.trans h hr)))
  | Statement.storageLive _ => Outcome.all_ok rfl
  | Statement.storageDead _ => Outcome.all_ok rfl
  | Statement.nop => Outcome.all_ok rfl

end Blaze.Mir
```

**`Blaze.Mir.execStmt_rename`** (`Blaze.Mir.Opt.Rename`, `packages/proofs`): A statement commutes with a renumbering of blocks: from the renamed state it gives the renamed state.

```lean
theorem execStmt_rename (adts : List AdtDecl) (ρ : FnId → BlockId → BlockId) (st : State) :
    ∀ (s : Statement),
      execStmt adts (st.rename ρ) s = Outcome.map (State.rename ρ) (execStmt adts st s)
  | Statement.assign p rv =>
    Outcome.bind_commutes_map (evalRvalue_rename adts ρ st rv) (fun r _ =>
      Outcome.bind_commutes (evalPlace_rename ρ r.2 p) (fun ptr _ =>
        State.write_rename ρ r.2 ptr r.1))
  | Statement.storageLive _ => rfl
  | Statement.storageDead _ => rfl
  | Statement.nop => rfl

/-! Terminators: a jump goes to the renamed block. Each lemma takes the function the running
frame runs, `fn`, with `st.topFn = fn`: it is the map a target is renamed by. -/

theorem mapNext_eq (f : State → State) :
    ∀ (x : Outcome Next), mapNext f x = Outcome.map (Next.map f) x
  | Outcome.ok _ => rfl
  | Outcome.panic _ => rfl
  | Outcome.undefined _ => rfl
  | Outcome.diverge => rfl

theorem State.jump_rename (ρ : FnId → BlockId → BlockId) (st : State) (fn : FnId)
    (hfn : st.topFn = fn) (t : BlockId) :
    (st.rename ρ).jump (ρ fn t) = Outcome.map (Next.map (State.rename ρ)) (st.jump t)
```

**`Blaze.Mir.step_rename`** (`Blaze.Mir.Opt.Rename`, `packages/proofs`): One step of a renumbered program from the renamed state is the renamed step of the program, at every block the renumbering keeps.

```lean
theorem step_rename {src tgt : Program} {ρ : FnId → BlockId → BlockId}
    {L : FnId → BlockId → Prop} (h : Renumbers src tgt ρ L) :
    ∀ (st : State), TopLive L st.ctl →
      step tgt (st.rename ρ) = Outcome.map (Next.map (State.rename ρ)) (step src st)
```

**`Blaze.Mir.Renumbers.sim_total`** (`Blaze.Mir.Opt.Rename`, `packages/proofs`): A renumbering that keeps every block is a lockstep simulation, with no invariant.

```lean
theorem Renumbers.sim_total {src tgt : Program} {ρ : FnId → BlockId → BlockId}
    (h : Renumbers src tgt ρ (fun _ _ => True)) :
    Sim src tgt (State.rename ρ) (fun _ => True)
```

**`Blaze.Mir.step_reaches`** (`Blaze.Mir.Opt.Reach`, `packages/proofs`): The reachability invariant (control is at a live block and returns to live blocks) is kept by every step, when the live blocks are closed under jumps.

```lean
theorem step_reaches {prog : Program} {L : FnId → BlockId → Prop} (hc : Closed prog L) :
    ∀ (st : State), Reaches L st → Outcome.All (NextReaches L) (step prog st)
```

**`Blaze.Mir.Renumbers.sim_live`** (`Blaze.Mir.Opt.Reach`, `packages/proofs`): A renumbering that keeps only a closed set of live blocks is a lockstep simulation on the states the reachability invariant holds of.

```lean
theorem Renumbers.sim_live {src tgt : Program} {ρ : FnId → BlockId → BlockId}
    {L : FnId → BlockId → Prop} (h : Renumbers src tgt ρ L) (hc : Closed src L) :
    Sim src tgt (State.rename ρ) (Reaches L)
```

**`Blaze.Mir.Opt.permuteBlocks_correct`** (`Blaze.Mir.Opt.Renumber`, `packages/proofs`): A checked permutation of each function's blocks runs as the program does, for every fuel and every state.

```lean
theorem permuteBlocks_correct (orders : FnId → List BlockId) (prog : Program)
    (h : checkPermutation orders prog = true) (fuel : Nat) (st : State) :
    run (renumber orders prog) fuel (st.rename (renumbering orders)) = run prog fuel st
```

**`Blaze.Mir.Opt.permuteBlocks_call`** (`Blaze.Mir.Opt.Renumber`, `packages/proofs`): A checked permutation of blocks gives every call the same outcome.

```lean
theorem permuteBlocks_call (orders : FnId → List BlockId) (prog : Program)
    (h : checkPermutation orders prog = true) (fuel : Nat) (id : FnId) (base : List Slot)
    (args : List Value) :
    (renumber orders prog).call fuel id base args = prog.call fuel id base args
```

**`Blaze.Mir.Opt.removeDeadBlocks_correct`** (`Blaze.Mir.Opt.Renumber`, `packages/proofs`): Dead-block removal, when its check passes, runs as the program does from every state the reachability invariant holds of.

```lean
theorem removeDeadBlocks_correct (prog : Program) (h : checkDead prog = true) (fuel : Nat)
    (st : State) (hr : Reaches (Kept (reachableOrders prog)) st) :
    run (removeDeadBlocks prog) fuel (st.rename (renumbering (reachableOrders prog))) =
      run prog fuel st
```

**`Blaze.Mir.Opt.removeDeadBlocks_call`** (`Blaze.Mir.Opt.Renumber`, `packages/proofs`): Dead-block removal, when its check passes, gives every call the same outcome.

```lean
theorem removeDeadBlocks_call (prog : Program) (h : checkDead prog = true) (fuel : Nat)
    (id : FnId) (base : List Slot) (args : List Value) :
    (removeDeadBlocks prog).call fuel id base args = prog.call fuel id base args
```

**`Blaze.Mir.Stutter.run_target`** (`Blaze.Mir.Opt.Sim`, `packages/proofs`): Under a stuttering simulation with bound K, a target run of n steps that ends is the source's run of K * n steps.

```lean
theorem Stutter.run_target {src tgt : Program} {f : State → State} {Inv : State → Prop}
    {K : Nat} (h : Stutter src tgt f Inv K) :
    ∀ (n : Nat) (st : State), Inv st → Blaze.Mir.run tgt n (f st) ≠ Outcome.diverge →
      Blaze.Mir.run src (K * n) st = Blaze.Mir.run tgt n (f st)
```

**`Blaze.Mir.Stutter.run_source`** (`Blaze.Mir.Opt.Sim`, `packages/proofs`): Under a stuttering simulation, a source run of n steps that ends is the target's run of n steps.

```lean
theorem Stutter.run_source {src tgt : Program} {f : State → State} {Inv : State → Prop}
    {K : Nat} (h : Stutter src tgt f Inv K) (n : Nat) (st : State) (hinv : Inv st)
    (hne : Blaze.Mir.run src n st ≠ Outcome.diverge) :
    Blaze.Mir.run tgt n (f st) = Blaze.Mir.run src n st
```

**`Blaze.Mir.Opt.threadGotos_target`** (`Blaze.Mir.Opt.Thread`, `packages/proofs`): A run of the goto-threaded program that ends in n steps is the program's run of 2 * n steps.

```lean
theorem threadGotos_target (prog : Program) (n : Nat) (st : State)
    (hne : run (threadGotos prog) n st ≠ Outcome.diverge) :
    run prog (2 * n) st = run (threadGotos prog) n st
```

**`Blaze.Mir.Opt.threadGotos_source`** (`Blaze.Mir.Opt.Thread`, `packages/proofs`): A run of the program that ends in n steps is the goto-threaded program's run of n steps.

```lean
theorem threadGotos_source (prog : Program) (n : Nat) (st : State)
    (hne : run prog n st ≠ Outcome.diverge) :
    run (threadGotos prog) n st = run prog n st
```

**`Blaze.Mir.Opt.threadGotos_call_source`** (`Blaze.Mir.Opt.Thread`, `packages/proofs`): A call that ends in n steps gives the same outcome in the goto-threaded program.

```lean
theorem threadGotos_call_source (prog : Program) (n : Nat) (id : FnId) (base : List Slot)
    (args : List Value) (hne : prog.call n id base args ≠ Outcome.diverge) :
    (threadGotos prog).call n id base args = prog.call n id base args
```

**`Blaze.Mir.Opt.threadGotos_call_target`** (`Blaze.Mir.Opt.Thread`, `packages/proofs`): A call of the goto-threaded program that ends in n steps gives the same outcome in the program with 2 * n steps.

```lean
theorem threadGotos_call_target (prog : Program) (n : Nat) (id : FnId) (base : List Slot)
    (args : List Value) (hne : (threadGotos prog).call n id base args ≠ Outcome.diverge) :
    prog.call (2 * n) id base args = (threadGotos prog).call n id base args
```

**`Blaze.Mir.Opt.threadGotosN_target`** (`Blaze.Mir.Opt.Thread`, `packages/proofs`): After k rounds of goto threading, a run that ends in n steps is the program's run of 2 ^ k * n steps.

```lean
theorem threadGotosN_target (prog : Program) :
    ∀ (k n : Nat) (st : State), run (threadGotosN k prog) n st ≠ Outcome.diverge →
      run prog (twoPow k * n) st = run (threadGotosN k prog) n st
  | 0, n, st, _ => congrTo (fun j => run prog j st) (Nat.one_mul n)
  | k + 1, n, st, hne => by
    have t1 : run (threadGotosN k prog) (2 * n) st = run (threadGotos (threadGotosN k prog)) n st
```

**`Blaze.Mir.Opt.threadGotosN_source`** (`Blaze.Mir.Opt.Thread`, `packages/proofs`): A run of the program that ends in n steps is the run of n steps after any number of rounds of goto threading.

```lean
theorem threadGotosN_source (prog : Program) :
    ∀ (k n : Nat) (st : State), run prog n st ≠ Outcome.diverge →
      run (threadGotosN k prog) n st = run prog n st
  | 0, _, _, _ => rfl
  | k + 1, n, st, hne => by
    have ih : run (threadGotosN k prog) n st = run prog n st
```

**`Blaze.Mir.run_refines`** (`Blaze.Mir.Opt.SwitchSame`, `packages/proofs`): When every step of the target refines the step of the source, every run of the target refines the run of the source, with the same fuel.

```lean
theorem run_refines (src tgt : Program)
    (h : ∀ (st : State), (step tgt st).Refines (step src st)) :
    ∀ (fuel : Nat) (st : State), (run tgt fuel st).Refines (run src fuel st)
```

**`Blaze.Mir.Opt.switchToGoto_refines`** (`Blaze.Mir.Opt.SwitchSame`, `packages/proofs`): A switchInt whose arms all go to one block made a goto refines the program: the same run, unless the program's is undefined.

```lean
theorem switchToGoto_refines (prog : Program) (fuel : Nat) (st : State) :
    (run (switchToGoto prog) fuel st).Refines (run prog fuel st)
```

**`Blaze.Mir.execStmt_mapStack`** (`Blaze.Mir.Opt.MemMap`, `packages/proofs`): A statement commutes with any map on the stack that leaves memory alone.

```lean
theorem execStmt_mapStack (adts : List AdtDecl) {M : List Frame → List Frame} (hM : MemMap M) (st : State) :
    ∀ (s : Statement),
      execStmt adts (st.mapStack M) s = Outcome.map (State.mapStack M) (execStmt adts st s)
  | Statement.assign p rv =>
    Outcome.bind_commutes_map (evalRvalue_mapStack adts hM st rv) (fun r _ =>
      Outcome.bind_commutes (evalPlace_mapStack hM r.2 p) (fun ptr _ =>
        State.write_mapStack hM r.2 ptr r.1))
  | Statement.storageLive _ => rfl
  | Statement.storageDead _ => rfl
  | Statement.nop => rfl

end Blaze.Mir
```

**`Blaze.Mir.execBlockFrom_top`** (`Blaze.Mir.Opt.Merge`, `packages/proofs`): A block that does not end in a call does the same whatever block the running frame is at.

```lean
theorem execBlockFrom_top (adts : List AdtDecl) (sig : FnId → Option FnSig) (c : BlockId)
    (term : Terminator) (h : isCall term = false) :
    ∀ (stmts : List Statement) (st : State),
      execBlockFrom adts sig (st.mapStack (withTopBlock c)) stmts term =
        execBlockFrom adts sig st stmts term
  | [], st => execTerm_top sig c st term h
  | s :: rest, st =>
    Outcome.bind_map_congr (execStmt_mapStack adts (withTopBlock_memMap c) st s) (fun st1 _ =>
      execBlockFrom_top adts sig c term h rest st1)

/-- Statements, then more statements and a terminator: what the first statements and a
`goto` do when they fail, or else the rest from the state the `goto` jumps from. -/
theorem execBlockFrom_append (adts : List AdtDecl) (sig : FnId → Option FnSig) (t : BlockId)
    (s2 : List Statement) (term2 : Terminator) :
    ∀ (s1 : List Statement) (st : State),
      execBlockFrom adts sig st (s1 ++ s2) term2 =
          execBlockFrom adts sig st s1 (Terminator.goto t) ∨
        ∃ st1, st1.ctl = st.ctl ∧
          execBlockFrom adts sig st s1 (Terminator.goto t) = st1.jump t ∧
          execBlockFrom adts sig st (s1 ++ s2) term2 = execBlockFrom adts sig st1 s2 term2
  | [], st => Or.inr ⟨st, rfl, rfl, rfl⟩
  | s :: rest, st => by
    cases hs : execStmt adts st s with
    | ok st' =>
      have a : execBlockFrom adts sig st ((s :: rest) ++ s2) term2 =
          execBlockFrom adts sig st' (rest ++ s2) term2
```

**`Blaze.Mir.Opt.mergeGotos_target`** (`Blaze.Mir.Opt.Merge`, `packages/proofs`): A run of the block-merged program that ends in n steps is the program's run of 2 * n steps, for every choice of targets merged.

```lean
theorem mergeGotos_target (pick : Body → BlockId → Bool) (prog : Program) (n : Nat) (st : State)
    (hne : run (mergeGotos pick prog) n st ≠ Outcome.diverge) :
    run prog (2 * n) st = run (mergeGotos pick prog) n st
```

**`Blaze.Mir.Opt.mergeGotos_source`** (`Blaze.Mir.Opt.Merge`, `packages/proofs`): A run of the program that ends in n steps is the block-merged program's run of n steps.

```lean
theorem mergeGotos_source (pick : Body → BlockId → Bool) (prog : Program) (n : Nat) (st : State)
    (hne : run prog n st ≠ Outcome.diverge) :
    run (mergeGotos pick prog) n st = run prog n st
```

**`Blaze.Mir.Opt.mergeGotos_call_source`** (`Blaze.Mir.Opt.Merge`, `packages/proofs`): A call that ends in n steps gives the same outcome in the block-merged program.

```lean
theorem mergeGotos_call_source (pick : Body → BlockId → Bool) (prog : Program) (n : Nat)
    (id : FnId) (base : List Slot) (args : List Value)
    (hne : prog.call n id base args ≠ Outcome.diverge) :
    (mergeGotos pick prog).call n id base args = prog.call n id base args
```

**`Blaze.Mir.Opt.threadAll_target`** (`Blaze.Mir.Opt.ThreadCalls`, `packages/proofs`): With every target threaded, a call's return target too, a run that ends in n steps from the mapped state is the program's run of 2 * n steps.

```lean
theorem threadAll_target (prog : Program) (n : Nat) (st : State)
    (hne : run (threadAll prog) n (st.mapStack (retargetStack (threadMap prog))) ≠
      Outcome.diverge) :
    run prog (2 * n) st =
      run (threadAll prog) n (st.mapStack (retargetStack (threadMap prog)))
```

**`Blaze.Mir.Opt.threadAll_source`** (`Blaze.Mir.Opt.ThreadCalls`, `packages/proofs`): A run of the program that ends in n steps is the run of n steps of the program with every target threaded, from the mapped state.

```lean
theorem threadAll_source (prog : Program) (n : Nat) (st : State)
    (hne : run prog n st ≠ Outcome.diverge) :
    run (threadAll prog) n (st.mapStack (retargetStack (threadMap prog))) = run prog n st
```

**`Blaze.Mir.Opt.threadAll_call_source`** (`Blaze.Mir.Opt.ThreadCalls`, `packages/proofs`): A call that ends in n steps gives the same outcome with every target threaded.

```lean
theorem threadAll_call_source (prog : Program) (n : Nat) (id : FnId) (base : List Slot)
    (args : List Value) (hne : prog.call n id base args ≠ Outcome.diverge) :
    (threadAll prog).call n id base args = prog.call n id base args
```

**`Blaze.Mir.State.read_ok`** (`Blaze.Mir.Opt.Ptr`, `packages/proofs`): When every pointer in memory satisfies P, a read gives a value whose pointers satisfy P.

```lean
theorem State.read_ok {P : Pointer → Prop} {st : State} (hm : MemOk P st) (p : Pointer)
    (v : Value) (h : st.read p = Outcome.ok v) : Value.Ok P v
```

**`Blaze.Mir.State.write_ok`** (`Blaze.Mir.Opt.Ptr`, `packages/proofs`): A write of a value whose pointers satisfy P keeps every pointer in memory satisfying P.

```lean
theorem State.write_ok {P : Pointer → Prop} {st : State} (hm : MemOk P st) (p : Pointer)
    (v : Value) (hv : Value.Ok P v) (st' : State) (h : st.write p v = Outcome.ok st') :
    MemOk P st'
```

**`Blaze.Mir.evalPlace_ptr`** (`Blaze.Mir.Opt.Borrow`, `packages/proofs`): A place whose base local may be borrowed, or that goes through a dereference, evaluates to a pointer to frame 0 or to a local its frame's function may borrow.

```lean
theorem evalPlace_ptr {B : FnId → Local → Prop} {st : State} (hs : StateOk B st) (place : Place)
    (q : Pointer) (hb : B st.topFn place.base ∨ hasDeref place.proj = true)
    (h : evalPlace st place = Outcome.ok q) : PtrOk B st.ids q
```

**`Blaze.Mir.execStmt_okAt`** (`Blaze.Mir.Opt.BorrowExec`, `packages/proofs`): A statement whose refs are of places that may be borrowed, or through a dereference, keeps every pointer in memory naming frame 0 or a borrowed local.

```lean
theorem execStmt_okAt {B : FnId → Local → Prop} {ids : List (Nat × FnId)} (adts : List AdtDecl)
    (st : State) (hs : OkAt B ids st) (fn : FnId) (hfn : st.topFn = fn) :
    ∀ (s : Statement), StmtFine B fn s → Outcome.All (OkAt B ids) (execStmt adts st s)
  | Statement.assign _ rv, hfine =>
    Outcome.all_bind (evalRvalue_okAt adts st hs fn hfn rv hfine) (fun r hr =>
      Outcome.all_bind (Outcome.all_true _) (fun ptr _ =>
        (fun st' h =>
          And.intro
            (Covers.of_ids (State.write_ids r.2 ptr r.1 st' h) (And.left (And.right hr)))
            (State.write_ok (And.right (And.right hr)) ptr r.1 (And.left hr) st' h))))
  | Statement.storageLive _, _ => Outcome.all_ok hs
  | Statement.storageDead _, _ => Outcome.all_ok hs
  | Statement.nop, _ => Outcome.all_ok hs

end Blaze.Mir
```

**`Blaze.Mir.step_borrows`** (`Blaze.Mir.Opt.BorrowStep`, `packages/proofs`): Every step keeps the borrow invariant: memory holds only pointers to frame 0 or to a local the function of its frame may borrow, and no pointer names a frame not yet made.

```lean
theorem step_borrows {B : FnId → Local → Prop} {prog : Program} (hf : ProgFine B prog)
    {g : List (Nat × FnId)} :
    ∀ (st : State), Borrows B g st → Outcome.All (NextBorrows B) (step prog st)
  | { base
```

**`Blaze.Mir.State.setSlot_comm`** (`Blaze.Mir.Opt.SlotAlgebra`, `packages/proofs`): Replacements of two different slots commute.

```lean
theorem State.setSlot_comm (st : State) (p q : Pointer) (a b : Slot)
    (hne : ¬ p.frame = q.frame ∨ ¬ p.slot = q.slot) :
    (st.setSlot p a).setSlot q b = (st.setSlot q b).setSlot p a
```

**`Blaze.Mir.State.write_setSlot_other`** (`Blaze.Mir.Opt.SlotAlgebra`, `packages/proofs`): A write to another slot commutes with the replacement of a slot.

```lean
theorem State.write_setSlot_other (st : State) (p q : Pointer) (slot : Slot) (v : Value)
    (hne : ¬ p.frame = q.frame ∨ ¬ p.slot = q.slot) :
    (st.setSlot p slot).write q v =
      Outcome.map (fun s => State.setSlot s p slot) (st.write q v)
```

**`Blaze.Mir.State.write_setSlot_same`** (`Blaze.Mir.Opt.SlotAlgebra`, `packages/proofs`): A write of a whole slot gives the same state whatever the slot was replaced by before.

```lean
theorem State.write_setSlot_same (st : State) (f l : Nat) (slot : Slot) (v : Value) :
    (st.setSlot { frame
```

**`Blaze.Mir.execStmt_put`** (`Blaze.Mir.Opt.SlotExec`, `packages/proofs`): A statement that does not mention a local its function does not borrow does the same whatever that local's slot holds.

```lean
theorem execStmt_put {B : FnId → Local → Prop} {g : List (Nat × FnId)} {f l : Nat}
    (adts : List AdtDecl) {st : State} (h : Hides B g f l st) (sl : Slot) (fn : FnId)
    (hfn : st.topFn = fn) :
    ∀ (s : Statement), StmtFine B fn s → stmtFine l s = true →
      execStmt adts (st.put f l sl) s =
        Outcome.map (fun x => State.put x f l sl) (execStmt adts st s)
  | Statement.assign p rv, hB, hfine =>
    Outcome.bind_commutes_map (evalRvalue_put adts h sl rv (and_true_right hfine)) (fun r hr =>
      have hr2 : Hides B g f l r.2
```

**`Blaze.Mir.run_refines_inv`** (`Blaze.Mir.Opt.RemoveOverwritten`, `packages/proofs`): When every step of the target refines the step of the source on the states an invariant holds of, and the source's steps keep it, every run from such a state refines.

```lean
theorem run_refines_inv (src tgt : Program) (Inv : State → Prop)
    (hstep : ∀ (st : State), Inv st → (step tgt st).Refines (step src st))
    (hpres : ∀ (st st' : State), Inv st → step src st = Outcome.ok (Next.state st') → Inv st') :
    ∀ (fuel : Nat) (st : State), Inv st → (run tgt fuel st).Refines (run src fuel st)
```

**`Blaze.Mir.Opt.checkBorrows_sound`** (`Blaze.Mir.Opt.RemoveOverwritten`, `packages/proofs`): A program checkBorrows accepts takes references only to locals its borrowed-set lists, or through a dereference.

```lean
theorem checkBorrows_sound (borrowed : Body → Local → Bool) (prog : Program)
    (h : checkBorrows borrowed prog = true) : ProgFine (BorrowedIn borrowed prog) prog
```

**`Blaze.Mir.Opt.removeOverwritten_refines`** (`Blaze.Mir.Opt.RemoveOverwritten`, `packages/proofs`): Removing a store that its own block overwrites before its local is mentioned refines the program, from every state the borrow invariant holds of; the Rust DeadStoreElimination also removes stores dead by liveness across blocks and unwinding, which is not specified here.

```lean
theorem removeOverwritten_refines (borrowed : Body → Local → Bool) (prog : Program)
    (hfine : ProgFine (BorrowedIn borrowed prog) prog) (fuel : Nat) (st : State)
    (hinv : ∃ g, Borrows (BorrowedIn borrowed prog) g st) :
    (run (removeOverwritten borrowed prog) fuel st).Refines (run prog fuel st)
```

**`Blaze.Mir.Opt.removeOverwritten_call`** (`Blaze.Mir.Opt.RemoveOverwritten`, `packages/proofs`): Removing a store its own block overwrites refines every call whose base slots and arguments have pointers into frame 0 only.

```lean
theorem removeOverwritten_call (borrowed : Body → Local → Bool) (prog : Program)
    (hfine : ProgFine (BorrowedIn borrowed prog) prog) (fuel : Nat) (id : FnId)
    (base : List Slot) (args : List Value)
    (hbase : SlotsOk (PtrOk (BorrowedIn borrowed prog) []) base)
    (hargs : ∀ (v : Value), v ∈ args → Value.Ok (PtrOk (BorrowedIn borrowed prog) []) v) :
    ((removeOverwritten borrowed prog).call fuel id base args).Refines
      (prog.call fuel id base args)
```

**`Blaze.Mir.Opt.validateWith_sound`** (`Blaze.Mir.Opt.Witness`, `packages/proofs`): The witness validator is sound: when a script of rewrites proved for every call takes one program to another, every call that ends, and not in undefined behaviour, gives the same outcome with the same fuel.

```lean
theorem validateWith_sound (a b : Program) (w : List Rewrite) (h : validateWith a b w = true)
    (hp : allPlain w = true) (n : Nat) (id : FnId) (base : List Slot) (args : List Value)
    (r : Outcome Value) (hr : a.call n id base args = r) (hd : r ≠ Outcome.diverge)
    (hu : ∀ (why : Undefined), r ≠ Outcome.undefined why) : b.call n id base args = r
```

**`Blaze.Mir.Opt.validateWith_sound_frameZero`** (`Blaze.Mir.Opt.Witness`, `packages/proofs`): The same for any script, removeOverwritten and removeDead among its rewrites, for the calls whose base slots and arguments have pointers into frame 0 only.

```lean
theorem validateWith_sound_frameZero (a b : Program) (w : List Rewrite)
    (h : validateWith a b w = true) (n : Nat) (id : FnId) (base : List Slot)
    (args : List Value) (hz : FrameZero base args) (r : Outcome Value)
    (hr : a.call n id base args = r) (hd : r ≠ Outcome.diverge)
    (hu : ∀ (why : Undefined), r ≠ Outcome.undefined why) : b.call n id base args = r
```

**`Blaze.Mir.evalRvalue_sym`** (`Blaze.Mir.Opt.Sym`, `packages/proofs`): An rvalue of the scalar, move-free subset evaluates to the value of its symbolic expression over the block's initial locals, and leaves the state as it was.

```lean
theorem evalRvalue_sym {st0 : State} {σ : List (Local × Expr)} {st : State}
    (adts : List AdtDecl) (h : Reads st0 σ st) :
    ∀ (rv : Rvalue) (e : Expr), symRvalue σ rv = some e →
      evalRvalue adts st rv = Outcome.map (fun v => (v, st)) (e.eval st0)
  | Rvalue.use o, e, hs => evalOperand_sym h o e hs
  | Rvalue.binary op a b, e, hs => by
    have ⟨ea, eb, ha, hb, he⟩
```

**`Blaze.Mir.execStmts_sym`** (`Blaze.Mir.Opt.SymBlock`, `packages/proofs`): Executing a block's statements is the meaning of their symbolic trace: each expression evaluated in the block's initial state and written to its local.

```lean
theorem execStmts_sym (adts : List AdtDecl) (st0 : State) :
    ∀ (stmts : List Statement) (σ : List (Local × Expr)) (st : State)
      (tr : List (Local × Expr)), Reads st0 σ st → symStmts σ stmts = some tr →
        execStmts adts st stmts = den st0 st tr
  | [], _, _, tr, _, h => by
    have e : ([] : List (Local × Expr)) = tr
```

**`Blaze.Mir.execStmts_same`** (`Blaze.Mir.Opt.SymBlock`, `packages/proofs`): Statement lists with one symbolic trace do the same from every state.

```lean
theorem execStmts_same (adts : List AdtDecl) (s1 s2 : List Statement)
    (tr : List (Local × Expr)) (h1 : symStmts [] s1 = some tr) (h2 : symStmts [] s2 = some tr)
    (st : State) : execStmts adts st s1 = execStmts adts st s2
```

**`Blaze.Mir.symEq_sound`** (`Blaze.Mir.Opt.SymEq`, `packages/proofs`): Programs whose blocks are equal or have one symbolic form run alike, for every fuel and every state.

```lean
theorem symEq_sound (a b : Program) (h : symEq a b = true) (fuel : Nat) (st : State) :
    run b fuel st = run a fuel st
```

**`Blaze.Mir.Opt.validateSym_sound`** (`Blaze.Mir.Opt.SymEq`, `packages/proofs`): When a script of proved rewrites takes one program to a program symbolically equal to another, every call whose caller hands over pointers into frame 0 only, that ends and not in undefined behaviour, gives the same outcome.

```lean
theorem validateSym_sound (a b : Program) (w : List Rewrite) (h : validateSym a b w = true)
    (n : Nat) (id : FnId) (base : List Slot) (args : List Value) (hz : FrameZero base args)
    (r : Outcome Value) (hr : a.call n id base args = r) (hd : r ≠ Outcome.diverge)
    (hu : ∀ (why : Undefined), r ≠ Outcome.undefined why) : b.call n id base args = r
```

**`Blaze.Mir.Opt.simplifyCfg_call`** (`Blaze.Mir.Opt.SimplifyCfg`, `packages/proofs`): SimplifyCfg composed from the proved passes keeps every call that ends, and not in undefined behaviour: the same outcome with the same fuel.

```lean
theorem simplifyCfg_call (k : Nat) (prog : Program) (n : Nat) (id : FnId) (base : List Slot)
    (args : List Value) (r : Outcome Value) (h : prog.call n id base args = r)
    (hd : r ≠ Outcome.diverge) (hu : ∀ (why : Undefined), r ≠ Outcome.undefined why) :
    (simplifyCfg k prog).call n id base args = r
```

## V9

**`Blaze.Lir.Aegraph.aegraph_add_zero`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Adding zero to any 64-bit LIR scalar leaves it unchanged.

```lean
theorem aegraph_add_zero (x : BitVec 64) :
    x + 0 = x
```

**`Blaze.Lir.Aegraph.aegraph_sub_self`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Subtracting any 64-bit LIR scalar from itself yields zero.

```lean
theorem aegraph_sub_self (x : BitVec 64) :
    x - x = 0
```

**`Blaze.Lir.Aegraph.aegraph_mul_one`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Multiplying any 64-bit LIR scalar by one leaves it unchanged.

```lean
theorem aegraph_mul_one (x : BitVec 64) :
    x * 1 = x
```

**`Blaze.Lir.Aegraph.aegraph_mul_zero`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Multiplying any 64-bit LIR scalar by zero yields zero.

```lean
theorem aegraph_mul_zero (x : BitVec 64) :
    x * 0 = 0
```

**`Blaze.Lir.Aegraph.aegraph_xor_self`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Bitwise XOR of any 64-bit LIR scalar with itself yields zero.

```lean
theorem aegraph_xor_self (x : BitVec 64) :
    x ^^^ x = 0
```

**`Blaze.Lir.Aegraph.aegraph_neg_neg`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Two's-complement negation of a 64-bit LIR scalar is an involution.

```lean
theorem aegraph_neg_neg (x : BitVec 64) :
    -(-x) = x
```

**`Blaze.Lir.Aegraph.aegraph_not_not`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Bitwise NOT of a 64-bit LIR scalar is an involution.

```lean
theorem aegraph_not_not (x : BitVec 64) :
    ~~~(~~~x) = x
```

**`Blaze.Lir.Aegraph.aegraph_add_comm`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Addition of 64-bit LIR scalars commutes, justifying commutative GVN canonicalization.

```lean
theorem aegraph_add_comm (x y : BitVec 64) :
    x + y = y + x
```

**`Blaze.Lir.Aegraph.aegraph_mul_comm`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Multiplication of 64-bit LIR scalars commutes, justifying commutative GVN canonicalization.

```lean
theorem aegraph_mul_comm (x y : BitVec 64) :
    x * y = y * x
```

**`Blaze.Lir.Aegraph.aegraph_select_same`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Selecting between identical 64-bit LIR operands returns that operand regardless of condition.

```lean
theorem aegraph_select_same (cond : Bool) (x : BitVec 64) :
    select cond x x = x
```

**`Blaze.Lir.Aegraph.aegraph_mul_pow2_shl`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Multiplying a 64-bit LIR scalar by 2^k (1 <<< k, k < 64) equals shifting it left by k.

```lean
theorem aegraph_mul_pow2_shl (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x * ((1 : BitVec 64) <<< k) = x <<< k
```

**`Blaze.Lir.Aegraph.aegraph_udiv_pow2_lshr`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Unsigned division of a 64-bit LIR scalar by 2^k (1 <<< k, k < 64) equals logical right shift by k.

```lean
theorem aegraph_udiv_pow2_lshr (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x / ((1 : BitVec 64) <<< k) = x >>> k
```

**`Blaze.Lir.Aegraph.aegraph_urem_pow2_and`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Unsigned remainder of a 64-bit LIR scalar by 2^k (1 <<< k, k < 64) equals masking with (1 <<< k) - 1.

```lean
theorem aegraph_urem_pow2_and (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x % ((1 : BitVec 64) <<< k) = x &&& (((1 : BitVec 64) <<< k) - 1)
```

**`Blaze.Lir.Aegraph.aegraph_add_self_shl1`** (`Blaze.Lir.Aegraph`, `packages/proofs`): Adding a 64-bit LIR scalar to itself equals shifting it left by 1.

```lean
theorem aegraph_add_self_shl1 (x : BitVec 64) :
    x + x = x <<< 1
```

**`BlazeLir.refines_refl`** (`BlazeLir.Semantics`, `packages/proofs`): Alive2-style LIR outcome refinement is reflexive.

```lean
theorem refines_refl {α : Type} (x : Outcome α) : Refines x x
```

**`BlazeLir.refines_trans`** (`BlazeLir.Semantics`, `packages/proofs`): Alive2-style LIR outcome refinement is transitive, enabling pass composition.

```lean
theorem refines_trans {α : Type} {a b c : Outcome α}
    (hab : Refines a b) (hbc : Refines b c) : Refines a c
```

**`BlazeLir.assume_bce_refinement`** (`BlazeLir.Refinement`, `packages/proofs`): Under Op::Assume (i < len), eliding the bounds check on memory load refines the original checked load for all inputs.

```lean
theorem assume_bce_refinement (mem : Mem) (base len i : BitVec 64) :
    Refines (assumeThen (i.ult len) (checkedLoad mem base len i))
            (assumeThen (i.ult len) (uncheckedLoad mem base i))
```

**`BlazeLir.bce_implies_sound`** (`BlazeLir.Refinement`, `packages/proofs`): The linear inequality checker used by LIR BCE is sound for 64-bit unsigned index bounds.

```lean
theorem bce_implies_sound (known query : IntCond) (res : Bool) (a b : BitVec 64)
    (himp : condImplies known query = some res)
    (hknown : evalIntCond known a b = true) :
    evalIntCond query a b = res
```

**`BlazeLir.loop_versioning_bce_hoist_refinement`** (`BlazeLir.Refinement`, `packages/proofs`): Loop-versioning BCE hoisting (checking the loop upper bound once before entering an unchecked fast path) is observationally identical to per-iteration bounds checking.

```lean
theorem loop_versioning_bce_hoist_refinement
    (mem : Mem) (base len : BitVec 64) (n : Nat) :
    versionedSumLoop mem base len n = checkedSumLoop mem base len n 0#64 0#64
```

**`BlazeLir.soa_disjoint_store_load_forwarding`** (`BlazeLir.Refinement`, `packages/proofs`): Storing to a NoAlias SoA slab column c2 leaves loads from any disjoint column c1 unchanged.

```lean
theorem soa_disjoint_store_load_forwarding
    (mem : Mem) (base cap c1 c2 i1 i2 val : BitVec 64)
    (hdisj : c1 ≠ c2)
    (hi1 : i1.toNat < cap.toNat)
    (hi2 : i2.toNat < cap.toNat)
    (hnowrap1 : c1.toNat * cap.toNat + i1.toNat < 2 ^ 64)
    (hnowrap2 : c2.toNat * cap.toNat + i2.toNat < 2 ^ 64) :
    (storeWord mem (soaAddr base cap c2 i2) val) (soaAddr base cap c1 i1) =
    mem (soaAddr base cap c1 i1)
```

**`BlazeLir.pic_devirt_guard_refinement`** (`BlazeLir.Refinement`, `packages/proofs`): Guarded monomorphic PIC devirtualization is observationally identical to the indirect vtable call for all inputs when the expected vtable resolves to the direct callee.

```lean
theorem pic_devirt_guard_refinement
    (resolve : VTableId → FnId)
    (evalFn : FnId → BitVec 64 → Outcome (BitVec 64))
    (expectedVt : VTableId) (directFn : FnId)
    (hres : resolve expectedVt = directFn)
    (vt : VTableId) (x : BitVec 64) :
    picDevirtMono resolve evalFn expectedVt directFn vt x =
    callIndirect resolve evalFn vt x
```

**`BlazeLir.pic_devirt_bimorphic_refinement`** (`BlazeLir.Refinement`, `packages/proofs`): Guarded bimorphic two-entry PIC devirtualization is observationally identical to the indirect call for all inputs.

```lean
theorem pic_devirt_bimorphic_refinement
    (resolve : VTableId → FnId)
    (evalFn : FnId → BitVec 64 → Outcome (BitVec 64))
    (vt1 : VTableId) (fn1 : FnId) (vt2 : VTableId) (fn2 : FnId)
    (hres1 : resolve vt1 = fn1) (hres2 : resolve vt2 = fn2)
    (vt : VTableId) (x : BitVec 64) :
    picDevirtBi resolve evalFn vt1 fn1 vt2 fn2 vt x =
    callIndirect resolve evalFn vt x
```

**`BlazeLir.egraph_add_zero`** (`BlazeLir.Refinement`, `packages/proofs`): E-graph algebraic identity: x + 0 = x on 64-bit bitvectors.

```lean
theorem egraph_add_zero (x : BitVec 64) : x + 0#64 = x
```

**`BlazeLir.egraph_xor_self`** (`BlazeLir.Refinement`, `packages/proofs`): E-graph algebraic identity: x ^ x = 0 on 64-bit bitvectors.

```lean
theorem egraph_xor_self (x : BitVec 64) : x ^^^ x = 0#64
```

**`BlazeLir.egraph_add_assoc_const`** (`BlazeLir.Refinement`, `packages/proofs`): E-graph constant reassociation: (x + c1) + c2 = x + (c1 + c2) on 64-bit bitvectors.

```lean
theorem egraph_add_assoc_const (x c1 c2 : BitVec 64) :
    (x + c1) + c2 = x + (c1 + c2)
```

**`BlazeLir.egraph_sub_const_reassoc`** (`BlazeLir.Refinement`, `packages/proofs`): E-graph subtraction reassociation: (x - c1) - c2 = x - (c1 + c2) on 64-bit bitvectors.

```lean
theorem egraph_sub_const_reassoc (x c1 c2 : BitVec 64) :
    (x - c1) - c2 = x - (c1 + c2)
```

**`BlazeLir.egraph_add_sub_cancel`** (`BlazeLir.Refinement`, `packages/proofs`): E-graph cancellation: x + (y - x) = y on 64-bit bitvectors.

```lean
theorem egraph_add_sub_cancel (x y : BitVec 64) :
    x + (y - x) = y
```

**`BlazeLir.egraph_add_neg_self`** (`BlazeLir.Refinement`, `packages/proofs`): E-graph negation cancellation: x + (-x) = 0 on all 64-bit bitvectors including i64::MIN.

```lean
theorem egraph_add_neg_self (x : BitVec 64) :
    x + (-x) = 0#64
```

**`BlazeLir.egraph_mul_3_5_9_shift_add`** (`BlazeLir.Refinement`, `packages/proofs`): E-graph strength reduction: multiplying by 3, 5, or 9 equals (x << k) + x for k in {1, 2, 3}.

```lean
theorem egraph_mul_3_5_9_shift_add (x : BitVec 64) :
    x * 3#64 = x + (x <<< 1) ∧
    x * 5#64 = x + (x <<< 2) ∧
    x * 9#64 = x + (x <<< 3)
```

**`BlazeLir.egraph_rotl_or_eq_add`** (`BlazeLir.Refinement`, `packages/proofs`): E-graph rotate fusion: (x << k) | (x >>> (64 - k)) equals (x << k) + (x >>> (64 - k)) for 0 < k < 64.

```lean
theorem egraph_rotl_or_eq_add (x : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    (x <<< k) ||| (x >>> (64 - k)) = (x <<< k) + (x >>> (64 - k))
```

**`BlazeLir.egraph_u4_mask_idempotent`** (`BlazeLir.Refinement`, `packages/proofs`): Sub-byte unsigned u4 masking (& 0xF) is idempotent on 64-bit bitvectors.

```lean
theorem egraph_u4_mask_idempotent (x : BitVec 64) :
    mask4 (mask4 x) = mask4 x
```

**`BlazeLir.egraph_i4_sext_idempotent`** (`BlazeLir.Refinement`, `packages/proofs`): Sub-byte signed i4 sign extension from 4 bits to 64 bits is idempotent.

```lean
theorem egraph_i4_sext_idempotent (x : BitVec 64) :
    sext4 (sext4 x) = sext4 x
```

**`BlazeLir.egraph_trunc_zext_roundtrip`** (`BlazeLir.Refinement`, `packages/proofs`): Zero-extending a 32-bit bitvector to 64 bits and truncating back to 32 bits is the identity.

```lean
theorem egraph_trunc_zext_roundtrip (x : BitVec 8) :
    (x.zeroExtend 64).truncate 8 = x
```

**`BlazeLir.poison_gvn_counterexample`** (`BlazeLir.Refinement`, `packages/proofs`): Constructive counterexample proving that GVN-replacing a flagless add with a dominating nuw add without stripping NUW violates Alive2 refinement on wrapping inputs (u64::MAX, 1).

```lean
theorem poison_gvn_counterexample :
    ∃ a b : BitVec 64, ¬ Refines (evalAddPlain a b) (evalAddNuw a b)
```

## V10

**`BlazeDiff.diff_correct`** (`BlazeDiff.Correct`, `packages/proofs/analysis`): The meaning of diff c x e is the derivative of the meaning of e in variable x, wherever every node is inside its rule's domain.

```lean
theorem diff_correct (c : ℝ) (env : ℕ → ℝ) (x : ℕ) (e : Expr) (h : DiffAt env x e) :
    HasDerivAt (fun t => e.eval (Function.update env x t)) ((diff c x e).eval env) (env x)
```

**`BlazeDiff.gradient_correct`** (`BlazeDiff.Correct`, `packages/proofs/analysis`): Each entry of the gradient is the partial derivative in its variable.

```lean
theorem gradient_correct (c : ℝ) (env : ℕ → ℝ) (vars : List ℕ) (e : Expr)
    (h : ∀ x ∈ vars, DiffAt env x e) :
    ∀ x ∈ vars,
      HasDerivAt (fun t => e.eval (Function.update env x t)) ((diff c x e).eval env) (env x)
```

**`BlazeDiff.jacobian_correct`** (`BlazeDiff.Correct`, `packages/proofs/analysis`): Each entry of the Jacobian is the partial derivative of its root in its variable.

```lean
theorem jacobian_correct (c : ℝ) (env : ℕ → ℝ) (vars : List ℕ) (roots : List Expr)
    (h : ∀ e ∈ roots, ∀ x ∈ vars, DiffAt env x e) :
    ∀ e ∈ roots, ∀ x ∈ vars,
      HasDerivAt (fun t => e.eval (Function.update env x t)) ((diff c x e).eval env) (env x)
```

**`BlazeDiff.hessian_entry_correct`** (`BlazeDiff.Correct`, `packages/proofs/analysis`): Differentiating a derivative again gives the second partial derivative, where the first derivative is inside the rules' domains.

```lean
theorem hessian_entry_correct (c : ℝ) (env : ℕ → ℝ) (x y : ℕ) (e : Expr)
    (h : DiffAt env y (diff c x e)) :
    HasDerivAt (fun t => (diff c x e).eval (Function.update env y t))
      ((diff c y (diff c x e)).eval env) (env y)
```

**`BlazeDiff.abs_tangent_at_kink`** (`BlazeDiff.Kink`, `packages/proofs/analysis`): At 0 the generated tangent of abs is the argument's tangent times the choice.

```lean
theorem abs_tangent_at_kink (c a1 a2 t0 t1 t2 o : ℝ) (n : Blaze.I32) (p : Prop) :
    P.evalR
      { a0
```

**`BlazeDiff.abs_choice_is_subgradient`** (`BlazeDiff.Kink`, `packages/proofs/analysis`): A choice in [-1, 1] is a subgradient of the absolute value at 0.

```lean
theorem abs_choice_is_subgradient (c : ℝ) (h1 : -1 ≤ c) (h2 : c ≤ 1) (y : ℝ) :
    |(0 : ℝ)| + c * (y - 0) ≤ |y|
```

**`BlazeDiff.min_tangent_at_tie`** (`BlazeDiff.Kink`, `packages/proofs/analysis`): At a tie the generated tangent of min is c * t0 + (1 - c) * t1.

```lean
theorem min_tangent_at_tie (c a a2 t0 t1 t2 o : ℝ) (n : Blaze.I32) (p : Prop) :
    P.evalR
      { a0
```

**`BlazeDiff.max_tangent_at_tie`** (`BlazeDiff.Kink`, `packages/proofs/analysis`): At a tie the generated tangent of max is c * t0 + (1 - c) * t1.

```lean
theorem max_tangent_at_tie (c a a2 t0 t1 t2 o : ℝ) (n : Blaze.I32) (p : Prop) :
    P.evalR
      { a0
```

**`BlazeDiff.max_choice_is_subgradient`** (`BlazeDiff.Kink`, `packages/proofs/analysis`): A choice in [0, 1] is a subgradient of max at a tie.

```lean
theorem max_choice_is_subgradient (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (a u v : ℝ) :
    max a a + (c * (u - a) + (1 - c) * (v - a)) ≤ max u v
```

**`BlazeDiff.min_choice_is_supergradient`** (`BlazeDiff.Kink`, `packages/proofs/analysis`): A choice in [0, 1] is a supergradient of min at a tie.

```lean
theorem min_choice_is_supergradient (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (a u v : ℝ) :
    min u v ≤ min a a + (c * (u - a) + (1 - c) * (v - a))
```

**`BlazeDiff.sqrt_tangent_at_kink`** (`BlazeDiff.Kink`, `packages/proofs/analysis`): At 0 the generated tangent of sqrt is the choice times the argument's tangent (a convention: there is no subgradient).

```lean
theorem sqrt_tangent_at_kink (c a1 a2 t0 t1 t2 o : ℝ) (n : Blaze.I32) (p : Prop) :
    P.evalR
      { a0
```

**`BlazeDiff.select_tangent`** (`BlazeDiff.Kink`, `packages/proofs/analysis`): The generated tangent of select is its taken arm's tangent.

```lean
theorem select_tangent (c a0 a1 a2 t0 t1 t2 o : ℝ) (n : Blaze.I32) (p : Prop) :
    P.evalR
      { a0
```

**`BlazeDiff.rewrites_sound`** (`BlazeDiff.RewriteProofs`, `packages/proofs/analysis`): Every fast_math rewrite of the simplifier is an identity over the reals under its stated condition.

```lean
theorem rewrites_sound : Rewrite.AllSound
```

## V11

**`Blaze.Mir.execStmt_putFar`** (`Blaze.Mir.Opt.SlotExecFar`, `packages/proofs`): A statement does the same whatever a slot of a frame that is not running holds, when no pointer in memory is into it.

```lean
theorem execStmt_putFar {B : FnId → Local → Prop} {g : List (Nat × FnId)} {f l : Nat}
    (adts : List AdtDecl) {st : State} (h : HidesFar B g f l st) (sl : Slot) (fn : FnId)
    (hfn : st.topFn = fn) :
    ∀ (s : Statement), StmtFine B fn s →
      execStmt adts (st.put f l sl) s =
        Outcome.map (fun x => State.put x f l sl) (execStmt adts st s)
  | Statement.assign p rv, hB =>
    Outcome.bind_commutes_map (evalRvalue_putFar adts h sl rv) (fun r hr =>
      have hr2 : HidesFar B g f l r.2
```

**`Blaze.Mir.execStmt_puts`** (`Blaze.Mir.Opt.Puts`, `packages/proofs`): A statement does the same through a list of replaced slots, each hidden and of another frame or of a local the statement does not mention.

```lean
theorem execStmt_puts {B : FnId → Local → Prop} {g : List (Nat × FnId)} (adts : List AdtDecl)
    (fn : FnId) (s : Statement) (hB : StmtFine B fn s) :
    ∀ (reps : List Rep) (st : State), OkAt B g st → st.topFn = fn →
      (∀ (r : Rep), r ∈ reps → RepOk B g st.top s r) →
        execStmt adts (puts st reps) s =
          Outcome.map (fun x => puts x reps) (execStmt adts st s)
  | [], st, _, _, _ => (Outcome.map_same (execStmt adts st s)).symm
  | r :: rest, st, hs, hfn, hreps => by
    have hr : RepOk B g st.top s r
```

**`Blaze.Mir.execStmt_absorb`** (`Blaze.Mir.Opt.Puts`, `packages/proofs`): A statement through a list of replaced slots gives its state with the slots it did not store to replaced: a store to a whole replaced local forgets it.

```lean
theorem execStmt_absorb {B : FnId → Local → Prop} {g : List (Nat × FnId)} (adts : List AdtDecl)
    (fn : FnId) (s : Statement) (hB : StmtFine B fn s) (top : Nat) :
    ∀ (reps : List Rep) (st : State), OkAt B g st → st.topFn = fn → st.top = top →
      (∀ (r : Rep), r ∈ reps → RepFits B g top s r) →
        execStmt adts (puts st reps) s =
          Outcome.map (fun x => puts x (keepReps top s reps)) (execStmt adts st s)
  | [], st, _, _, _, _ => (Outcome.map_same (execStmt adts st s)).symm
  | r :: rest, st, hs, hfn, htop, hreps => by
    have hr : RepFits B g top s r
```

**`Blaze.Mir.Opt.stmtLive_dead`** (`Blaze.Mir.Opt.Liveness`, `packages/proofs`): Under a liveness certificate the check accepts, a local dead before a statement is stored to whole by it, or is not mentioned and is dead after it.

```lean
theorem stmtLive_dead (n : Nat) (before after : List Local) (s : Statement) (l : Local)
    (h : stmtLive n before after s = true) (hl : l < n) (hd : has l before = false) :
    isOverwrite l s = true ∨ (stmtFine l s = true ∧ has l after = false)
```

**`Blaze.Mir.ret_puts`** (`Blaze.Mir.Opt.PutsTerm`, `packages/proofs`): A return through a list of replaced slots: the entries that are the destination's whole slot leave the list, and those of the frame that returned replace nothing.

```lean
theorem ret_puts (st : State) (c : Frame) (rest : List Frame) (hsk : st.skel = c :: rest)
    (hpos : ¬ c.id = 0) (hu : ∀ (x : Frame), x ∈ rest → ¬ x.id = c.id) (reps : List Rep)
    (h0 : ∀ (r : Rep), r ∈ reps → Off r.1 r.2.1 { frame
```

**`Blaze.Mir.callOn_puts`** (`Blaze.Mir.Opt.PutsTerm`, `packages/proofs`): A call through a list of replaced slots: entering a function keeps the list, and an intrinsic's write of its destination forgets the entries that are its whole slot.

```lean
theorem callOn_puts (sig : FnId → Option FnSig) (reps : List Rep) (st : State)
    (args : List Value) (dest : Pointer) (target : Option BlockId)
    (hnext : ∀ (r : Rep), r ∈ reps → ¬ r.1 = st.next)
    (hargs : ∀ (p : Pointer), Value.ref p ∈ args → ∀ (r : Rep), r ∈ reps → Off r.1 r.2.1 p)
    (hd : ∀ (r : Rep), r ∈ reps → atPtr dest r = true ∨ Off r.1 r.2.1 dest) :
    ∀ (callee : Callee),
      callOn sig (puts st reps) callee args dest target =
        Outcome.map (Next.map (fun x => puts x (callReps callee dest reps)))
          (callOn sig st callee args dest target)
  | Callee.fn id => by
    simp only [callOn]
    cases hs : sig id with
    | none => rfl
    | some s => exact enter_puts id s args dest target reps st hnext
  | Callee.intrinsic i =>
    Outcome.bind_commutes
      (Intrinsic.eval_same st (puts st reps) i args (fun p m => read_puts reps st p (hargs p m)))
      (fun v _ =>
        Outcome.bind_commutes_map (write_puts dest v reps st hd) (fun st1 _ =>
          jump?_puts (dropAt dest reps) st1 target))

/-! Returns: the running frame goes, and its entries replace nothing. -/

def dropTop : List Frame → List Frame
  | [] => []
  | _ :: rest => rest

/-- The state without its running frame. -/
def State.pop (st : State) : State
```

**`Blaze.Mir.run_refines_rel`** (`Blaze.Mir.Opt.RemoveOverwritten`, `packages/proofs`): When from related states the source's step is undefined or the two programs' steps are related, every run of the target refines the source's run from a related state.

```lean
theorem run_refines_rel (src tgt : Program) (R : State → State → Prop)
    (hstep : ∀ (s t : State), R s t →
      (∃ why, step src s = Outcome.undefined why) ∨ StepRel R (step src s) (step tgt t)) :
    ∀ (fuel : Nat) (s t : State), R s t → (run tgt fuel t).Refines (run src fuel s)
```

**`Blaze.Mir.Opt.removeDead_refines`** (`Blaze.Mir.Opt.RemoveDead`, `packages/proofs`): Global dead-store elimination under a liveness certificate the check accepts refines the program: every run is the program's, unless the program's is undefined, from every state the borrow invariant holds of whose frames are ordered.

```lean
theorem removeDead_refines (cert : List (List (List (List Local))))
    (borrowed : Body → Local → Bool) (prog : Program) (hlive : checkLiveness prog cert = true)
    (hb : checkBorrows borrowed prog = true) (fuel : Nat) (st : State)
    (hinv : ∃ g, Borrows (BorrowedIn borrowed prog) g st) (hord : Ordered st.skel) :
    (run (removeDead cert borrowed prog) fuel st).Refines (run prog fuel st)
```

**`Blaze.Mir.Opt.removeDead_call`** (`Blaze.Mir.Opt.RemoveDead`, `packages/proofs`): Global dead-store elimination refines every call whose base slots and arguments have pointers into frame 0 only.

```lean
theorem removeDead_call (cert : List (List (List (List Local))))
    (borrowed : Body → Local → Bool) (prog : Program) (hlive : checkLiveness prog cert = true)
    (hb : checkBorrows borrowed prog = true) (fuel : Nat) (id : FnId) (base : List Slot)
    (args : List Value) (hbase : SlotsOk (PtrOk (BorrowedIn borrowed prog) []) base)
    (hargs : ∀ (v : Value), v ∈ args → Value.Ok (PtrOk (BorrowedIn borrowed prog) []) v) :
    ((removeDead cert borrowed prog).call fuel id base args).Refines
      (prog.call fuel id base args)
```

**`Blaze.Mir.Opt.removeDeadStoresChecked_preserves`** (`Blaze.Mir.Opt.Witness`, `packages/proofs`): Global dead-store elimination with its certificate is a rewrite of the witness validator: it keeps every call that ends, and not in undefined behaviour, whose base slots and arguments have pointers into frame 0 only.

```lean
theorem removeDeadStoresChecked_preserves (cert : List (List (List (List Local)))) :
    PreservesWhen FrameZero (removeDeadStoresChecked cert)
```

## V13

**`blaze_core.busy.next_is_bounded.spec.proof`** (`BlazeCore.Busy`, `packages/proofs`): The statement generated from blaze-core's theorem function next_is_bounded holds of its model: for every number of tries and every time waited, busy::next does not panic and its wait is positive, at most the cap and at most what is left of the bound (so the waits of an exec that met ETXTBSY end, on the bound exactly).

```lean
theorem blaze_core.busy.next_is_bounded.spec.proof :
    blaze_core.busy.next_is_bounded.spec.statement
```

**`blaze_core.busy.next_is_the_doubling_schedule.spec.proof`** (`BlazeCore.Busy`, `packages/proofs`): The statement generated from blaze-core's theorem function next_is_the_doubling_schedule holds of its model: for every number of tries and every time waited, busy::next (one shift) gives the wait of busy::doubling (the loop that doubles and caps), which returns.

```lean
theorem blaze_core.busy.next_is_the_doubling_schedule.spec.proof :
    blaze_core.busy.next_is_the_doubling_schedule.spec.statement
```

## V14

**`blaze_core.world.clock.a_timer_never_fires_early.spec.proof`** (`BlazeCore.World.Clock`, `packages/proofs`): The statement generated from blaze-core's theorem function a_timer_never_fires_early holds of its model: for every clock, wait and reading, a timer the clock world allows fired waited at least its time (or its deadline did not fit a u64 and the reading is the last there is), the clock after the reading allows none before it, and nothing overflows or panics.

```lean
theorem blaze_core.world.clock.a_timer_never_fires_early.spec.proof :
    blaze_core.world.clock.a_timer_never_fires_early.spec.statement
```

**`BlazeCore.World.DiskAllows.allows_orders`** (`BlazeCore.World.DiskAllows`, `packages/proofs`): In the checked-in model of disk.rs, a cut `Disk::allows` accepts has one share per file, and if it keeps, whole or in part, a change of any file made after a barrier of any file completed, it keeps whole every change that barrier covers.

```lean
theorem allows_orders (fuel : Nat) (d : Disk) (cut : Slice Kept)
    (h : 73786976294838206464 ≤ fuel) (H : Disk.allows fuel d cut = Result.ok true) :
    cut.val.length = d.files.val.length ∧
      ∀ j1 (h1 : j1 < d.files.val.length) (h1c : j1 < cut.val.length)
        j2 (h2 : j2 < d.files.val.length) (h2c : j2 < cut.val.length),
        ∀ b ∈ (d.files.val[j1]).barriers.val,
        ∀ c (hc : c < (d.files.val[j2]).changes.val.length),
          c < reachOf d.files.val[j2] cut.val[j2] →
          b.epoch.val < ((d.files.val[j2]).changes.val[c]).epoch.val →
          b.covers.val ≤ (cut.val[j1]).whole.val
```

**`BlazeCore.World.DiskAllows.allows_total`** (`BlazeCore.World.DiskAllows`, `packages/proofs`): `Disk::allows` neither panics nor runs out of fuel, for every disk and every cut.

```lean
theorem allows_total (fuel : Nat) (d : Disk) (cut : Slice Kept)
    (h : 73786976294838206464 ≤ fuel) :
    ∃ b, Disk.allows fuel d cut = Result.ok b
```

**`BlazeCore.World.DiskBytes.cut_appended`** (`BlazeCore.World.DiskBytes`, `packages/proofs`): Of the disk world's model: a crash cuts a file within the bounds whose changes not synced are all appends, by any share that fits it, to a prefix of what it read as that begins with all its durable bytes; the file keeps its name and has no change and nothing to undo left.

```lean
theorem cut_appended (fuel : Nat) (f : File) (k : Kept) (hs : Small f) (ha : AllAppend f)
    (hfits : File.fits f k = Result.ok true) (hfuel : 73786976294838206464 ≤ fuel) :
    ∃ f', File.cut fuel f k = Result.ok f' ∧ f'.name = f.name ∧ f'.changes.val = [] ∧
      f'.undo = none ∧ f.durable.val <+: f'.durable.val ∧
      f'.durable.val <+: f.durable.val ++ appended f
```

**`BlazeCore.World.DiskBytes.cut_synced`** (`BlazeCore.World.DiskBytes`, `packages/proofs`): Of the disk world's model: a share that fits a file with no change not synced keeps nothing and tears nothing, and the crash leaves the file's durable bytes and name as they were.

```lean
theorem cut_synced (fuel : Nat) (f : File) (k : Kept) (hs : Small f) (hc : f.changes.val = [])
    (hfits : File.fits f k = Result.ok true) (hfuel : 73786976294838206464 ≤ fuel) :
    k.whole.val = 0 ∧ k.torn = Torn.Nothing ∧
      ∃ f', File.cut fuel f k = Result.ok f' ∧ f'.durable.val = f.durable.val ∧
        f'.name = f.name ∧ f'.changes.val = [] ∧ f'.undo = none
```

**`BlazeCore.World.DiskBytes.sync_all`** (`BlazeCore.World.DiskBytes`, `packages/proofs`): Of the disk world's model: a sync that covers every change of a file within the bounds, whatever kinds they are, leaves no change and nothing to undo, and its durable bytes are what the file read as.

```lean
theorem sync_all (fuel : Nat) (f : File) (covers : Usize) (hs : Small f)
    (hall : (f.changes.val.length : Int) ≤ covers.val) (hfuel : 73786976294838206464 ≤ fuel) :
    ∃ r v, File.sync fuel f covers = Result.ok r ∧ File.contents fuel f = Result.ok v ∧
      r.changes.val = [] ∧ r.undo = none ∧ r.name = f.name ∧ r.durable.val = v.val
```

**`blaze_core.world.disk.a_crash_keeps_what_a_barrier_ordered.spec.proof`** (`BlazeCore.World.Disk`, `packages/proofs`): The statement generated from blaze-core's theorem function a_crash_keeps_what_a_barrier_ordered holds of its model: from every well-formed disk within the bounds, after a barrier of a file that covers all its changes and then an append to any file, a cut a crash is allowed to make that keeps any part of that append keeps whole every change the barrier covered; and nothing panics or fails to end.

```lean
theorem blaze_core.world.disk.a_crash_keeps_what_a_barrier_ordered.spec.proof :
    blaze_core.world.disk.a_crash_keeps_what_a_barrier_ordered.spec.statement
```

**`blaze_core.world.disk.a_crash_cuts_an_appended_file_to_a_prefix.spec.proof`** (`BlazeCore.World.Disk`, `packages/proofs`): The statement generated from blaze-core's theorem function a_crash_cuts_an_appended_file_to_a_prefix holds of its model: from every well-formed disk within the bounds, a file whose changes not synced are all appends and that no crash may undo is, after every cut a crash is allowed to make, still there, begins with all its durable bytes and is a prefix of what it read as; and nothing panics or fails to end.

```lean
theorem blaze_core.world.disk.a_crash_cuts_an_appended_file_to_a_prefix.spec.proof :
    blaze_core.world.disk.a_crash_cuts_an_appended_file_to_a_prefix.spec.statement
```

**`blaze_core.world.disk.a_crash_keeps_a_synced_file.spec.proof`** (`BlazeCore.World.Disk`, `packages/proofs`): The statement generated from blaze-core's theorem function a_crash_keeps_a_synced_file holds of its model: from every well-formed disk within the bounds, once a sync of a file that covers all its changes has completed, after every cut a crash is allowed to make the file is there and reads as it did, whatever undone writes and renames of other files are put back; and nothing panics or fails to end.

```lean
theorem blaze_core.world.disk.a_crash_keeps_a_synced_file.spec.proof :
    blaze_core.world.disk.a_crash_keeps_a_synced_file.spec.statement
```

**`blaze_core.world.asks.a_synced_append_survives_a_crash.spec.proof`** (`BlazeCore.World.Asks`, `packages/proofs`): The statement generated from blaze-core's theorem function a_synced_append_survives_a_crash holds of its model, the disk world with effects in flight: from every well-formed disk within the bounds with nothing in flight, bytes are appended to a file and told done, a sync of the file is asked, and while it is in flight more is appended to the file (done or failed part way) and other syncs of it are asked and told, in any order and with any answers the world allows; once the first sync is told, after every crash the world allows the file is there and begins with everything it read as when that sync was asked; and nothing panics or fails to end.

```lean
theorem blaze_core.world.asks.a_synced_append_survives_a_crash.spec.proof :
    blaze_core.world.asks.a_synced_append_survives_a_crash.spec.statement
```

## V16

**`blaze_core.wait.retry.a_retry_waits_what_is_left.spec.proof`** (`BlazeCore.Wait.Retry`, `packages/proofs`): The statement generated from blaze-core's theorem function a_retry_waits_what_is_left holds of its model: from every state of a blocking wait and every reading of the clock after a call that was not ready, the wait ends exactly when its deadline has passed at that reading, and where it goes on the next call is given what is left of the deadline at that reading, never an earlier timeout; and nothing panics.

```lean
theorem blaze_core.wait.retry.a_retry_waits_what_is_left.spec.proof :
    blaze_core.wait.retry.a_retry_waits_what_is_left.spec.statement
```

**`blaze_core.wait.retry.a_stopped_clock_ends_the_wait.spec.proof`** (`BlazeCore.Wait.Retry`, `packages/proofs`): The statement generated from blaze-core's theorem function a_stopped_clock_ends_the_wait holds of its model: from every state of a blocking wait, 65,536 calls in a row that return not ready with the clock at or before the wait's last reading do not all say again: the deadline passes or the wait fails, naming the clock.

```lean
theorem blaze_core.wait.retry.a_stopped_clock_ends_the_wait.spec.proof :
    blaze_core.wait.retry.a_stopped_clock_ends_the_wait.spec.statement
```

**`blaze_core.wait.retry.a_wait_ends_by_its_deadline.spec.proof`** (`BlazeCore.Wait.Retry`, `packages/proofs`): The statement generated from blaze-core's theorem function a_wait_ends_by_its_deadline holds of its model: for every start, deadline or none, event or none, lateness and list of answers, the real retry loop (drive), its calls answered from the list, each answer one the blocking call's world allows (interrupted, woken for nothing or timed out early at any moment before the event, read up to the lateness after), does not fail or panic, ends at most the lateness past its deadline, says the deadline passed only at a reading that has passed it and never where the event came the lateness or more before it, and with no deadline ends only ready.

```lean
theorem blaze_core.wait.retry.a_wait_ends_by_its_deadline.spec.proof :
    blaze_core.wait.retry.a_wait_ends_by_its_deadline.spec.statement
```

**`blaze_core.wait.reaping.a_reaped_child_is_reported.spec.proof`** (`BlazeCore.Wait.Reaping`, `packages/proofs`): The statement generated from blaze-core's theorem function a_reaped_child_is_reported holds of its model: for a child that runs or has exited with any status, every moment its exit comes relative to the reap's calls (between the first look and the wait, during the wait, or never), the kernel told the exit or the deadline where both come in one wait, and every deadline or none, the real reap against the children's world never fails, reports a child it reaped with the status it exited with and leaves it reaped, and where it ends at its deadline there was one, the child is not reaped and had not exited when the wait began.

```lean
theorem blaze_core.wait.reaping.a_reaped_child_is_reported.spec.proof :
    blaze_core.wait.reaping.a_reaped_child_is_reported.spec.statement
```

## V17

**`Blaze.Threads.two_ends`** (`Blaze.ThreadsAuto`, `packages/proofs`): The induction principle for two threads run by a schedule (Blaze.Threads.two): an invariant over the two threads' remaining programs, the shared world and the schedule steps left, which every step of either thread with any pick of the world's keeps, gives, for every schedule, that the run ends and how each thread stood satisfies what the invariant gives with no step left.

```lean
theorem two_ends {α β : Type} (Inv : Nat → Prog α → Prog β → World → Prop)
    (first : ∀ n a b w pick, Inv (n + 1) a b w → Advance 1 pick a w (fun a' w' => Inv n a' b w'))
    (second : ∀ n a b w pick, Inv (n + 1) a b w → Advance 2 pick b w (fun b' w' => Inv n a b' w'))
    (Post : Ended α → Ended β → World → Prop)
    (last : ∀ a b w, Inv 0 a b w →
      ∃ ea eb w', (two [] a b).exec w = .ok ((ea, eb), w') ∧ Post ea eb w')
    (schedule : List Step) (a : Prog α) (b : Prog β) (w : World)
    (h : Inv schedule.length a b w) :
    ∃ ea eb w', (two schedule a b).exec w = .ok ((ea, eb), w') ∧ Post ea eb w'
```

**`Blaze.Tests.ThreadsPark.no_unpark_is_lost`** (`Blaze.Tests.ThreadsParkProof`, `packages/proofs`): Of a park and an unpark on one word ordered as packages/core/src/wait/parking.rs orders their atomics, written by hand as programs over Blaze.Threads (a futex wait and wake, a compare-and-swap, a swap): for every schedule of the two threads and every pick of the world's (spurious returns, timeouts), no run ends with the unpark returned and the park asleep with no wake coming; where both returned the token was taken once and the word is empty, or the park left at its timeout before the token came and it is still there; and a park with no time limit returns only with a token.

```lean
theorem no_unpark_is_lost (timed : Bool) (schedule : List Step) :
    ∃ fuel parked unparked last,
      (run park fuel timed schedule).value = .ok (parked, unparked, last) ∧
      -- the unpark returned: the park is not asleep with no wake coming
      (unparked = .Done () → parked ≠ .Asleep) ∧
      -- both returned: the token was taken once, or the park left at its timeout before it came and it is still there
      (∀ took, parked = .Done took → unparked = .Done () →
          (took = true ∧ last.val = EMPTY.val) ∨ (took = false ∧ timed = true ∧ last.val = NOTIFIED.val)) ∧
      -- a park with no time limit returns only with a token
      (∀ took, parked = .Done took → timed = false → took = true)
```

**`blaze_core.wait.parking.no_unpark_is_lost.spec.proof`** (`BlazeCore.Wait.Parking`, `packages/proofs`): The statement generated from blaze-core's theorem function no_unpark_is_lost holds of its model, the real park and unpark of wait/parking.rs as programs over shared cells: for every schedule of the two as two threads one atomic operation at a time, every choice of the kernel's (a wait returned for nothing, or told its time ran out where the park has a deadline), every reading of a clock that stands still and every deadline or none, no run ends with the unpark returned and the park asleep with no wake coming; where both returned the park took the token and the word is empty, or it left without it (at its deadline, or because its clock stood still) before the token came and the token is still there; a park says its deadline passed only where it has one; and nothing panics.

```lean
theorem blaze_core.wait.parking.no_unpark_is_lost.spec.proof :
    blaze_core.wait.parking.no_unpark_is_lost.spec.statement
```

**`blaze_core.wait.parking.a_park_left_alone_returns_or_sleeps.spec.proof`** (`BlazeCore.Wait.ParkingTime`, `packages/proofs`): The statement generated from the theorem function a_park_left_alone_returns_or_sleeps holds of the models of the real park and unpark on the kernel whose wait has a deadline and the world's clock: after every schedule of the two over one word (empty or holding a token), every script of clock readings, every choice of the kernel's and every deadline or none, eight more steps of the park alone with the kernel quiet leave it returned or asleep, never running (31 reachable states; the longest run alone is six steps).

```lean
theorem blaze_core.wait.parking.a_park_left_alone_returns_or_sleeps.spec.proof :
    blaze_core.wait.parking.a_park_left_alone_returns_or_sleeps.spec.statement
```

**`blaze_core.wait.parking.a_park_keeps_its_deadline.spec.proof`** (`BlazeCore.Wait.ParkingDeadline`, `packages/proofs`): The statement generated from the theorem function a_park_keeps_its_deadline holds of the models of the real park and unpark on the kernel whose wait has a deadline and the world's clock: for every schedule, every script of clock readings, every choice of the kernel's and every deadline or none, a park that says its deadline passed has one and the clock when the schedule ends is at or past it, and a park asleep when the schedule ends has a deadline the clock has not reached.

```lean
theorem blaze_core.wait.parking.a_park_keeps_its_deadline.spec.proof :
    blaze_core.wait.parking.a_park_keeps_its_deadline.spec.statement
```

**`blaze_core.wait.parking.a_park_is_ready_exactly_for_a_token.spec.proof`** (`BlazeCore.Wait.ParkingToken`, `packages/proofs`): The statement generated from the theorem function a_park_is_ready_exactly_for_a_token holds of the models of the real park and unpark on the timed kernel and the world's clock: for every schedule, script of clock readings, choice of the kernel's and deadline, a token waiting as the park begins is taken (the park is never asleep, and where it returned it said Ready), and a park with no token and no step of the unpark's never says Ready.

```lean
theorem blaze_core.wait.parking.a_park_is_ready_exactly_for_a_token.spec.proof :
    blaze_core.wait.parking.a_park_is_ready_exactly_for_a_token.spec.statement
```

**`blaze_core.handoff.no_hand_back_is_missed.spec.proof`** (`BlazeCore.Handoff`, `packages/proofs`): The statement generated from the theorem function no_hand_back_is_missed holds of the models of the real Wake::wake and Wake::drain in the weak-memory world (Prog.valueWeak): a sender's relaxed store of its slot and its wake, the driver's drain and its relaxed read of the slot, as two threads on every schedule and with every value each read may see under its ordering: where both returned, the driver saw the slot or the sender was told to wake it. The first theorem of blaze's code against weak memory.

```lean
theorem blaze_core.handoff.no_hand_back_is_missed.spec.proof :
    blaze_core.handoff.no_hand_back_is_missed.spec.statement
```

**`BlazeCore.HandoffModel.no_hand_back_is_missed`** (`BlazeCore.HandoffModel`, `packages/proofs`): The same of a hand-written model of the two threads whose swaps' ordering is a parameter, at AcqRel; with Relaxed the file has the run, by evaluation, in which a hand-back is missed (the control).

```lean
theorem no_hand_back_is_missed (schedule : List Step) (flagged : Bool) :
    (hands .AcqRel schedule flagged).valueWeak = .ok true
```

## V18

**`BlazeAarch64.decode_encInst`** (`BlazeAarch64.Encode`, `packages/proofs`): Every 32-bit AArch64 encoder mirroring crates/blaze-emit/src/enc.rs round-trips losslessly through the Armv8-A binary decoder.

```lean
theorem decode_encInst (inst : ArmInst) : decode (encInst inst) = some inst
```

**`BlazeAarch64.subs_sets_nzcv_exact`** (`BlazeAarch64.Encode`, `packages/proofs`): 64-bit SUBS computes x - y and sets PSTATE.NZCV according to Armv8-A AddWithCarry(x, ~y, 1).

```lean
theorem subs_sets_nzcv_exact (x y : BitVec 64) :
    (addWithCarry x (~~~y) true).1 = x - y ∧
    (addWithCarry x (~~~y) true).2.n = (x - y).msb ∧
    ((addWithCarry x (~~~y) true).2.z = true ↔ x = y) ∧
    ((addWithCarry x (~~~y) true).2.c = true ↔ y.toNat ≤ x.toNat) ∧
    ((addWithCarry x (~~~y) true).2.v = true ↔ (x - y).toInt ≠ x.toInt - y.toInt)
```

**`BlazeAarch64.cmp_lt_unsigned_iff_lo`** (`BlazeAarch64.Encode`, `packages/proofs`): After CMP x, y, condition LO holds iff x < y unsigned across all 64-bit values.

```lean
theorem cmp_lt_unsigned_iff_lo (x y : BitVec 64) :
    Cond.eval .lo (addWithCarry x (~~~y) true).2 = true ↔ x.toNat < y.toNat
```

**`BlazeAarch64.cmp_ge_unsigned_iff_hs`** (`BlazeAarch64.Encode`, `packages/proofs`): After CMP x, y, condition HS holds iff x >= y unsigned across all 64-bit values.

```lean
theorem cmp_ge_unsigned_iff_hs (x y : BitVec 64) :
    Cond.eval .hs (addWithCarry x (~~~y) true).2 = true ↔ y.toNat ≤ x.toNat
```

**`BlazeAarch64.cmp_eq_iff_eq`** (`BlazeAarch64.Encode`, `packages/proofs`): After CMP x, y, condition EQ holds iff x = y across all 64-bit values.

```lean
theorem cmp_eq_iff_eq (x y : BitVec 64) :
    Cond.eval .eq (addWithCarry x (~~~y) true).2 = true ↔ x = y
```

**`BlazeAarch64.cmp_lt_signed_iff_lt`** (`BlazeAarch64.Encode`, `packages/proofs`): After CMP x, y, condition LT holds iff x < y in 64-bit two's complement, including i64::MIN and i64::MAX boundaries.

```lean
theorem cmp_lt_signed_iff_lt (x y : BitVec 64) :
    Cond.eval .lt (addWithCarry x (~~~y) true).2 = true ↔ x.toInt < y.toInt
```

**`BlazeAarch64.cmp_le_signed_iff_le`** (`BlazeAarch64.Encode`, `packages/proofs`): After CMP x, y, condition LE holds iff x <= y in 64-bit two's complement, including i64::MIN and i64::MAX boundaries.

```lean
theorem cmp_le_signed_iff_le (x y : BitVec 64) :
    Cond.eval .le (addWithCarry x (~~~y) true).2 = true ↔ x.toInt ≤ y.toInt
```

**`BlazeAarch64.cmp_gt_signed_iff_gt`** (`BlazeAarch64.Encode`, `packages/proofs`): After CMP x, y, condition GT holds iff x > y in 64-bit two's complement.

```lean
theorem cmp_gt_signed_iff_gt (x y : BitVec 64) :
    Cond.eval .gt (addWithCarry x (~~~y) true).2 = true ↔ y.toInt < x.toInt
```

**`BlazeAarch64.cmp_ge_signed_iff_ge`** (`BlazeAarch64.Encode`, `packages/proofs`): After CMP x, y, condition GE holds iff x >= y in 64-bit two's complement.

```lean
theorem cmp_ge_signed_iff_ge (x y : BitVec 64) :
    Cond.eval .ge (addWithCarry x (~~~y) true).2 = true ↔ y.toInt ≤ x.toInt
```

**`BlazeAarch64.store64_load64_same`** (`BlazeAarch64.SotaRefinement`, `packages/proofs`): Loading 64 little-endian bytes from an address immediately after storing v returns v bit-for-bit.

```lean
theorem store64_load64_same (m : Mem) (a v : BitVec 64) :
    load64 (store64 m a v) a = v
```

**`BlazeAarch64.store64_load64_disjoint`** (`BlazeAarch64.SotaRefinement`, `packages/proofs`): Storing 64 bits at an 8-byte range disjoint from a load address leaves the loaded 64-bit value unchanged.

```lean
theorem store64_load64_disjoint (m : Mem) (a1 a2 v : BitVec 64) (hdisj : Disjoint8 a1 a2) :
    load64 (store64 m a1 v) a2 = load64 m a2
```

**`BlazeAarch64.movz_movk_exact_u64`** (`BlazeAarch64.SotaRefinement`, `packages/proofs`): Executing raw emitted MOVZ + MOVK x 3 words reconstructs any arbitrary 64-bit constant bit-for-bit.

```lean
theorem movz_movk_exact_u64 (s : ArmState) (rd : Reg) (imm : BitVec 64)
    (hrd : rd ≠ XZR)
    (htrap : s.trapped = none)
    (hbti : s.btiActive = false)
    (hcode : CodeMatches s.code s.pc (emitConst64 rd imm)) :
    stepsArch 4 s = some { writeGpr s rd imm with pc
```

**`BlazeAarch64.sota_lir_block_refines_aarch64`** (`BlazeAarch64.SotaRefinement`, `packages/proofs`): CompCert-style forward simulation: executing the raw 32-bit AArch64 words emitted by Sota LIR lowering produces the exact register and memory state of LIR semantics.

```lean
theorem sota_lir_block_refines_aarch64 (ra : VReg → Reg) (blk : List LirOp)
    (ls : LirState) (as : ArmState)
    (hra : ValidAlloc ra)
    (hm : StatesMatch ra ls as)
    (hcode : CodeMatches as.code as.pc (lowerLirBlock ra blk)) :
    ∃ as',
      stepsArch (lowerLirBlock ra blk).length as = some as' ∧
      as'.code = as.code ∧
      as'.pc = as.pc + BitVec.ofNat 64 (4 * (lowerLirBlock ra blk).length) ∧
      StatesMatch ra (execLirBlock blk ls) as'
```

**`BlazeAarch64.regalloc_disjoint_intervals_sound`** (`BlazeAarch64.SotaRefinement`, `packages/proofs`): Disjoint live-interval register coloring (mra.rs) writes the defined virtual register while preserving every other live virtual register bit-for-bit.

```lean
theorem regalloc_disjoint_intervals_sound (iv : VReg → Interval) (ra : VReg → Reg)
    (pos : Nat) (dst : VReg) (val : BitVec 64) (s : ArmState)
    (halloc : DisjointIntervalAlloc iv ra)
    (hdst : LiveAt iv pos dst) :
    readGpr (writeGpr s (ra dst) val) (ra dst) = val ∧
    ∀ v, v ≠ dst → LiveAt iv pos v →
      readGpr (writeGpr s (ra dst) val) (ra v) = readGpr s (ra v)
```

**`BlazeAarch64.aapcs64_callee_saved_preserved`** (`BlazeAarch64.SotaRefinement`, `packages/proofs`): Executing the raw 6-word STP prologue and 6-word LDP epilogue restores SP and all 12 AAPCS64 callee-saved registers (x19..x28, x29, x30) identically.

```lean
theorem aapcs64_callee_saved_preserved (s0 sBody : ArmState)
    (htrap0 : s0.trapped = none) (hbti0 : s0.btiActive = false)
    (hproCode : CodeMatches s0.code s0.pc aapcs64Prologue)
    (htrapB : sBody.trapped = none) (hbtiB : sBody.btiActive = false)
    (hepiCode : CodeMatches sBody.code sBody.pc aapcs64Epilogue)
    (hspB : sBody.sp = s0.sp + (-96#64))
    (hframe : ∀ (sPro : ArmState), stepsArch 6 s0 = some sPro →
      ∀ (off : BitVec 64), off.toNat < 96 →
        sBody.mem (sPro.sp + off) = sPro.mem (sPro.sp + off)) :
    ∃ sPro sEnd,
      stepsArch 6 s0 = some sPro ∧
      stepsArch 6 sBody = some sEnd ∧
      sEnd.sp = s0.sp ∧
      (∀ r, IsCalleeSaved r → readGpr sEnd r = readGpr s0 r)
```

**`BlazeAarch64.aarch64_fuel_terminates`** (`BlazeAarch64.BareMetalSafety`, `packages/proofs`): Any bare-metal AArch64 loop instrumented with SUBS x27, x27, #weight and B.LE trap (weight >= 1) exits or traps in at most initial_fuel + 1 iterations.

```lean
theorem aarch64_fuel_terminates
    (headerPc : BitVec 64) (weight : BitVec 12) (trapOff : BitVec 19) (trapImm : BitVec 16)
    (hw : 1 ≤ weight.toNat)
    (bodyStep : ArmState → LoopBodyResult)
    (hbody : ∀ sF, sF.pc = headerPc + 8#64 → sF.trapped = none → sF.btiActive = false →
      0 < (readGpr sF X27).toInt →
      match bodyStep sF with
      | .exited _ => True
      | .backedge sNext =>
        sNext.pc = headerPc ∧ sNext.trapped = none ∧ sNext.btiActive = false ∧
        sNext.code = sF.code ∧
        0 ≤ (readGpr sNext X27).toInt ∧
        (readGpr sNext X27).toInt ≤ (readGpr sF X27).toInt) :
    ∀ (bound : Nat) (s0 : ArmState),
      s0.pc = headerPc →
      s0.trapped = none →
      s0.btiActive = false →
      0 ≤ (readGpr s0 X27).toInt →
      (readGpr s0 X27).toInt.toNat ≤ bound →
      CodeMatches s0.code headerPc (emitFuelCheck weight trapOff) →
      s0.code (headerPc + 4#64 + branchOff19 trapOff) = some (encBrk trapImm) →
      ∃ (iters : Nat) (sEnd : ArmState),
        iters ≤ bound + 1 ∧
        (sEnd.trapped = some trapImm ∨
         ∃ sF, bodyStep sF = .exited sEnd)
```

**`BlazeAarch64.aarch64_slh_speculative_slice_isolation`** (`BlazeAarch64.BareMetalSafety`, `packages/proofs`): The raw 5-word SLH sequence [CMP; B.HS; CSEL LO; CSDB; LDR] keeps every issued load address strictly inside [base, base + len) both architecturally and under adversarial Spectre v1 branch misprediction.

```lean
theorem aarch64_slh_speculative_slice_isolation
    (st0 : SpecState) (dst base idx len : Reg) (trapOff : BitVec 19) (mispredict : Bool)
    (hidx : idx ≠ XZR) (hbase : base ≠ XZR) (hidx_base : idx ≠ base)
    (htrap : st0.arch.trapped = none)
    (hbti : st0.arch.btiActive = false)
    (htrace0 : st0.trace = [])
    (hlen_pos : 0 < (readGpr st0.arch len).toNat)
    (hno_wrap : (readGpr st0.arch base).toNat + (readGpr st0.arch len).toNat < 2 ^ 64)
    (hcode : CodeMatches st0.arch.code st0.arch.pc (emitSlhLoad64 dst base idx len trapOff)) :
    if !mispredict && decide ((readGpr st0.arch len).toNat ≤ (readGpr st0.arch idx).toNat) then
      ∃ stT, stepsSpec [false, false] st0 = some stT ∧
        stT.arch.pc = st0.arch.pc + 4#64 + branchOff19 trapOff ∧
        stT.trace = []
    else
      ∃ stEnd, stepsSpec [false, mispredict, false, false, false] st0 = some stEnd ∧
        stEnd.csdbSynced = true ∧
        ∀ addr, addr ∈ stEnd.trace →
          (readGpr st0.arch base).toNat ≤ addr.toNat ∧
          addr.toNat < (readGpr st0.arch base).toNat + (readGpr st0.arch len).toNat
```

**`BlazeAarch64.aarch64_slice_mask_containment`** (`BlazeAarch64.BareMetalSafety`, `packages/proofs`): Executing raw [AND; ADD] power-of-two bitmasking base + (off & (2^k - 1)) produces an effective address strictly inside [base, base + 2^k) for every 64-bit untrusted offset.

```lean
theorem aarch64_slice_mask_containment
    (s : ArmState) (addrReg maskedReg baseReg offReg maskReg : Reg) (k : Nat)
    (hk : k < 64)
    (haddr : addrReg ≠ XZR) (hmasked : maskedReg ≠ XZR) (hbase_ne : baseReg ≠ maskedReg)
    (htrap : s.trapped = none) (hbti : s.btiActive = false)
    (hmask : readGpr s maskReg = ((1#64 : BitVec 64) <<< k) - 1#64)
    (halign : (readGpr s baseReg).toNat % 2 ^ k = 0)
    (hbound : (readGpr s baseReg).toNat + 2 ^ k ≤ 2 ^ 64)
    (hcode : CodeMatches s.code s.pc (emitSliceMaskAddr addrReg maskedReg baseReg offReg maskReg)) :
    ((readGpr s baseReg).toNat ≤ (readGpr s baseReg + (readGpr s offReg &&& (((1#64 : BitVec 64) <<< k) - 1#64))).toNat ∧
     (readGpr s baseReg + (readGpr s offReg &&& (((1#64 : BitVec 64) <<< k) - 1#64))).toNat < (readGpr s baseReg).toNat + 2 ^ k) ∧
    ∃ s', stepsArch 2 s = some s' ∧
      readGpr s' addrReg = readGpr s baseReg + (readGpr s offReg &&& (((1#64 : BitVec 64) <<< k) - 1#64)) ∧
      (readGpr s baseReg).toNat ≤ (readGpr s' addrReg).toNat ∧
      (readGpr s' addrReg).toNat < (readGpr s baseReg).toNat + 2 ^ k
```

**`BlazeAarch64.aarch64_end_to_end_witness`** (`BlazeAarch64.BareMetalSafety`, `packages/proofs`): Non-vacuity witness stepping raw emitted 32-bit words through BTI c, MSR SSBS #0, fuel check, SLH bounds check, CSDB, LDR, and RET to LR.

```lean
theorem aarch64_end_to_end_witness :
    ∃ sRet,
      stepsArch 10 (tenantWitnessInit 10#64 8#64) = some sRet ∧
      sRet.pc = 0x20000#64 ∧
      readGpr sRet 0#5 = 0xDEADBEEFCAFEBABE#64 ∧
      readGpr sRet X27 = 9#64 ∧
      sRet.btiActive = false ∧
      sRet.ssbs = false ∧
      sRet.trapped = none
```

**`BlazeAarch64.aarch64_fuel_trap_witness`** (`BlazeAarch64.BareMetalSafety`, `packages/proofs`): Non-vacuity trap witness showing exhausted fuel on the same raw 32-bit snippet deterministically halts in BRK #0x0BAD.

```lean
theorem aarch64_fuel_trap_witness :
    ∃ sTrapped,
      stepsArch 5 (tenantWitnessInit 1#64 8#64) = some sTrapped ∧
      sTrapped.trapped = some 0x0BAD#16 ∧
      readGpr sTrapped X27 = 0#64 ∧
      sTrapped.ssbs = false
```

**`BlazeAarch64.verifyAarch64Blob_rejects_svc`** (`BlazeAarch64.BinaryVerifier`, `packages/proofs`): The zero-TCB binary verifier rejects any raw AArch64 blob containing an SVC #imm16 supervisor syscall word.

```lean
theorem verifyAarch64Blob_rejects_svc (words : List (BitVec 32)) (policy : VerifyPolicy)
    (i : Nat) (hi : i < words.length) (hsvc : isSvcWord words[i] = true) :
    verifyAarch64Blob words policy = false
```

**`BlazeAarch64.verifyAarch64Blob_rejects_mrs`** (`BlazeAarch64.BinaryVerifier`, `packages/proofs`): The zero-TCB binary verifier rejects any raw AArch64 blob containing an MRS system-register/timer read (including CNTVCT_EL0).

```lean
theorem verifyAarch64Blob_rejects_mrs (words : List (BitVec 32)) (policy : VerifyPolicy)
    (i : Nat) (hi : i < words.length) (hmrs : isMrsWord words[i] = true) :
    verifyAarch64Blob words policy = false
```

**`BlazeAarch64.verifyAarch64Blob_rejects_unguarded_indirect`** (`BlazeAarch64.BinaryVerifier`, `packages/proofs`): The zero-TCB binary verifier rejects any raw AArch64 blob containing unguarded BR, BLR, BL, or non-LR RET indirect transfers.

```lean
theorem verifyAarch64Blob_rejects_unguarded_indirect (words : List (BitVec 32)) (policy : VerifyPolicy)
    (i : Nat) (hi : i < words.length) (inst : ArmInst)
    (hdec : decode words[i] = some inst) (hforb : isForbiddenInstAt words i inst = true) :
    verifyAarch64Blob words policy = false
```

**`BlazeAarch64.verifyAarch64Blob_entry_hardening`** (`BlazeAarch64.BinaryVerifier`, `packages/proofs`): Any blob accepted under Slh starts with BTI c (0xD503_245F), and under Strict starts with BTI c followed by MSR SSBS, #0 (0xD503_403F).

```lean
theorem verifyAarch64Blob_entry_hardening (words : List (BitVec 32)) (policy : VerifyPolicy)
    (hv : verifyAarch64Blob words policy = true) :
    (policy = .slh → ∃ w0, words[0]? = some w0 ∧ decode w0 = some .btiC) ∧
    (policy = .strict → ∃ w0 w1, words[0]? = some w0 ∧ words[1]? = some w1 ∧
      decode w0 = some .btiC ∧ decode w1 = some (.msrSsbs false))
```

**`BlazeAarch64.verifyAarch64Blob_speculative_slice_isolation`** (`BlazeAarch64.BinaryVerifier`, `packages/proofs`): Zero-TCB isolation: any raw AArch64 blob accepted by verifyAarch64Blob executes zero forbidden instructions and confines every architectural and Spectre v1 speculative tenant load/store strictly to [x26, x26 + 2^k).

```lean
theorem verifyAarch64Blob_speculative_slice_isolation
    (words : List (BitVec 32)) (policy : VerifyPolicy) (hostcalls : HostcallTable)
    (basePc hostRetPc hostcallBase base mask len : BitVec 64) (k : Nat)
    (hk : k < 64)
    (hmask : mask = ((1#64 : BitVec 64) <<< k) - 1#64)
    (hbound : base.toNat + 2 ^ k ≤ 2 ^ 64)
    (hlen_pos : 0 < len.toNat) (hlen_le : len.toNat ≤ 2 ^ k)
    (hretOut : ∀ j, j < words.length → hostRetPc ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hhostcallOut : ∀ (slot : BitVec 12) (j : Nat), j < words.length →
      hostcalls slot ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hv : verifyAarch64Blob words policy = true)
    (st0 : VeriSpecState)
    (hcode0 : st0.arch.code = loadCode basePc words)
    (hpc0 : st0.arch.pc = basePc)
    (hhcBase0 : readGpr st0.arch HOSTCALL_TABLE_REG = hostcallBase)
    (hbase0 : readGpr st0.arch SLICE_BASE_REG = base)
    (hmask0 : readGpr st0.arch SLICE_MASK_REG = mask)
    (hlen0 : readGpr st0.arch SLICE_LEN_REG = len)
    (hlr0 : readGpr st0.arch LR_REG = hostRetPc)
    (hsp0 : MAX_SFI_FRAME_BYTES ≤ st0.arch.sp.toNat)
    (hhcBound : hostcallBase.toNat + 8 * HOSTCALL_TABLE_SLOTS ≤ 2 ^ 64)
    (htrace0 : st0.memTrace = [])
    (hexec0 : st0.execWords = [])
    (hhcTrace0 : st0.hostcallTrace = [])
    (mispredicts : List Bool) (stEnd : VeriSpecState)
    (hrun : stepsVeriSpec hostcalls mispredicts st0 = some stEnd) :
    (∀ w, w ∈ stEnd.execWords →
      isSvcWord w = false ∧ isMrsWord w = false ∧
      ∃ inst, decode w = some inst ∧
        (isForbiddenInst inst = false ∨ inst = .blr HOSTCALL_SCRATCH_REG)) ∧
    (∀ addr, addr ∈ stEnd.memTrace → VerifiedAddr base hostcallBase k st0.arch.sp.toNat addr) ∧
    (st0.arch.sp.toNat - MAX_SFI_FRAME_BYTES ≤ stEnd.arch.sp.toNat ∧ stEnd.arch.sp.toNat ≤ st0.arch.sp.toNat) ∧
    (∀ tgt, tgt ∈ stEnd.hostcallTrace → ∃ slot : BitVec 12, slot.toNat < HOSTCALL_TABLE_SLOTS ∧ tgt = hostcalls slot) ∧
    readGpr stEnd.arch HOSTCALL_TABLE_REG = hostcallBase ∧
    readGpr stEnd.arch SLICE_BASE_REG = base ∧
    readGpr stEnd.arch SLICE_MASK_REG = mask ∧
    readGpr stEnd.arch SLICE_LEN_REG = len ∧
    (readGpr stEnd.arch LR_REG = hostRetPc ∨ stEnd.arch.code stEnd.arch.pc = none)
```

**`BlazeAarch64.verifyAarch64Blob_terminates`** (`BlazeAarch64.BinaryVerifier`, `packages/proofs`): Zero-TCB termination: any raw AArch64 blob accepted by verifyAarch64Blob halts in at most F0 * (words.length + 2) + words.length + 2 steps with zero infinite loops.

```lean
theorem verifyAarch64Blob_terminates
    (words : List (BitVec 32)) (policy : VerifyPolicy) (hostcalls : HostcallTable)
    (basePc hostRetPc : BitVec 64)
    (hretOut : ∀ j, j < words.length → hostRetPc ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hhostcallOut : ∀ (slot : BitVec 12) (j : Nat), j < words.length →
      hostcalls slot ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hv : verifyAarch64Blob words policy = true)
    (s0 : ArmState)
    (hcode0 : s0.code = loadCode basePc words)
    (hpc0 : s0.pc = basePc)
    (hlr0 : readGpr s0 LR_REG = hostRetPc)
    (hfuel0 : 0 ≤ (readGpr s0 FUEL_REG).toInt) :
    ∃ steps sEnd,
      steps ≤ (readGpr s0 FUEL_REG).toInt.toNat * (words.length + 2) + words.length + 2 ∧
      stepsVeriArch hostcalls steps s0 = some sEnd ∧
      stepVeriArch hostcalls sEnd = none
```

**`BlazeAarch64.verifyAarch64Blob_sound`** (`BlazeAarch64.BinaryVerifier`, `packages/proofs`): Master zero-TCB soundness theorem: any raw 32-bit AArch64 blob accepted by verifyAarch64Blob guarantees policy entry hardening, zero forbidden instructions, architectural and speculative [x26, x26 + 2^k) memory isolation, and bounded termination regardless of how the binary was produced.

```lean
theorem verifyAarch64Blob_sound
    (words : List (BitVec 32)) (policy : VerifyPolicy) (hostcalls : HostcallTable)
    (basePc hostRetPc hostcallBase base mask len : BitVec 64) (k : Nat)
    (hk : k < 64)
    (hmask : mask = ((1#64 : BitVec 64) <<< k) - 1#64)
    (hbound : base.toNat + 2 ^ k ≤ 2 ^ 64)
    (hlen_pos : 0 < len.toNat) (hlen_le : len.toNat ≤ 2 ^ k)
    (hretOut : ∀ j, j < words.length → hostRetPc ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hhostcallOut : ∀ (slot : BitVec 12) (j : Nat), j < words.length →
      hostcalls slot ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hv : verifyAarch64Blob words policy = true)
    (s0 : ArmState)
    (hsp0 : MAX_SFI_FRAME_BYTES ≤ s0.sp.toNat)
    (hhcBound : hostcallBase.toNat + 8 * HOSTCALL_TABLE_SLOTS ≤ 2 ^ 64)
    (hcode0 : s0.code = loadCode basePc words)
    (hpc0 : s0.pc = basePc)
    (hhcBase0 : readGpr s0 HOSTCALL_TABLE_REG = hostcallBase)
    (hbase0 : readGpr s0 SLICE_BASE_REG = base)
    (hmask0 : readGpr s0 SLICE_MASK_REG = mask)
    (hlen0 : readGpr s0 SLICE_LEN_REG = len)
    (hlr0 : readGpr s0 LR_REG = hostRetPc)
    (hfuel0 : 0 ≤ (readGpr s0 FUEL_REG).toInt) :
    -- (a) Entry hardening per policy
    ((policy = .slh → ∃ w0, words[0]? = some w0 ∧ decode w0 = some .btiC) ∧
     (policy = .strict → ∃ w0 w1, words[0]? = some w0 ∧ words[1]? = some w1 ∧
       decode w0 = some .btiC ∧ decode w1 = some (.msrSsbs false))) ∧
    -- (b) Architectural & speculative slice isolation + zero forbidden instructions + verified x23 hostcalls
    (∀ (mispredicts : List Bool) (stEnd : VeriSpecState),
      stepsVeriSpec hostcalls mispredicts ⟨s0, false, false, [], [], []⟩ = some stEnd →
        (∀ w, w ∈ stEnd.execWords →
          isSvcWord w = false ∧ isMrsWord w = false ∧
          ∃ inst, decode w = some inst ∧
            (isForbiddenInst inst = false ∨ inst = .blr HOSTCALL_SCRATCH_REG)) ∧
        (∀ addr, addr ∈ stEnd.memTrace → VerifiedAddr base hostcallBase k s0.sp.toNat addr) ∧
        (s0.sp.toNat - MAX_SFI_FRAME_BYTES ≤ stEnd.arch.sp.toNat ∧ stEnd.arch.sp.toNat ≤ s0.sp.toNat) ∧
        (∀ tgt, tgt ∈ stEnd.hostcallTrace → ∃ slot : BitVec 12, slot.toNat < HOSTCALL_TABLE_SLOTS ∧ tgt = hostcalls slot) ∧
        readGpr stEnd.arch HOSTCALL_TABLE_REG = hostcallBase ∧
        readGpr stEnd.arch SLICE_BASE_REG = base ∧
        readGpr stEnd.arch SLICE_MASK_REG = mask ∧
        readGpr stEnd.arch SLICE_LEN_REG = len ∧
        (readGpr stEnd.arch LR_REG = hostRetPc ∨ stEnd.arch.code stEnd.arch.pc = none)) ∧
    -- A table load fits completely, even if the verified regions overlap.
    (∀ (i : Nat) (hi : i < words.length) (rt : Reg) (slot : BitVec 12),
      decode words[i] = some (.ldrImm64 rt HOSTCALL_TABLE_REG slot) →
      slot.toNat < HOSTCALL_TABLE_SLOTS ∧
      let addr
```

**`BlazeAarch64.verifyAarch64Blob_witness_accepts`** (`BlazeAarch64.BinaryVerifier`, `packages/proofs`): Positive non-vacuity witness: a complete 14-word strict-hardened loop with BTI c, MSR SSBS #0, SLH load, power-of-two masked store, fuel-metered backedge, RET, and BRK passes verifyAarch64Blob under Strict.

```lean
theorem verifyAarch64Blob_witness_accepts :
    verifyAarch64Blob tenantVerifiedLoop .strict = true
```

**`BlazeAarch64.verifyAarch64Blob_hostcall_trampoline_accepts`** (`BlazeAarch64.BinaryVerifier`, `packages/proofs`): Positive witness: a strict-hardened blob dispatching a verified x23 hostcall trampoline (ldr x16, [x23, #8]; blr x16) passes verifyAarch64Blob under Strict.

```lean
theorem verifyAarch64Blob_hostcall_trampoline_accepts :
    verifyAarch64Blob tenantVerifiedHostcall .strict = true
```

**`BlazeAarch64.verifyAarch64Blob_witness_rejects_planted_bugs`** (`BlazeAarch64.BinaryVerifier`, `packages/proofs`): Planted-bug negative controls: verifyAarch64Blob rejects SVC #0, MRS CNTVCT_EL0, raw BR, unguarded tenant LDR, unmetered loop B ., unguarded BLR, wrong-base hostcall load, guard-bypass branch into BLR, and clobbering x23.

```lean
theorem verifyAarch64Blob_witness_rejects_planted_bugs :
    verifyAarch64Blob [0xD4000001#32] .basic = false ∧
    verifyAarch64Blob [0xD53BE040#32] .basic = false ∧
    verifyAarch64Blob [encBr 0#5] .basic = false ∧
    verifyAarch64Blob [encLdrReg64 0#5 SLICE_BASE_REG 1#5] .basic = false ∧
    verifyAarch64Blob [encB 0#26] .basic = false ∧
    verifyAarch64Blob [encBlr HOSTCALL_SCRATCH_REG] .basic = false ∧
    verifyAarch64Blob [encLdrImm64 HOSTCALL_SCRATCH_REG HOSTCALL_TABLE_REG 0#12, encBlr 0#5] .basic = false ∧
    verifyAarch64Blob [encLdrImm64 HOSTCALL_SCRATCH_REG 0#5 0#12, encBlr HOSTCALL_SCRATCH_REG] .basic = false ∧
    verifyAarch64Blob [encB 2#26, encLdrImm64 HOSTCALL_SCRATCH_REG HOSTCALL_TABLE_REG 0#12, encBlr HOSTCALL_SCRATCH_REG] .basic = false ∧
    verifyAarch64Blob [encAddImm HOSTCALL_TABLE_REG HOSTCALL_TABLE_REG 8#12 false] .basic = false ∧
    verifyAarch64Blob [0x9100001F#32, encLdrImm64 1#5 SP_REG 0#12] .basic = false ∧
    verifyAarch64Blob [0xD100001F#32] .basic = false ∧
    verifyAarch64Blob [encSubImm SP_REG SP_REG 16#12 false,
      encSubsImm FUEL_REG FUEL_REG 1#12 false, encBCond .le 2#19,
      encB (BitVec.ofInt 26 (-3)), outOfFuelWord] .basic = false ∧
    verifyAarch64Blob [encSubImm SP_REG SP_REG 17#12 true] .basic = false ∧
    verifyAarch64Blob [encLdrImm64 1#5 SP_REG 0#12] .basic = false ∧
    verifyAarch64Blob [encSubImm SP_REG SP_REG 16#12 false, encLdrImm64 1#5 SP_REG 2#12,
      encAddImm SP_REG SP_REG 16#12 false, encRet] .basic = false ∧
    verifyAarch64Blob [encLdrImm64 HOSTCALL_SCRATCH_REG HOSTCALL_TABLE_REG 64#12,
      encBlr HOSTCALL_SCRATCH_REG] .basic = false
```

**`BlazeAarch64.export_constants_match_verified_isa`** (`BlazeAarch64.ExportConstants`, `packages/proofs`): Single-source consistency: every exported Rust 32-bit security word, pinned ABI register index, and verifier opcode mask matches the verified Armv8-A encoder and decoder universally.

```lean
theorem export_constants_match_verified_isa :
    (HOSTCALL_TABLE_SLOTS = 64 ∧ MAX_SFI_FRAME_BYTES = 65536) ∧
    -- Exact 32-bit security & control words
    (encNop           = 0xD503201F#32 ∧ decode encNop           = some .nop) ∧
    (encCsdb          = 0xD503229F#32 ∧ decode encCsdb          = some .csdb) ∧
    (encBtiC          = 0xD503245F#32 ∧ decode encBtiC          = some .btiC) ∧
    (encSb            = 0xD50330FF#32 ∧ decode encSb            = some .sb) ∧
    (encMsrSsbs false = 0xD503403F#32 ∧ decode (encMsrSsbs false) = some (.msrSsbs false)) ∧
    (encMsrSsbs true  = 0xD503413F#32 ∧ decode (encMsrSsbs true)  = some (.msrSsbs true)) ∧
    (encRet           = 0xD65F03C0#32 ∧ decode encRet           = some (.ret LR_REG)) ∧
    (HOSTCALL_BLR_WORD = 0xD63F0200#32 ∧ decode HOSTCALL_BLR_WORD = some (.blr HOSTCALL_SCRATCH_REG)) ∧
    -- Pinned serverless ABI register indices
    (FUEL_REG.toNat = 27 ∧ SLICE_BASE_REG.toNat = 26 ∧
     SLICE_MASK_REG.toNat = 25 ∧ SLICE_LEN_REG.toNat = 24 ∧
     HOSTCALL_TABLE_REG.toNat = 23 ∧ HOSTCALL_SCRATCH_REG.toNat = 16 ∧
     FP_REG.toNat = 29 ∧ LR_REG.toNat = 30 ∧ SP_REG.toNat = 31 ∧ XZR.toNat = 31) ∧
    -- Universal mask consistency for every verifier-checked instruction family
    (∀ imm16, (encBrk imm16 &&& BRK_MASK) = BRK_BITS) ∧
    (∀ cond imm19, (encBCond cond imm19 &&& BCOND_MASK) = BCOND_BITS) ∧
    (∀ rd rn rm c, (encCsel rd rn rm c &&& CSEL_MASK) = CSEL_BITS) ∧
    (∀ rd rn imm12, (encSubsImm rd rn imm12 false &&& SUBS_IMM_MASK) = SUBS_IMM_BITS) ∧
    (∀ rd rn rm, (encAndReg rd rn rm &&& AND_REG_MASK) = AND_REG_BITS) ∧
    (∀ rt rn rm, (encLdrReg64 rt rn rm &&& LDR_REG64_MASK) = LDR_REG64_BITS) ∧
    (∀ rt rn rm, (encStrReg64 rt rn rm &&& STR_REG64_MASK) = STR_REG64_BITS) ∧
    (∀ rt rn imm12, (encLdrImm64 rt rn imm12 &&& LDR_IMM64_MASK) = LDR_IMM64_BITS) ∧
    (∀ rt rn imm12, (encStrImm64 rt rn imm12 &&& STR_IMM64_MASK) = STR_IMM64_BITS) ∧
    (∀ imm12, (encLdrImm64 HOSTCALL_SCRATCH_REG HOSTCALL_TABLE_REG imm12 &&& HOSTCALL_LDR_MASK) = HOSTCALL_LDR_BITS) ∧
    (∀ rn, (encBr rn &&& BR_MASK) = BR_BITS) ∧
    (∀ rn, (encBlr rn &&& BLR_MASK) = BLR_BITS) ∧
    (∀ imm26, (encBl imm26 &&& BL_MASK) = BL_BITS) ∧
    (∀ rn, (encRetReg rn &&& RET_MASK) = RET_BITS)
```
