/-!
# BlazeLir.Semantics — Alive2-Style Operational Semantics for `blaze-lir` Optimizations

Formalizes fixed-width 64-bit bitvector LIR expressions (`BitVec 64`), `Op::Assume`,
bounds-checked memory indexing (returning `Trap` on OOB), single-slab `Soa` disjoint
column slabs (`base + col * cap + idx`), guarded PIC devirtualization dispatch tables,
`u4`/`i4` sub-byte mask & sign-extension, and exact Alive2 refinement (`Refines`).

## Rust Source Correspondence
- `crates/blaze-lir/src/arith.rs`: wrapping 64-bit integer arithmetic & `IntCond` comparisons
- `crates/blaze-lir/src/simplify/bce.rs`: `implies` (lines 133–158), dominating branch/assume BCE
- `crates/blaze-lir/src/simplify/bce_hoist.rs`: safe-Rust loop-versioning BCE hoister
- `crates/blaze-lir/src/simplify/alias.rs`: `SlabPtr`, `provably_noalias_loop_accesses` (lines 306–800)
- `crates/blaze-lir/src/simplify/devirt.rs`: `speculative_devirt` monomorphic & bimorphic PIC (lines 338–669)
- `crates/blaze-lir/src/simplify/egraph.rs`: `aegraph_optimize` & `materialize_strength_reduction`

Core Lean 4 only (no Mathlib, zero `sorry`, zero custom axioms).
-/

namespace BlazeLir

/-- Alive2-style LIR execution outcome:
    - `ok v`: well-defined result `v`
    - `trap`: deterministic runtime trap (OOB bounds check, div-by-zero, `Op::Trap`)
    - `ub`: undefined behavior / violated `Op::Assume` / poison consumed by UB sink
            (may be refined to ANY outcome in the target program!). -/
inductive Outcome (α : Type) where
  | ok (v : α)
  | trap
  | ub
  deriving DecidableEq, Repr

/-- Exact Alive2 refinement relation: `tgt` refines `src` iff whenever `src` does NOT
    exhibit `ub`, `tgt` produces the EXACT same outcome (same value or same trap). -/
def Refines {α : Type} (src tgt : Outcome α) : Prop :=
  src ≠ .ub → tgt = src

theorem refines_refl {α : Type} (x : Outcome α) : Refines x x :=
  fun _ => rfl

theorem refines_trans {α : Type} {a b c : Outcome α}
    (hab : Refines a b) (hbc : Refines b c) : Refines a c := by
  intro ha
  have hb := hab ha
  rw [hb] at hbc
  exact hbc ha

theorem refines_of_ub {α : Type} (tgt : Outcome α) : Refines .ub tgt :=
  fun h => absurd rfl h

/-- `Op::Assume cond; k`: if `cond = true`, continues with `k`; if `cond = false`, UB! -/
def assumeThen {α : Type} (cond : Bool) (k : Outcome α) : Outcome α :=
  if cond then k else .ub

/-- Integer comparison predicates matching `blaze_lir::IntCond`. -/
inductive IntCond where
  | eq | ne | ult | ule | ugt | uge | slt | sle | sgt | sge
  deriving DecidableEq, Repr

/-- Evaluate `IntCond` on 64-bit bitvectors matching `blaze_lir::arith::compare`. -/
def evalIntCond (c : IntCond) (a b : BitVec 64) : Bool :=
  match c with
  | .eq => a == b
  | .ne => a != b
  | .ult => a.ult b
  | .ule => a.ule b
  | .ugt => b.ult a
  | .uge => b.ule a
  | .slt => a.slt b
  | .sle => a.sle b
  | .sgt => b.slt a
  | .sge => b.sle a

/-- `bce.rs::invert_cond` (lines 100–113). -/
def invertCond : IntCond → IntCond
  | .eq => .ne
  | .ne => .eq
  | .ult => .uge
  | .uge => .ult
  | .ule => .ugt
  | .ugt => .ule
  | .slt => .sge
  | .sge => .slt
  | .sle => .sgt
  | .sgt => .sle

/-- `bce.rs::implies` (lines 133–158): returns `some true` if `known` implies `query`,
    `some false` if `known` refutes `query`, or `none`. -/
def condImplies (known query : IntCond) : Option Bool :=
  if known == query then some true
  else if known == invertCond query then some false
  else match known, query with
  | .ult, .ule | .ult, .ne => some true
  | .ult, .ugt | .ult, .eq => some false
  | .ugt, .uge | .ugt, .ne => some true
  | .ugt, .ult | .ugt, .eq => some false
  | .slt, .sle | .slt, .ne => some true
  | .slt, .sgt | .slt, .eq => some false
  | .sgt, .sge | .sgt, .ne => some true
  | .sgt, .slt | .sgt, .eq => some false
  | .eq, .ule | .eq, .uge | .eq, .sle | .eq, .sge => some true
  | .eq, .ult | .eq, .ugt | .eq, .slt | .eq, .sgt => some false
  | _, _ => none

/-! ### Memory, Bounds-Checked Loads, & Disjoint `Soa` Single-Slab Columns -/

/-- Flat 64-bit word-addressed memory. -/
abbrev Mem := BitVec 64 → BitVec 64

/-- Unchecked word load from `mem` at address `base + idx`. -/
def uncheckedLoad (mem : Mem) (base idx : BitVec 64) : Outcome (BitVec 64) :=
  .ok (mem (base + idx))

/-- Bounds-checked load: if `idx <u len`, loads `mem (base + idx)`, else traps! -/
def checkedLoad (mem : Mem) (base len idx : BitVec 64) : Outcome (BitVec 64) :=
  if idx.ult len then .ok (mem (base + idx)) else .trap

/-- Memory store updating address `addr` to `val`. -/
def storeWord (mem : Mem) (addr val : BitVec 64) : Mem :=
  fun p => if p = addr then val else mem p

/-- Single-slab `Soa` column address: `base + col * cap + idx` (matching `alias.rs::SlabPtr`). -/
def soaAddr (base cap col idx : BitVec 64) : BitVec 64 :=
  base + col * cap + idx

/-- Counted loop summing `n` checked slice loads `sum_{i=0}^{n-1} checkedLoad(base, len, i)`. -/
def checkedSumLoop (mem : Mem) (base len : BitVec 64) : Nat → BitVec 64 → BitVec 64 → Outcome (BitVec 64)
  | 0, _, acc => .ok acc
  | k + 1, i, acc =>
    match checkedLoad mem base len i with
    | .ok v => checkedSumLoop mem base len k (i + 1#64) (acc + v)
    | .trap => .trap
    | .ub => .ub

/-- Fast versioned loop (`bce_hoist.rs` fast clone) with in-loop bounds check elided! -/
def uncheckedSumLoop (mem : Mem) (base : BitVec 64) : Nat → BitVec 64 → BitVec 64 → Outcome (BitVec 64)
  | 0, _, acc => .ok acc
  | k + 1, i, acc =>
    uncheckedSumLoop mem base k (i + 1#64) (acc + mem (base + i))

/-- Loop-versioned sum (`bce_hoist.rs`):
    if preheader guard `n ≤ len` (as unsigned `Nat`) holds, run the unchecked fast clone;
    otherwise run the untouched slow checked loop! -/
def versionedSumLoop (mem : Mem) (base len : BitVec 64) (n : Nat) : Outcome (BitVec 64) :=
  if n ≤ len.toNat then
    uncheckedSumLoop mem base n 0#64 0#64
  else
    checkedSumLoop mem base len n 0#64 0#64

/-! ### Guarded PIC Devirtualization (`devirt.rs`) -/

/-- VTable pointer identifier and concrete function identifier. -/
abbrev VTableId := BitVec 64
abbrev FnId := Nat

/-- Indirect call dispatch via vtable resolution (`Op::CallIndirect`). -/
def callIndirect
    (resolve : VTableId → FnId)
    (evalFn : FnId → BitVec 64 → Outcome (BitVec 64))
    (vt : VTableId) (arg : BitVec 64) : Outcome (BitVec 64) :=
  evalFn (resolve vt) arg

/-- Monomorphic guarded PIC devirtualization (`devirt.rs::speculative_devirt`, lines 540–645):
    `if vt == expectedVt then directFn(arg) else callIndirect(vt, arg)`. -/
def picDevirtMono
    (resolve : VTableId → FnId)
    (evalFn : FnId → BitVec 64 → Outcome (BitVec 64))
    (expectedVt : VTableId) (directFn : FnId)
    (vt : VTableId) (arg : BitVec 64) : Outcome (BitVec 64) :=
  if vt == expectedVt then evalFn directFn arg else callIndirect resolve evalFn vt arg

/-- Bimorphic (2-target) guarded PIC devirtualization (`devirt.rs`, lines 581–624). -/
def picDevirtBi
    (resolve : VTableId → FnId)
    (evalFn : FnId → BitVec 64 → Outcome (BitVec 64))
    (vt1 : VTableId) (fn1 : FnId)
    (vt2 : VTableId) (fn2 : FnId)
    (vt : VTableId) (arg : BitVec 64) : Outcome (BitVec 64) :=
  if vt == vt1 then evalFn fn1 arg
  else if vt == vt2 then evalFn fn2 arg
  else callIndirect resolve evalFn vt arg

/-! ### Sub-Byte `u4` / `i4` Mask & Sign-Extension & Poison-Flag Model -/

/-- 4-bit unsigned mask (`u4` low nibble: `x &&& 0xF`). -/
def mask4 (x : BitVec 64) : BitVec 64 := x &&& 0xF#64

/-- 4-bit signed sign-extension to 64 bits (`i4` → `i64`: `(x <<< 60).sshiftRight 60`). -/
def sext4 (x : BitVec 64) : BitVec 64 := (x <<< 60).sshiftRight 60

/-- 64-bit `add nuw` with Alive2 poison semantics: returns `ub` (poison-at-sink) on unsigned wrap,
    otherwise `ok (a + b)`. -/
def evalAddNuw (a b : BitVec 64) : Outcome (BitVec 64) :=
  if a.toNat + b.toNat < 2 ^ 64 then .ok (a + b) else .ub

/-- 64-bit flagless `add` (wrapping mod `2^64`, never poison). -/
def evalAddPlain (a b : BitVec 64) : Outcome (BitVec 64) :=
  .ok (a + b)

end BlazeLir
