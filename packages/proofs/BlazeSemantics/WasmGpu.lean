import BlazeLir.Semantics
import BlazeAarch64.Armv8Isa
import BlazeAarch64.SotaRefinement
import BlazeSemantics.Air
import BlazeSemantics.TransVal

/-!
# BlazeSemantics.WasmGpu — Formal WebAssembly (Wasm32/Wasm64) & Race-Free GPU Semantics

Completes Blaze's 4-target Lean 4 formal semantics & certified translation-validation stack
(`AArch64`, `x86-64`, `Wasm32/Wasm64`, `GPU`) with zero `sorry`s and standard kernel axioms ONLY:

1. **WebAssembly (`Wasm32`/`Wasm64`) Core Stack-Machine Semantics & LEB128 Binary Codec**:
   - Structured value stack, locals, bounds-checked linear memory (`WasmLinearMem` supporting both
     32-bit `Wasm32` and 64-bit `Wasm64` Memory64 effective addressing), and core instructions
     (`i64.const`, `local.get`/`set`, `i64.add`/`sub`/`mul`/`and`/`or`/`xor`/`shl`/`shr_u`/`shr_s`,
     all 10 `i64` integer comparisons, `i64.load`/`store`, `select`, `block`/`br`/`br_if`).
   - Exact W3C WebAssembly binary encoder & streaming decoder (`encodeUleb128`/`decodeUleb128`,
     `encodeSleb64`/`decodeSleb64`, `encodeWasm`/`decodeWasm`, `encodeWasmSeq`/`decodeWasmSeq`)
     with proved round-trip theorems (`decodeUleb128_encodeUleb128`, `decodeSleb64_encodeSleb64`,
     `decodeWasm_encodeWasm`, `decodeWasmSeq_encodeWasmSeq`).
   - Deterministic stack-machine semantics (`stepWasm`, `stepWasmSeq`) with proved determinism,
     structured block branch semantics, bounds-checked load/store round-trip, and OOB trap proofs.
   - Computable certified `AIR → WASM` translation validator (`validateWasmLowering`) with proved
     soundness (`validateWasmLowering_sound`, `validatePassChainAndWasmLowering_sound`,
     `validateWasmLowering_raw_bytes_sound`): any validated lowering refines `BlazeAir` AND never
     traps out-of-bounds on valid linear memory!

2. **GPU Data-Parallel Thread-Group Semantics & Separation-Logic Race-Free Validator**:
   - `GpuWorkgroupSpec`, `GpuGrid` (thread ID `tid`, shared/global buffers, SIMT lane execution,
     and workgroup barrier synchronization).
   - Separation-Logic disjoint workgroup ownership (`GpuDisjointWrites`, `laneWriteRange`) proving
     byte-level memory commutativity (`store64_comm_disjoint`, `applyWrites_comm_disjoint`).
   - Computable certified `AIR → GPU` translation validator (`validateGpuLowering`) statically
     checking per-thread disjoint write ranges `[outBase + tid * stride, outBase + (tid+1) * stride)`,
     read-only input disjointness, and per-lane semantic equivalence to `BlazeAir`.
   - Proved soundness (`validateGpuLowering_sound`), Separation-Logic disjointness
     (`validateGpuLowering_disjoint_writes`), and concurrent permutation determinism
     (`validateGpuLowering_race_free`, `execGpuMultiPhase_race_free`): concurrent execution across
     ANY permutation of thread IDs yields the EXACT same deterministic global memory and lane
     register states as sequential lane order!

3. **Concrete `decide`-Verified End-to-End Proofs**:
   - End-to-end `AIR → WASM` raw bytecode proofs (multi-stage optimized AIR + bounds-checked
     memory/select block + structured `block`/`br`/`br_if`).
   - End-to-end `AIR → GPU` 4-lane parallel kernel race-freedom + permutation invariance +
     concrete 4-lane deterministic output proof.

Core Lean 4 only — zero `sorry`, zero custom axioms, zero `native_decide`/`bv_decide`.
-/

namespace BlazeSemantics.WasmGpu

open BlazeLir
open BlazeAarch64 (load64 store64 storeByte store64_load64_same)
open BlazeSemantics.Air
open BlazeSemantics.TransVal

/-! ### Shared BitVec & Byte-Memory Disjointness Lemmas -/

theorem bitvec_ofNat_add (a : BitVec 64) (n : Nat) :
    BitVec.ofNat 64 (a.toNat + n) = a + BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

theorem bitvec_toNat_add_no_wrap (a b : BitVec 64) (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem bitvec_toNat_add_nat_no_wrap (a : BitVec 64) (k : Nat) (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have hk : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]

private theorem storeByte_eq_of_eq_at (m1 m2 : ByteMem) (a q : BitVec 64) (b : BitVec 8)
    (h : m1 q = m2 q) :
    storeByte m1 a b q = storeByte m2 a b q := by
  simp only [storeByte]
  split
  · rfl
  · exact h

private theorem store64_eq_of_eq_at (m1 m2 : ByteMem) (a q : BitVec 64) (v : BitVec 64)
    (h : m1 q = m2 q) :
    store64 m1 a v q = store64 m2 a v q := by
  unfold store64
  apply storeByte_eq_of_eq_at
  apply storeByte_eq_of_eq_at
  apply storeByte_eq_of_eq_at
  apply storeByte_eq_of_eq_at
  apply storeByte_eq_of_eq_at
  apply storeByte_eq_of_eq_at
  apply storeByte_eq_of_eq_at
  apply storeByte_eq_of_eq_at
  exact h

private theorem ne_add_small (a q : BitVec 64) (k : Nat)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hk : k < 8)
    (hout : q.toNat < a.toNat ∨ a.toNat + 8 ≤ q.toNat) :
    q ≠ a + BitVec.ofNat 64 k := by
  intro heq
  have h1 : q.toNat = (a + BitVec.ofNat 64 k).toNat := congrArg BitVec.toNat heq
  have h2 : (a + BitVec.ofNat 64 k).toNat = a.toNat + k :=
    bitvec_toNat_add_nat_no_wrap a k (by omega)
  omega

/-- Storing a 64-bit word at `[a, a + 8)` leaves every byte strictly outside `[a, a + 8)` unchanged. -/
theorem store64_byte_outside (m : ByteMem) (a q : BitVec 64) (v : BitVec 64)
    (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hout : q.toNat < a.toNat ∨ a.toNat + 8 ≤ q.toNat) :
    store64 m a v q = m q := by
  have h0 : q ≠ a := by
    intro heq; have := congrArg BitVec.toNat heq; omega
  have h1 : q ≠ a + 1#64 := ne_add_small a q 1 ha (by omega) hout
  have h2 : q ≠ a + 2#64 := ne_add_small a q 2 ha (by omega) hout
  have h3 : q ≠ a + 3#64 := ne_add_small a q 3 ha (by omega) hout
  have h4 : q ≠ a + 4#64 := ne_add_small a q 4 ha (by omega) hout
  have h5 : q ≠ a + 5#64 := ne_add_small a q 5 ha (by omega) hout
  have h6 : q ≠ a + 6#64 := ne_add_small a q 6 ha (by omega) hout
  have h7 : q ≠ a + 7#64 := ne_add_small a q 7 ha (by omega) hout
  simp [store64, storeByte, h0, h1, h2, h3, h4, h5, h6, h7]

/-- **Frame Load Independence**: loading from `[a2, a2 + 8)` is unaffected by a disjoint store to `[a1, a1 + 8)`. -/
theorem store64_load64_disjoint (m : ByteMem) (a1 a2 v : BitVec 64)
    (ha1 : a1.toNat + 8 ≤ 2 ^ 64) (ha2 : a2.toNat + 8 ≤ 2 ^ 64)
    (hdisj : a1.toNat + 8 ≤ a2.toNat ∨ a2.toNat + 8 ≤ a1.toNat) :
    load64 (store64 m a1 v) a2 = load64 m a2 := by
  have hbyte : ∀ k : Nat, k < 8 →
      store64 m a1 v (a2 + BitVec.ofNat 64 k) = m (a2 + BitVec.ofNat 64 k) := by
    intro k hk
    apply store64_byte_outside m a1 (a2 + BitVec.ofNat 64 k) v ha1
    have hq : (a2 + BitVec.ofNat 64 k).toNat = a2.toNat + k :=
      bitvec_toNat_add_nat_no_wrap a2 k (by omega)
    omega
  have h0 : store64 m a1 v a2 = m a2 := by
    apply store64_byte_outside m a1 a2 v ha1
    omega
  unfold load64
  rw [h0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

/-- **Separation-Logic Store Commutativity**: stores to disjoint 8-byte footprints commute exactly! -/
theorem store64_comm_disjoint (m : ByteMem) (a1 a2 v1 v2 : BitVec 64)
    (ha1 : a1.toNat + 8 ≤ 2 ^ 64) (ha2 : a2.toNat + 8 ≤ 2 ^ 64)
    (hdisj : a1.toNat + 8 ≤ a2.toNat ∨ a2.toNat + 8 ≤ a1.toNat) :
    store64 (store64 m a1 v1) a2 v2 = store64 (store64 m a2 v2) a1 v1 := by
  funext q
  by_cases hq1 : q.toNat < a1.toNat ∨ a1.toNat + 8 ≤ q.toNat
  · calc
      store64 (store64 m a1 v1) a2 v2 q
          = store64 m a2 v2 q :=
            store64_eq_of_eq_at _ _ a2 q v2 (store64_byte_outside m a1 q v1 ha1 hq1)
      _ = store64 (store64 m a2 v2) a1 v1 q :=
            (store64_byte_outside (store64 m a2 v2) a1 q v1 ha1 hq1).symm
  · have hq2 : q.toNat < a2.toNat ∨ a2.toNat + 8 ≤ q.toNat := by omega
    calc
      store64 (store64 m a1 v1) a2 v2 q
          = store64 m a1 v1 q :=
            store64_byte_outside (store64 m a1 v1) a2 q v2 ha2 hq2
      _ = store64 (store64 m a2 v2) a1 v1 q :=
            (store64_eq_of_eq_at _ _ a1 q v1 (store64_byte_outside m a2 q v2 ha2 hq2)).symm


/-! ============================================================================
    PART 1: WEBASSEMBLY (WASM32 / WASM64) CORE STACK-MACHINE SEMANTICS & CODEC
    ============================================================================ -/

/-- WebAssembly linear-memory addressing mode (`Wasm32` 32-bit vs `Wasm64` Memory64). -/
inductive WasmAddrMode where
  | wasm32
  | wasm64
  deriving DecidableEq, Repr

/-- Maximum linear memory byte capacity permitted by each addressing mode. -/
def WasmAddrMode.maxMemBytes : WasmAddrMode → Nat
  | .wasm32 => 2 ^ 32
  | .wasm64 => 2 ^ 64

/-- Bounds-checked WebAssembly linear memory backed by `ByteMem`. -/
structure WasmLinearMem where
  mode     : WasmAddrMode
  memBytes : Nat
  data     : ByteMem

/-- Exact W3C WebAssembly effective-address calculation in unbounded `Nat` (no wraparound!). -/
def effAddrNat (mode : WasmAddrMode) (base : BitVec 64) (offset : Nat) : Nat :=
  match mode with
  | .wasm32 => (base.toNat % 2 ^ 32) + offset
  | .wasm64 => base.toNat + offset

/-- Computable linear memory bounds check (`effAddr + width ≤ memBytes ≤ mode.maxMemBytes`). -/
def wasmInBounds (lm : WasmLinearMem) (base : BitVec 64) (offset width : Nat) : Bool :=
  decide (effAddrNat lm.mode base offset + width ≤ lm.memBytes ∧ lm.memBytes ≤ lm.mode.maxMemBytes)

/-- Bounds-checked `i64.load`: returns `none` (deterministic WASM trap) on out-of-bounds access. -/
def wasmLoad64 (lm : WasmLinearMem) (base : BitVec 64) (offset : Nat) : Option (BitVec 64) :=
  if wasmInBounds lm base offset 8 then
    some (load64 lm.data (BitVec.ofNat 64 (effAddrNat lm.mode base offset)))
  else
    none

/-- Bounds-checked `i64.store`: returns `none` (deterministic WASM trap) on out-of-bounds access. -/
def wasmStore64 (lm : WasmLinearMem) (base : BitVec 64) (offset : Nat) (val : BitVec 64) :
    Option WasmLinearMem :=
  if wasmInBounds lm base offset 8 then
    some { lm with data := store64 lm.data (BitVec.ofNat 64 (effAddrNat lm.mode base offset)) val }
  else
    none

/-- **WASM Linear Memory Round-Trip**: storing then loading at the same in-bounds address returns `some val`. -/
theorem wasmLoad64_wasmStore64_same (lm : WasmLinearMem) (base val : BitVec 64) (offset : Nat)
    (hib : wasmInBounds lm base offset 8 = true) :
    ∃ lm', wasmStore64 lm base offset val = some lm' ∧
      wasmLoad64 lm' base offset = some val := by
  refine ⟨{ lm with data := store64 lm.data (BitVec.ofNat 64 (effAddrNat lm.mode base offset)) val }, ?_, ?_⟩
  · simp [wasmStore64, hib]
  · have hib' : wasmInBounds
        { lm with data := store64 lm.data (BitVec.ofNat 64 (effAddrNat lm.mode base offset)) val }
        base offset 8 = true := hib
    simp [wasmLoad64, hib', store64_load64_same]

/-- **WASM Load Out-of-Bounds Deterministically Traps**. -/
theorem wasmLoad64_oob_none (lm : WasmLinearMem) (base : BitVec 64) (offset : Nat)
    (hoob : lm.memBytes < effAddrNat lm.mode base offset + 8) :
    wasmLoad64 lm base offset = none := by
  have hf : wasmInBounds lm base offset 8 = false := by
    simp only [wasmInBounds, decide_eq_false_iff_not]
    omega
  simp [wasmLoad64, hf]

/-- **WASM Store Out-of-Bounds Deterministically Traps**. -/
theorem wasmStore64_oob_none (lm : WasmLinearMem) (base val : BitVec 64) (offset : Nat)
    (hoob : lm.memBytes < effAddrNat lm.mode base offset + 8) :
    wasmStore64 lm base offset val = none := by
  have hf : wasmInBounds lm base offset 8 = false := by
    simp only [wasmInBounds, decide_eq_false_iff_not]
    omega
  simp [wasmStore64, hf]

/-! ### Core WebAssembly Instruction Set (`WasmInst`) & Structural `DecidableEq` -/

/-- WebAssembly local variable index. -/
abbrev LocalIdx := Nat

/-- WebAssembly structured control-flow label depth (`0` = innermost enclosing `block`). -/
abbrev LabelIdx := Nat

/-- Core WebAssembly 64-bit integer, memory, local, and structured control-flow instructions. -/
inductive WasmInst where
  | i64Const (v : BitVec 64)
  | localGet (idx : LocalIdx)
  | localSet (idx : LocalIdx)
  | i64Add
  | i64Sub
  | i64Mul
  | i64And
  | i64Or
  | i64Xor
  | i64Shl
  | i64ShrU
  | i64ShrS
  | i64Eq
  | i64Ne
  | i64LtS
  | i64LtU
  | i64GtS
  | i64GtU
  | i64LeS
  | i64LeU
  | i64Load (align : Nat) (offset : Nat)
  | i64Store (align : Nat) (offset : Nat)
  | select
  | block (body : List WasmInst)
  | br (depth : LabelIdx)
  | brIf (depth : LabelIdx)
  deriving Repr

mutual
  /-- Fast structural boolean equality for `WasmInst` (including nested `block`). -/
  def beqWasmInst : WasmInst → WasmInst → Bool
    | .i64Const a, .i64Const b => a == b
    | .localGet a, .localGet b => a == b
    | .localSet a, .localSet b => a == b
    | .i64Add, .i64Add => true
    | .i64Sub, .i64Sub => true
    | .i64Mul, .i64Mul => true
    | .i64And, .i64And => true
    | .i64Or, .i64Or => true
    | .i64Xor, .i64Xor => true
    | .i64Shl, .i64Shl => true
    | .i64ShrU, .i64ShrU => true
    | .i64ShrS, .i64ShrS => true
    | .i64Eq, .i64Eq => true
    | .i64Ne, .i64Ne => true
    | .i64LtS, .i64LtS => true
    | .i64LtU, .i64LtU => true
    | .i64GtS, .i64GtS => true
    | .i64GtU, .i64GtU => true
    | .i64LeS, .i64LeS => true
    | .i64LeU, .i64LeU => true
    | .i64Load a1 o1, .i64Load a2 o2 => a1 == a2 && o1 == o2
    | .i64Store a1 o1, .i64Store a2 o2 => a1 == a2 && o1 == o2
    | .select, .select => true
    | .block a, .block b => beqWasmList a b
    | .br a, .br b => a == b
    | .brIf a, .brIf b => a == b
    | _, _ => false

  /-- Fast structural boolean equality for `List WasmInst`. -/
  def beqWasmList : List WasmInst → List WasmInst → Bool
    | [], [] => true
    | a :: as, b :: bs => beqWasmInst a b && beqWasmList as bs
    | _, _ => false
end

mutual
  private theorem beqWasmInst_refl : ∀ (x : WasmInst), beqWasmInst x x = true
    | .i64Const _ => by simp [beqWasmInst]
    | .localGet _ => by simp [beqWasmInst]
    | .localSet _ => by simp [beqWasmInst]
    | .i64Add | .i64Sub | .i64Mul | .i64And | .i64Or | .i64Xor
    | .i64Shl | .i64ShrU | .i64ShrS | .i64Eq | .i64Ne | .i64LtS
    | .i64LtU | .i64GtS | .i64GtU | .i64LeS | .i64LeU | .select => rfl
    | .i64Load _ _ => by simp [beqWasmInst]
    | .i64Store _ _ => by simp [beqWasmInst]
    | .block body => by simp [beqWasmInst, beqWasmList_refl body]
    | .br _ => by simp [beqWasmInst]
    | .brIf _ => by simp [beqWasmInst]

  private theorem beqWasmList_refl : ∀ (xs : List WasmInst), beqWasmList xs xs = true
    | [] => rfl
    | x :: xs => by simp [beqWasmList, beqWasmInst_refl x, beqWasmList_refl xs]
end

mutual
  private theorem eq_of_beqWasmInst : ∀ (x y : WasmInst), beqWasmInst x y = true → x = y := by
    intro x y h
    cases x <;> cases y <;>
      first
      | exact Bool.noConfusion h
      | rfl
      | (simp only [beqWasmInst, beq_iff_eq] at h; rw [h])
      | (simp only [beqWasmInst, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2])
      | (simp only [beqWasmInst] at h; exact congrArg WasmInst.block (eq_of_beqWasmList _ _ h))

  private theorem eq_of_beqWasmList : ∀ (xs ys : List WasmInst), beqWasmList xs ys = true → xs = ys
    | [], [], _ => rfl
    | _ :: _, [], h => by simp [beqWasmList] at h
    | [], _ :: _, h => by simp [beqWasmList] at h
    | x :: xs, y :: ys, h => by
      simp [beqWasmList] at h
      rw [eq_of_beqWasmInst x y h.1, eq_of_beqWasmList xs ys h.2]
end

instance : DecidableEq WasmInst := fun x y =>
  if h : beqWasmInst x y = true then
    isTrue (eq_of_beqWasmInst x y h)
  else
    isFalse fun heq => h (heq ▸ beqWasmInst_refl x)

/-- Exact W3C WASM instruction + operand-swap flag covering ALL 10 `BlazeLir.IntCond`s (`ge` = swapped `le`). -/
def intCondToWasmSpec : BlazeLir.IntCond → WasmInst × Bool
  | .eq  => (.i64Eq, false)
  | .ne  => (.i64Ne, false)
  | .ult => (.i64LtU, false)
  | .ule => (.i64LeU, false)
  | .ugt => (.i64GtU, false)
  | .uge => (.i64LeU, true)
  | .slt => (.i64LtS, false)
  | .sle => (.i64LeS, false)
  | .sgt => (.i64GtS, false)
  | .sge => (.i64LeS, true)

/-! ### Exact W3C LEB128 & WebAssembly Binary Opcode Encoder/Decoder -/

/-- Structural fuel-bounded W3C unsigned LEB128 encoder (transparent to `decide` in kernel!). -/
def encodeUleb128Go : Nat → Nat → List (BitVec 8)
  | 0, n => [BitVec.ofNat 8 (n % 128)]
  | fuel + 1, n =>
    if n < 128 then
      [BitVec.ofNat 8 n]
    else
      BitVec.ofNat 8 (n % 128 + 128) :: encodeUleb128Go fuel (n / 128)

/-- W3C unsigned LEB128 encoder for arbitrary `Nat` (100% structural recursion). -/
def encodeUleb128 (n : Nat) : List (BitVec 8) :=
  encodeUleb128Go n n

/-- Streaming W3C unsigned LEB128 decoder. -/
def decodeUleb128 : List (BitVec 8) → Option (Nat × List (BitVec 8))
  | [] => none
  | b :: rest =>
    let low := b.toNat % 128
    if b.toNat < 128 then
      some (low, rest)
    else
      match decodeUleb128 rest with
      | some (hi, rem) => some (low + 128 * hi, rem)
      | none => none

private theorem decodeUleb128_encodeUleb128Go :
    ∀ (fuel n : Nat) (tail : List (BitVec 8)),
      n ≤ fuel →
      decodeUleb128 (encodeUleb128Go fuel n ++ tail) = some (n, tail) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n tail hle
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | succ k ih =>
    intro n tail hle
    unfold encodeUleb128Go
    split
    · rename_i hlt
      simp only [List.singleton_append, decodeUleb128, BitVec.toNat_ofNat]
      have hmod256 : n % 256 = n := Nat.mod_eq_of_lt (by omega)
      have hmod128 : n % 128 = n := Nat.mod_eq_of_lt hlt
      simp [hmod256, hlt, hmod128]
    · rename_i hge
      have hdiv_le : n / 128 ≤ k := by omega
      simp only [List.cons_append, decodeUleb128, BitVec.toNat_ofNat]
      have hrem_lt : n % 128 < 128 := Nat.mod_lt n (by omega)
      have hbyte : (n % 128 + 128) % 256 = n % 128 + 128 := Nat.mod_eq_of_lt (by omega)
      have hnlt : ¬(n % 128 + 128 < 128) := by omega
      have hlow : (n % 128 + 128) % 128 = n % 128 := by omega
      simp only [hbyte, hnlt, ↓reduceIte, ih (n / 128) tail hdiv_le, hlow,
        Option.some.injEq, Prod.mk.injEq, and_true]
      omega

/-- **Exact Unsigned LEB128 Binary Round-Trip**: `decodeUleb128 (encodeUleb128 n ++ tail) = some (n, tail)`. -/
theorem decodeUleb128_encodeUleb128 (n : Nat) (tail : List (BitVec 8)) :
    decodeUleb128 (encodeUleb128 n ++ tail) = some (n, tail) :=
  decodeUleb128_encodeUleb128Go n n tail (Nat.le_refl _)

/-- Structural fuel-bounded W3C signed LEB128 encoder (transparent to `decide` in kernel!). -/
def encodeSlebIntGo : Nat → Int → List (BitVec 8)
  | 0, z => [BitVec.ofNat 8 (z % 128).toNat]
  | fuel + 1, z =>
    if -64 ≤ z ∧ z < 64 then
      [BitVec.ofNat 8 (z % 128).toNat]
    else
      BitVec.ofNat 8 ((z % 128).toNat + 128) :: encodeSlebIntGo fuel (z / 128)

/-- Streaming W3C signed LEB128 decoder. -/
def decodeSlebInt : List (BitVec 8) → Option (Int × List (BitVec 8))
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then
      let v : Int := if b.toNat < 64 then (b.toNat : Int) else (b.toNat : Int) - 128
      some (v, rest)
    else
      let low : Int := ((b.toNat % 128) : Int)
      match decodeSlebInt rest with
      | some (hi, rem) => some (low + 128 * hi, rem)
      | none => none

private theorem decodeSlebInt_encodeSlebIntGo :
    ∀ (k : Nat) (z : Int) (tail : List (BitVec 8)),
      -(64 * (128 : Int) ^ k) ≤ z →
      z < 64 * (128 : Int) ^ k →
      decodeSlebInt (encodeSlebIntGo k z ++ tail) = some (z, tail) := by
  intro k
  induction k with
  | zero =>
    intro z tail hlo hhi
    simp only [Int.pow_zero, Int.mul_one] at hlo hhi
    simp only [encodeSlebIntGo, List.singleton_append, decodeSlebInt, BitVec.toNat_ofNat]
    have hnat_lt : (z % 128).toNat < 128 := by omega
    have hmod256 : (z % 128).toNat % 256 = (z % 128).toNat := Nat.mod_eq_of_lt (by omega)
    simp only [hmod256, hnat_lt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
    by_cases hneg : z < 0
    · have hnlt64 : ¬((z % 128).toNat < 64) := by omega
      simp only [hnlt64, ↓reduceIte]
      omega
    · have hlt64 : (z % 128).toNat < 64 := by omega
      simp only [hlt64, ↓reduceIte]
      omega
  | succ k ih =>
    intro z tail hlo hhi
    unfold encodeSlebIntGo
    split
    · rename_i hrange
      simp only [List.singleton_append, decodeSlebInt, BitVec.toNat_ofNat]
      have hnat_lt : (z % 128).toNat < 128 := by omega
      have hmod256 : (z % 128).toNat % 256 = (z % 128).toNat := Nat.mod_eq_of_lt (by omega)
      simp only [hmod256, hnat_lt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, and_true]
      by_cases hneg : z < 0
      · have hnlt64 : ¬((z % 128).toNat < 64) := by omega
        simp only [hnlt64, ↓reduceIte]
        omega
      · have hlt64 : (z % 128).toNat < 64 := by omega
        simp only [hlt64, ↓reduceIte]
        omega
    · rename_i hout
      have hpow : (128 : Int) ^ (k + 1) = (128 : Int) ^ k * 128 := Int.pow_succ _ _
      rw [hpow] at hlo hhi
      have hdiv_lo : -(64 * (128 : Int) ^ k) ≤ z / 128 := by omega
      have hdiv_hi : z / 128 < 64 * (128 : Int) ^ k := by omega
      simp only [List.cons_append, decodeSlebInt, BitVec.toNat_ofNat]
      have hmod256 : ((z % 128).toNat + 128) % 256 = (z % 128).toNat + 128 :=
        Nat.mod_eq_of_lt (by omega)
      have hnlt128 : ¬((z % 128).toNat + 128 < 128) := by omega
      simp only [hmod256, hnlt128, ↓reduceIte, ih (z / 128) tail hdiv_lo hdiv_hi,
        Option.some.injEq, Prod.mk.injEq, and_true]
      omega

/-- W3C 64-bit signed LEB128 encoder for `i64.const` (exact 10-byte structural upper bound for all `i64`). -/
def encodeSleb64 (v : BitVec 64) : List (BitVec 8) :=
  encodeSlebIntGo 10 v.toInt

/-- Streaming W3C 64-bit signed LEB128 decoder for `i64.const`. -/
def decodeSleb64 (bs : List (BitVec 8)) : Option (BitVec 64 × List (BitVec 8)) :=
  match decodeSlebInt bs with
  | some (z, rem) => some (BitVec.ofInt 64 z, rem)
  | none => none

/-- **Exact 64-bit Signed LEB128 Round-Trip** (`i64.const` immediate codec across ALL `2^64` values). -/
theorem decodeSleb64_encodeSleb64 (v : BitVec 64) (tail : List (BitVec 8)) :
    decodeSleb64 (encodeSleb64 v ++ tail) = some (v, tail) := by
  have hlo : -(64 * (128 : Int) ^ 10) ≤ v.toInt := by
    have := BitVec.le_toInt v; omega
  have hhi : v.toInt < 64 * (128 : Int) ^ 10 := by
    have := v.toInt_lt; omega
  simp [encodeSleb64, decodeSleb64, decodeSlebInt_encodeSlebIntGo 10 v.toInt tail hlo hhi, BitVec.ofInt_toInt]

mutual
  /-- Exact W3C WebAssembly Core binary opcode + LEB128 encoder for `WasmInst`. -/
  def encodeWasm : WasmInst → List (BitVec 8)
    | .i64Const v         => 0x42#8 :: encodeSleb64 v
    | .localGet idx       => 0x20#8 :: encodeUleb128 idx
    | .localSet idx       => 0x21#8 :: encodeUleb128 idx
    | .i64Add             => [0x7C#8]
    | .i64Sub             => [0x7D#8]
    | .i64Mul             => [0x7E#8]
    | .i64And             => [0x83#8]
    | .i64Or              => [0x84#8]
    | .i64Xor             => [0x85#8]
    | .i64Shl             => [0x86#8]
    | .i64ShrS            => [0x87#8]
    | .i64ShrU            => [0x88#8]
    | .i64Eq              => [0x51#8]
    | .i64Ne              => [0x52#8]
    | .i64LtS             => [0x53#8]
    | .i64LtU             => [0x54#8]
    | .i64GtS             => [0x55#8]
    | .i64GtU             => [0x56#8]
    | .i64LeS             => [0x57#8]
    | .i64LeU             => [0x58#8]
    | .i64Load align off  => 0x29#8 :: (encodeUleb128 align ++ encodeUleb128 off)
    | .i64Store align off => 0x37#8 :: (encodeUleb128 align ++ encodeUleb128 off)
    | .select             => [0x1B#8]
    | .block body         => 0x02#8 :: 0x40#8 :: (encodeWasmSeq body ++ [0x0B#8])
    | .br depth           => 0x0C#8 :: encodeUleb128 depth
    | .brIf depth         => 0x0D#8 :: encodeUleb128 depth

  /-- Encode a sequence of WebAssembly instructions to contiguous raw bytecode. -/
  def encodeWasmSeq : List WasmInst → List (BitVec 8)
    | [] => []
    | i :: rest => encodeWasm i ++ encodeWasmSeq rest
end

@[simp] theorem encodeWasmSeq_nil : encodeWasmSeq [] = [] := rfl

@[simp] theorem encodeWasmSeq_cons (i : WasmInst) (rest : List WasmInst) :
    encodeWasmSeq (i :: rest) = encodeWasm i ++ encodeWasmSeq rest := rfl

theorem encodeWasmSeq_append (xs ys : List WasmInst) :
    encodeWasmSeq (xs ++ ys) = encodeWasmSeq xs ++ encodeWasmSeq ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [encodeWasmSeq_cons, ih, List.append_assoc]

theorem encodeWasm_len_pos (i : WasmInst) : 1 ≤ (encodeWasm i).length := by
  cases i <;> simp [encodeWasm]

mutual
  /-- Fuel-indexed streaming W3C WebAssembly binary decoder (handles arbitrarily nested `block`). -/
  def decodeWasmFuel : Nat → List (BitVec 8) → Option (WasmInst × List (BitVec 8))
    | 0, _ => none
    | _, [] => none
    | fuel + 1, op :: rest =>
      match op.toNat with
      | 0x42 =>
        match decodeSleb64 rest with
        | some (v, rem) => some (.i64Const v, rem)
        | none => none
      | 0x20 =>
        match decodeUleb128 rest with
        | some (idx, rem) => some (.localGet idx, rem)
        | none => none
      | 0x21 =>
        match decodeUleb128 rest with
        | some (idx, rem) => some (.localSet idx, rem)
        | none => none
      | 0x7C => some (.i64Add, rest)
      | 0x7D => some (.i64Sub, rest)
      | 0x7E => some (.i64Mul, rest)
      | 0x83 => some (.i64And, rest)
      | 0x84 => some (.i64Or, rest)
      | 0x85 => some (.i64Xor, rest)
      | 0x86 => some (.i64Shl, rest)
      | 0x87 => some (.i64ShrS, rest)
      | 0x88 => some (.i64ShrU, rest)
      | 0x51 => some (.i64Eq, rest)
      | 0x52 => some (.i64Ne, rest)
      | 0x53 => some (.i64LtS, rest)
      | 0x54 => some (.i64LtU, rest)
      | 0x55 => some (.i64GtS, rest)
      | 0x56 => some (.i64GtU, rest)
      | 0x57 => some (.i64LeS, rest)
      | 0x58 => some (.i64LeU, rest)
      | 0x29 =>
        match decodeUleb128 rest with
        | some (align, rem1) =>
          match decodeUleb128 rem1 with
          | some (off, rem2) => some (.i64Load align off, rem2)
          | none => none
        | none => none
      | 0x37 =>
        match decodeUleb128 rest with
        | some (align, rem1) =>
          match decodeUleb128 rem1 with
          | some (off, rem2) => some (.i64Store align off, rem2)
          | none => none
        | none => none
      | 0x1B => some (.select, rest)
      | 0x0C =>
        match decodeUleb128 rest with
        | some (d, rem) => some (.br d, rem)
        | none => none
      | 0x0D =>
        match decodeUleb128 rest with
        | some (d, rem) => some (.brIf d, rem)
        | none => none
      | 0x02 =>
        match rest with
        | bt :: bodyBytes =>
          if bt == 0x40#8 then
            match decodeWasmUntilEndFuel fuel bodyBytes with
            | some (body, rem) => some (.block body, rem)
            | none => none
          else none
        | [] => none
      | _ => none

  /-- Decode instructions inside a `block` until the matching `0x0B` (`end`) opcode. -/
  def decodeWasmUntilEndFuel : Nat → List (BitVec 8) → Option (List WasmInst × List (BitVec 8))
    | 0, _ => none
    | _, [] => none
    | fuel + 1, b :: rest =>
      if b == 0x0B#8 then
        some ([], rest)
      else
        match decodeWasmFuel fuel (b :: rest) with
        | some (inst, rem1) =>
          match decodeWasmUntilEndFuel fuel rem1 with
          | some (more, rem2) => some (inst :: more, rem2)
          | none => none
        | none => none
end

/-- Decode a single WebAssembly instruction from the prefix of a raw byte stream. -/
def decodeWasm (bs : List (BitVec 8)) : Option (WasmInst × List (BitVec 8)) :=
  decodeWasmFuel bs.length bs

/-- Decode a full raw WebAssembly bytecode stream into `List WasmInst`. -/
def decodeWasmSeqFuel : Nat → List (BitVec 8) → Option (List WasmInst)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bs =>
    match decodeWasmFuel (fuel + 1) bs with
    | some (inst, rem) =>
      match decodeWasmSeqFuel fuel rem with
      | some more => some (inst :: more)
      | none => none
    | none => none

/-- Top-level streaming decoder for raw WebAssembly instruction byte streams. -/
def decodeWasmSeq (bs : List (BitVec 8)) : Option (List WasmInst) :=
  decodeWasmSeqFuel bs.length bs

private theorem encodeWasm_head_ne_end (i : WasmInst) :
    ∀ b rest, encodeWasm i = b :: rest → b ≠ 0x0B#8 := by
  cases i <;> intro b rest h <;> simp [encodeWasm] at h <;> rcases h with ⟨rfl, _⟩ <;> decide

private theorem decodeWasmFuel_roundtrip_aux :
    ∀ (n : Nat),
      (∀ (i : WasmInst) (tail : List (BitVec 8)),
        (encodeWasm i).length ≤ n →
        decodeWasmFuel n (encodeWasm i ++ tail) = some (i, tail)) ∧
      (∀ (is : List WasmInst) (tail : List (BitVec 8)),
        (encodeWasmSeq is).length + 1 ≤ n →
        decodeWasmUntilEndFuel n (encodeWasmSeq is ++ 0x0B#8 :: tail) = some (is, tail)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro i _ hlen
      have hpos := encodeWasm_len_pos i
      omega
    · intro is _ hlen
      omega
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · intro i tail hlen
      cases i with
      | i64Const v =>
        simp [encodeWasm, decodeWasmFuel, decodeSleb64_encodeSleb64]
      | localGet idx =>
        simp [encodeWasm, decodeWasmFuel, decodeUleb128_encodeUleb128]
      | localSet idx =>
        simp [encodeWasm, decodeWasmFuel, decodeUleb128_encodeUleb128]
      | i64Add => rfl
      | i64Sub => rfl
      | i64Mul => rfl
      | i64And => rfl
      | i64Or => rfl
      | i64Xor => rfl
      | i64Shl => rfl
      | i64ShrS => rfl
      | i64ShrU => rfl
      | i64Eq => rfl
      | i64Ne => rfl
      | i64LtS => rfl
      | i64LtU => rfl
      | i64GtS => rfl
      | i64GtU => rfl
      | i64LeS => rfl
      | i64LeU => rfl
      | i64Load align off =>
        simp [encodeWasm, decodeWasmFuel, List.append_assoc, decodeUleb128_encodeUleb128]
      | i64Store align off =>
        simp [encodeWasm, decodeWasmFuel, List.append_assoc, decodeUleb128_encodeUleb128]
      | select => rfl
      | br depth =>
        simp [encodeWasm, decodeWasmFuel, decodeUleb128_encodeUleb128]
      | brIf depth =>
        simp [encodeWasm, decodeWasmFuel, decodeUleb128_encodeUleb128]
      | block body =>
        simp only [encodeWasm, List.cons_append, List.append_assoc] at hlen ⊢
        simp only [List.length_cons, List.length_append] at hlen
        have hbody : (encodeWasmSeq body).length + 1 ≤ k := by omega
        simp [decodeWasmFuel, ih.2 body tail hbody]
    · intro is tail hlen
      cases is with
      | nil =>
        simp [encodeWasmSeq, decodeWasmUntilEndFuel]
      | cons i rest =>
        simp only [encodeWasmSeq_cons, List.append_assoc] at hlen ⊢
        simp only [List.length_append] at hlen
        have hpos := encodeWasm_len_pos i
        have hi_le : (encodeWasm i).length ≤ k := by omega
        have hrest_le : (encodeWasmSeq rest).length + 1 ≤ k := by omega
        cases hcons : encodeWasm i with
        | nil =>
          rw [hcons] at hpos; simp at hpos
        | cons b brest =>
          have hne : b ≠ 0x0B#8 := encodeWasm_head_ne_end i b brest hcons
          have hdec_i := ih.1 i (encodeWasmSeq rest ++ 0x0B#8 :: tail) hi_le
          rw [hcons] at hdec_i
          simp only [List.cons_append, decodeWasmUntilEndFuel]
          have hbeq : (b == 0x0B#8) = false := beq_false_of_ne hne
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          simp only [List.cons_append] at hdec_i
          simp only [hdec_i, ih.2 rest tail hrest_le]

/-- **Exact Single-Instruction W3C WASM Binary Round-Trip** (including nested `block`/`br`/`br_if`). -/
theorem decodeWasm_encodeWasm (i : WasmInst) (tail : List (BitVec 8)) :
    decodeWasm (encodeWasm i ++ tail) = some (i, tail) := by
  unfold decodeWasm
  apply (decodeWasmFuel_roundtrip_aux (encodeWasm i ++ tail).length).1
  simp

private theorem decodeWasmSeqFuel_encodeWasmSeq (is : List WasmInst) :
    ∀ fuel, (encodeWasmSeq is).length ≤ fuel →
      decodeWasmSeqFuel fuel (encodeWasmSeq is) = some is := by
  induction is with
  | nil =>
    intro fuel _
    simp [encodeWasmSeq, decodeWasmSeqFuel]
  | cons i rest ih =>
    intro fuel hlen
    cases fuel with
    | zero =>
      simp only [encodeWasmSeq_cons, List.length_append] at hlen
      have hpos := encodeWasm_len_pos i
      omega
    | succ k =>
      simp only [encodeWasmSeq_cons, List.length_append] at hlen ⊢
      have hpos := encodeWasm_len_pos i
      have hi_le : (encodeWasm i).length ≤ k + 1 := by omega
      have hrest_le : (encodeWasmSeq rest).length ≤ k := by omega
      have hdec_i := (decodeWasmFuel_roundtrip_aux (k + 1)).1 i (encodeWasmSeq rest) hi_le
      cases hcons : encodeWasm i with
      | nil => rw [hcons] at hpos; simp at hpos
      | cons b brest =>
        rw [hcons] at hdec_i
        simp only [List.cons_append] at hdec_i ⊢
        simp only [decodeWasmSeqFuel, hdec_i, ih k hrest_le]

/-- **Exact Sequence W3C WASM Binary Round-Trip**: `decodeWasmSeq (encodeWasmSeq code) = some code`. -/
theorem decodeWasmSeq_encodeWasmSeq (code : List WasmInst) :
    decodeWasmSeq (encodeWasmSeq code) = some code :=
  decodeWasmSeqFuel_encodeWasmSeq code (encodeWasmSeq code).length (Nat.le_refl _)

/-! ### Deterministic WebAssembly Stack-Machine Operational Semantics -/

/-- WebAssembly execution state: value stack, indexed locals, and bounds-checked linear memory. -/
structure WasmState where
  stack  : List (BitVec 64)
  locals : LocalIdx → BitVec 64
  mem    : WasmLinearMem

/-- Update a single WASM local variable. -/
def WasmState.setLocal (st : WasmState) (idx : LocalIdx) (v : BitVec 64) : WasmState :=
  { st with locals := fun k => if k == idx then v else st.locals k }

/-- Result of stepping a WebAssembly instruction or structured sequence. -/
inductive WasmStepResult where
  | cont (st : WasmState)
  | branch (depth : Nat) (st : WasmState)
  | trap

mutual
  /-- Deterministic single-instruction WebAssembly stack-machine operational semantics (`stepWasm`). -/
  def stepWasm (st : WasmState) : WasmInst → WasmStepResult
    | .i64Const v => .cont { st with stack := v :: st.stack }
    | .localGet idx => .cont { st with stack := st.locals idx :: st.stack }
    | .localSet idx =>
      match st.stack with
      | v :: rest => .cont ({ st with stack := rest }.setLocal idx v)
      | [] => .trap
    | .i64Add =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (c1 + c2) :: rest }
      | _ => .trap
    | .i64Sub =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (c1 - c2) :: rest }
      | _ => .trap
    | .i64Mul =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (c1 * c2) :: rest }
      | _ => .trap
    | .i64And =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (c1 &&& c2) :: rest }
      | _ => .trap
    | .i64Or =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (c1 ||| c2) :: rest }
      | _ => .trap
    | .i64Xor =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (c1 ^^^ c2) :: rest }
      | _ => .trap
    | .i64Shl =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (c1 <<< (c2.toNat % 64)) :: rest }
      | _ => .trap
    | .i64ShrU =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (c1 >>> (c2.toNat % 64)) :: rest }
      | _ => .trap
    | .i64ShrS =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := BitVec.sshiftRight c1 (c2.toNat % 64) :: rest }
      | _ => .trap
    | .i64Eq =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (if c1 == c2 then 1#64 else 0#64) :: rest }
      | _ => .trap
    | .i64Ne =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (if c1 != c2 then 1#64 else 0#64) :: rest }
      | _ => .trap
    | .i64LtS =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (if c1.slt c2 then 1#64 else 0#64) :: rest }
      | _ => .trap
    | .i64LtU =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (if c1.ult c2 then 1#64 else 0#64) :: rest }
      | _ => .trap
    | .i64GtS =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (if c2.slt c1 then 1#64 else 0#64) :: rest }
      | _ => .trap
    | .i64GtU =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (if c2.ult c1 then 1#64 else 0#64) :: rest }
      | _ => .trap
    | .i64LeS =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (if c1.sle c2 then 1#64 else 0#64) :: rest }
      | _ => .trap
    | .i64LeU =>
      match st.stack with
      | c2 :: c1 :: rest => .cont { st with stack := (if c1.ule c2 then 1#64 else 0#64) :: rest }
      | _ => .trap
    | .i64Load _align offset =>
      match st.stack with
      | base :: rest =>
        match wasmLoad64 st.mem base offset with
        | some v => .cont { st with stack := v :: rest }
        | none => .trap
      | [] => .trap
    | .i64Store _align offset =>
      match st.stack with
      | val :: base :: rest =>
        match wasmStore64 st.mem base offset val with
        | some mem' => .cont { st with stack := rest, mem := mem' }
        | none => .trap
      | _ => .trap
    | .select =>
      match st.stack with
      | c :: v2 :: v1 :: rest =>
        .cont { st with stack := (if c != 0#64 then v1 else v2) :: rest }
      | _ => .trap
    | .block body =>
      match stepWasmSeq st body with
      | .cont st' => .cont st'
      | .branch 0 st' => .cont st'
      | .branch (d + 1) st' => .branch d st'
      | .trap => .trap
    | .br depth => .branch depth st
    | .brIf depth =>
      match st.stack with
      | c :: rest =>
        let st' := { st with stack := rest }
        if c != 0#64 then .branch depth st' else .cont st'
      | [] => .trap

  /-- Execute a sequence of WebAssembly instructions, short-circuiting on `branch` or `trap`. -/
  def stepWasmSeq (st : WasmState) : List WasmInst → WasmStepResult
    | [] => .cont st
    | i :: rest =>
      match stepWasm st i with
      | .cont st' => stepWasmSeq st' rest
      | .branch d st' => .branch d st'
      | .trap => .trap
end

/-- Execute raw W3C WebAssembly bytecode bytes by decoding and running `stepWasmSeq`. -/
def execWasmBytes (st : WasmState) (bytes : List (BitVec 8)) : WasmStepResult :=
  match decodeWasmSeq bytes with
  | some code => stepWasmSeq st code
  | none => .trap

theorem stepWasm_deterministic (st : WasmState) (inst : WasmInst) (r1 r2 : WasmStepResult)
    (h1 : stepWasm st inst = r1) (h2 : stepWasm st inst = r2) : r1 = r2 := by
  rw [← h1, ← h2]

theorem stepWasmSeq_deterministic (st : WasmState) (code : List WasmInst) (r1 r2 : WasmStepResult)
    (h1 : stepWasmSeq st code = r1) (h2 : stepWasmSeq st code = r2) : r1 = r2 := by
  rw [← h1, ← h2]

@[simp] theorem stepWasmSeq_nil (st : WasmState) : stepWasmSeq st [] = .cont st := rfl

@[simp] theorem stepWasmSeq_cons (st : WasmState) (i : WasmInst) (rest : List WasmInst) :
    stepWasmSeq st (i :: rest) =
      match stepWasm st i with
      | .cont st' => stepWasmSeq st' rest
      | .branch d st' => .branch d st'
      | .trap => .trap := rfl

theorem stepWasmSeq_append (st st1 : WasmState) (xs ys : List WasmInst)
    (hx : stepWasmSeq st xs = .cont st1) :
    stepWasmSeq st (xs ++ ys) = stepWasmSeq st1 ys := by
  induction xs generalizing st with
  | nil =>
    simp only [stepWasmSeq_nil, WasmStepResult.cont.injEq] at hx
    subst hx
    rfl
  | cons i rest ih =>
    simp only [List.cons_append, stepWasmSeq_cons] at hx ⊢
    cases hi : stepWasm st i with
    | trap => simp [hi] at hx
    | branch d st' => simp [hi] at hx
    | cont st' =>
      simp only [hi] at hx
      exact ih st' hx

/-- **Structured Control Flow (`block` + `br 0`)**: an unconditional `br 0` exits its enclosing block cleanly, skipping trailing instructions. -/
theorem wasm_block_br_zero (st : WasmState) (dead : List WasmInst) :
    stepWasm st (.block (.br 0 :: dead)) = .cont st := by
  rfl

/-- **Structured Control Flow (`block` + `br_if 0`)**: conditional exit matches top-of-stack nonzero test. -/
theorem wasm_block_brIf_sound (st : WasmState) (c : BitVec 64) (rest : List (BitVec 64))
    (bodyAfter : List WasmInst) (hstk : st.stack = c :: rest) :
    stepWasm st (.block (.brIf 0 :: bodyAfter)) =
      if c != 0#64 then .cont { st with stack := rest }
      else match stepWasmSeq { st with stack := rest } bodyAfter with
        | .cont st' => .cont st'
        | .branch 0 st' => .cont st'
        | .branch (d + 1) st' => .branch d st'
        | .trap => .trap := by
  by_cases hc : (c != 0#64) = true
  · simp [stepWasm, stepWasmSeq, hstk, hc]
  · simp [stepWasm, stepWasmSeq, hstk, hc]

/-- All 10 `BlazeLir.IntCond` comparisons match W3C WASM `i64` comparison instructions bit-for-bit! -/
theorem wasm_cmp_matches_intCond (c : BlazeLir.IntCond) (a b : BitVec 64) (st : WasmState) :
    let (op, swapped) := intCondToWasmSpec c
    let stk := if swapped then a :: b :: st.stack else b :: a :: st.stack
    stepWasm { st with stack := stk } op =
      .cont { st with stack := (if evalIntCond c a b then 1#64 else 0#64) :: st.stack } := by
  cases c <;> rfl

/-! ### Certified `AIR → WASM` Translation Validator (`validateWasmLowering`) -/

/-- Local variable allocation map assigning each AIR SSA `ValId` to a WASM `LocalIdx`. -/
abbrev WasmLocalMap := ValId → LocalIdx

/-- State correspondence between AIR (`AirState`) and WASM (`WasmState`) on live SSA values. -/
def WasmLocalsAgree (lm : WasmLocalMap) (live : List ValId) (airSt : AirState) (wSt : WasmState) : Prop :=
  wSt.mem.data = airSt.mem ∧
  ∀ v ∈ live, wSt.locals (lm v) = airSt.env v

/-- Check that writing `lm dst` does not clobber any other live SSA value. -/
def wasmNoClobber (lm : WasmLocalMap) (dst : ValId) (live : List ValId) : Bool :=
  live.all (fun v => v == dst || lm v != lm dst)

/-- Linear-memory address validity predicate: `[base + off, base + off + 8)` fits in `[0, memBytes) ≤ maxMemBytes` with zero wraparound. -/
def MemAddrSafe (mode : WasmAddrMode) (memBytes : Nat) (base : BitVec 64) (off : Nat) : Prop :=
  base.toNat + off + 8 ≤ memBytes ∧ memBytes ≤ mode.maxMemBytes

private theorem memAddrSafe_inBounds (lm : WasmLinearMem) (base : BitVec 64) (off : Nat)
    (hsafe : MemAddrSafe lm.mode lm.memBytes base off) :
    wasmInBounds lm base off 8 = true ∧
    BitVec.ofNat 64 (effAddrNat lm.mode base off) = base + BitVec.ofNat 64 off := by
  rcases hsafe with ⟨h1, h2⟩
  cases hmode : lm.mode with
  | wasm32 =>
    rw [hmode] at h2
    simp only [WasmAddrMode.maxMemBytes] at h2
    have hbase32 : base.toNat < 2 ^ 32 := by omega
    have heff : effAddrNat .wasm32 base off = base.toNat + off := by
      simp [effAddrNat, Nat.mod_eq_of_lt hbase32]
    refine ⟨?_, ?_⟩
    · simp only [wasmInBounds, hmode, heff, WasmAddrMode.maxMemBytes, decide_eq_true_eq]
      exact ⟨h1, h2⟩
    · rw [heff, bitvec_ofNat_add]
  | wasm64 =>
    rw [hmode] at h2
    simp only [WasmAddrMode.maxMemBytes] at h2
    have heff : effAddrNat .wasm64 base off = base.toNat + off := rfl
    refine ⟨?_, ?_⟩
    · simp only [wasmInBounds, hmode, heff, WasmAddrMode.maxMemBytes, decide_eq_true_eq]
      exact ⟨h1, h2⟩
    · rw [heff, bitvec_ofNat_add]

/-- Single-instruction linear-memory safety predicate. -/
def AirInstMemSafe (mode : WasmAddrMode) (memBytes : Nat) (st : AirState) : AirInst → Prop
  | .load64 _ (.var base) => MemAddrSafe mode memBytes (st.env base) 0
  | .load64 _ (.binop .add (.var base) (.const off)) => MemAddrSafe mode memBytes (st.env base) off.toNat
  | .store64 (.var base) _ => MemAddrSafe mode memBytes (st.env base) 0
  | .store64 (.binop .add (.var base) (.const off)) _ => MemAddrSafe mode memBytes (st.env base) off.toNat
  | _ => True

/-- Dynamic linear-memory safety condition over an `AirInst` list: every memory access fits inside `[0, memBytes)`. -/
def AirInstsMemSafe (mode : WasmAddrMode) (memBytes : Nat) : AirState → List AirInst → Prop
  | _, [] => True
  | st, inst :: rest =>
    AirInstMemSafe mode memBytes st inst ∧
    (∀ st', execAirInst st inst = .ok st' → AirInstsMemSafe mode memBytes st' rest)

/-- Block-level linear-memory safety condition (trivially `True` for memory-free AIR blocks). -/
def AirBlockMemSafe (mode : WasmAddrMode) (memBytes : Nat) (blk : AirBlock) (st : AirState) : Prop :=
  AirInstsMemSafe mode memBytes st blk.insts

/-- Helper mapping pure AIR binary ops to their exact W3C WASM stack instruction. -/
def airBinOpToWasm? : Air.BinOp → Option WasmInst
  | .add    => some .i64Add
  | .addNuw => some .i64Add
  | .sub    => some .i64Sub
  | .subNuw => some .i64Sub
  | .mul    => some .i64Mul
  | .and    => some .i64And
  | .or     => some .i64Or
  | .xor    => some .i64Xor
  | .shl    => some .i64Shl
  | .lshr   => some .i64ShrU
  | .ashr   => some .i64ShrS
  | .udiv   => none
  | .urem   => none

/-- Computable single-instruction `AIR → WASM` lowering matcher. -/
def matchWasmInstLowering (lm : WasmLocalMap) (live : List ValId) (inst : AirInst)
    (code : List WasmInst) : Option (List ValId × List WasmInst) :=
  match inst with
  | .assume _ => some (live, code)
  | .load64 dst (.var base) =>
    match code with
    | .localGet lb :: .i64Load _ 0 :: .localSet ld :: rest =>
      if live.contains base && wasmNoClobber lm dst live &&
         lb == lm base && ld == lm dst
      then some (dst :: live, rest)
      else none
    | _ => none
  | .load64 dst (.binop .add (.var base) (.const off)) =>
    match code with
    | .localGet lb :: .i64Load _ woff :: .localSet ld :: rest =>
      if live.contains base && wasmNoClobber lm dst live &&
         lb == lm base && ld == lm dst && woff == off.toNat
      then some (dst :: live, rest)
      else none
    | _ => none
  | .store64 (.var base) (.var val) =>
    match code with
    | .localGet lb :: .localGet lv :: .i64Store _ 0 :: rest =>
      if live.contains base && live.contains val &&
         lb == lm base && lv == lm val
      then some (live, rest)
      else none
    | _ => none
  | .store64 (.binop .add (.var base) (.const off)) (.var val) =>
    match code with
    | .localGet lb :: .localGet lv :: .i64Store _ woff :: rest =>
      if live.contains base && live.contains val &&
         lb == lm base && lv == lm val && woff == off.toNat
      then some (live, rest)
      else none
    | _ => none
  | .assign dst rhs =>
    match rhs, code with
    | .var x, .localGet lx :: .localSet ld :: rest =>
      if live.contains x && wasmNoClobber lm dst live && lx == lm x && ld == lm dst
      then some (dst :: live, rest)
      else none
    | .const v, .i64Const imm :: .localSet ld :: rest =>
      if wasmNoClobber lm dst live && imm == v && ld == lm dst
      then some (dst :: live, rest)
      else none
    | .unop .not (.var x), .localGet lx :: .i64Const mask :: .i64Xor :: .localSet ld :: rest =>
      if live.contains x && wasmNoClobber lm dst live &&
         lx == lm x && mask == BitVec.allOnes 64 && ld == lm dst
      then some (dst :: live, rest)
      else none
    | .unop .neg (.var x), .i64Const z :: .localGet lx :: .i64Sub :: .localSet ld :: rest =>
      if live.contains x && wasmNoClobber lm dst live &&
         z == 0#64 && lx == lm x && ld == lm dst
      then some (dst :: live, rest)
      else none
    | .binop op (.var x) (.var y), .localGet lx :: .localGet ly :: wop :: .localSet ld :: rest =>
      if live.contains x && live.contains y && wasmNoClobber lm dst live &&
         lx == lm x && ly == lm y && ld == lm dst && airBinOpToWasm? op == some wop
      then some (dst :: live, rest)
      else none
    | .binop op (.var x) (.const c), .localGet lx :: .i64Const imm :: wop :: .localSet ld :: rest =>
      if live.contains x && wasmNoClobber lm dst live &&
         lx == lm x && imm == c && ld == lm dst && airBinOpToWasm? op == some wop
      then some (dst :: live, rest)
      else none
    | .cmp c (.var x) (.var y), .localGet l1 :: .localGet l2 :: wcmp :: .localSet ld :: rest =>
      let (expectedOp, swapped) := intCondToWasmSpec c
      let argsOk := if swapped then l1 == lm y && l2 == lm x else l1 == lm x && l2 == lm y
      if live.contains x && live.contains y && wasmNoClobber lm dst live &&
         argsOk && wcmp == expectedOp && ld == lm dst
      then some (dst :: live, rest)
      else none
    | .select (.var c) (.var t) (.var f),
      .localGet lt :: .localGet lf :: .localGet lc :: .select :: .localSet ld :: rest =>
      if live.contains c && live.contains t && live.contains f && wasmNoClobber lm dst live &&
         lt == lm t && lf == lm f && lc == lm c && ld == lm dst
      then some (dst :: live, rest)
      else none
    | .select (.cmp c (.var a) (.var b)) (.var t) (.var f),
      .localGet lt :: .localGet lf :: .localGet l1 :: .localGet l2 :: wcmp :: .select :: .localSet ld :: rest =>
      let (expectedOp, swapped) := intCondToWasmSpec c
      let argsOk := if swapped then l1 == lm b && l2 == lm a else l1 == lm a && l2 == lm b
      if live.contains a && live.contains b && live.contains t && live.contains f &&
         wasmNoClobber lm dst live &&
         lt == lm t && lf == lm f && argsOk && wcmp == expectedOp && ld == lm dst
      then some (dst :: live, rest)
      else none
    | _, _ => none
  | _ => none

/-- Match an entire list of AIR instructions against a WASM instruction list, returning remaining instructions for the return terminator. -/
def matchWasmInstsLowering (lm : WasmLocalMap) :
    List ValId → List AirInst → List WasmInst → Option (List ValId × List WasmInst)
  | live, [], rem => some (live, rem)
  | live, inst :: rest, code =>
    match matchWasmInstLowering lm live inst code with
    | none => none
    | some (live', code') => matchWasmInstsLowering lm live' rest code'

/--
**Computable Certified `AIR → WASM` Translation Validator (`validateWasmLowering`)**:
Returns `true` iff `code : List WasmInst` is a formally verified Wasm32/Wasm64 lowering of `air`
under local allocation map `lm`, leaving the return value on top of the WASM value stack.
-/
def validateWasmLowering (air : AirBlock) (code : List WasmInst) (lm : WasmLocalMap)
    (liveIn : List ValId) : Bool :=
  match matchWasmInstsLowering lm liveIn air.insts code with
  | none => false
  | some (liveOut, rem) =>
    match air.term, rem with
    | .ret (.var r), [.localGet lr] => liveOut.contains r && lr == lm r
    | _, _ => false

/--
**WASM Lowering Refinement & No-OOB-Trap Specification (`WasmLoweringRefines`)**:
Whenever `air` succeeds with `.ok (retVal, airMem')` on valid linear memory (`AirBlockMemSafe`),
running `code` on any agreeing `wSt` NEVER traps (returns `.cont wSt'`), preserves stack discipline
(`wSt'.stack = retVal :: wSt.stack`), preserves linear memory capacity, and matches `airMem'` byte-for-byte!
-/
def WasmLoweringRefines (air : AirBlock) (code : List WasmInst) (lm : WasmLocalMap)
    (liveIn : List ValId) : Prop :=
  ∀ (airSt : AirState) (wSt : WasmState),
    WasmLocalsAgree lm liveIn airSt wSt →
    AirBlockMemSafe wSt.mem.mode wSt.mem.memBytes air airSt →
    ∀ (retVal : BitVec 64) (airMem' : ByteMem),
      execAirBlock air airSt = .ok (retVal, airMem') →
      ∃ wSt', stepWasmSeq wSt code = .cont wSt' ∧
        wSt'.stack = retVal :: wSt.stack ∧
        wSt'.mem.data = airMem' ∧
        wSt'.mem.memBytes = wSt.mem.memBytes ∧
        wSt'.mem.mode = wSt.mem.mode

private theorem wasmLocalsAgree_setLocal (lm : WasmLocalMap) (live : List ValId) (dst : ValId)
    (val : BitVec 64) (airSt : AirState) (wSt : WasmState)
    (hagree : WasmLocalsAgree lm live airSt wSt)
    (hnc : wasmNoClobber lm dst live = true) :
    WasmLocalsAgree lm (dst :: live) (airSt.set dst val) (wSt.setLocal (lm dst) val) := by
  rcases hagree with ⟨hmem, hlive⟩
  simp only [wasmNoClobber, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hnc
  refine ⟨hmem, ?_⟩
  intro v hv
  cases hv with
  | head =>
    simp [WasmState.setLocal, AirState.set]
  | tail _ hv' =>
    rcases hnc v hv' with rfl | hne_loc
    · simp [WasmState.setLocal, AirState.set]
    · have hne_val : v ≠ dst := fun heq => hne_loc (congrArg lm heq)
      simp [WasmState.setLocal, hne_loc, hlive v hv', AirState.set_other airSt dst v val hne_val]

private theorem airBinOpToWasm?_sound (op : Air.BinOp) (wop : WasmInst)
    (h : airBinOpToWasm? op = some wop) (a b res : BitVec 64) (st : WasmState)
    (heval : evalBinOp op a b = .ok res) :
    stepWasm { st with stack := b :: a :: st.stack } wop =
      .cont { st with stack := res :: st.stack } := by
  cases op with
  | udiv | urem => simp [airBinOpToWasm?] at h
  | add | sub | mul | and | or | xor | shl | lshr | ashr =>
    simp only [airBinOpToWasm?, Option.some.injEq] at h
    subst h
    simp only [evalBinOp, Outcome.ok.injEq] at heval
    subst heval
    rfl
  | addNuw =>
    simp only [airBinOpToWasm?, Option.some.injEq] at h
    subst h
    simp only [evalBinOp] at heval
    split at heval
    · simp only [Outcome.ok.injEq] at heval; subst heval; rfl
    · cases heval
  | subNuw =>
    simp only [airBinOpToWasm?, Option.some.injEq] at h
    subst h
    simp only [evalBinOp] at heval
    split at heval
    · simp only [Outcome.ok.injEq] at heval; subst heval; rfl
    · cases heval

private theorem matchWasmInstLowering_sound
    (lm : WasmLocalMap) (live live' : List ValId) (inst : AirInst) (code code' : List WasmInst)
    (hm : matchWasmInstLowering lm live inst code = some (live', code')) :
    ∃ consumed, code = consumed ++ code' ∧
      ∀ (airSt airSt' : AirState) (wSt : WasmState),
        WasmLocalsAgree lm live airSt wSt →
        AirInstMemSafe wSt.mem.mode wSt.mem.memBytes airSt inst →
        execAirInst airSt inst = .ok airSt' →
        ∃ wSt', stepWasmSeq wSt consumed = .cont wSt' ∧
          wSt'.stack = wSt.stack ∧
          wSt'.mem.memBytes = wSt.mem.memBytes ∧
          wSt'.mem.mode = wSt.mem.mode ∧
          WasmLocalsAgree lm live' airSt' wSt' := by
  cases inst with
  | checkedBounds _ _ => simp [matchWasmInstLowering] at hm
  | assume cond =>
    simp only [matchWasmInstLowering, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    refine ⟨[], rfl, ?_⟩
    intro airSt airSt' wSt hagree _ hexec
    simp only [execAirInst] at hexec
    cases hc : evalExpr airSt.env cond with
    | ub | trap => simp [hc] at hexec
    | ok vc =>
      simp only [hc, Outcome.bind_ok] at hexec
      split at hexec
      · cases hexec
      · cases hexec
        exact ⟨wSt, rfl, rfl, rfl, rfl, hagree⟩
  | load64 dst addr =>
    cases addr with
    | var base =>
      cases code with
      | cons i1 rest1 =>
        cases i1 with
        | localGet lb =>
          cases rest1 with
          | cons i2 rest2 =>
            cases i2 with
            | i64Load al woff =>
              cases woff with
              | zero =>
                cases rest2 with
                | cons i3 rest3 =>
                  cases i3 with
                  | localSet ld =>
                    simp only [matchWasmInstLowering] at hm
                    split at hm
                    · rename_i hcond
                      simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                      rcases hcond with ⟨⟨⟨hbase, hnc⟩, hlb⟩, hld⟩
                      subst hlb; subst hld
                      refine ⟨[.localGet (lm base), .i64Load al 0, .localSet (lm dst)], rfl, ?_⟩
                      intro airSt airSt' wSt hagree hsafe hexec
                      simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      have hbase_mem : base ∈ live := List.contains_iff_mem.mp hbase
                      have hbase_eq : wSt.locals (lm base) = airSt.env base := hagree.2 base hbase_mem
                      rcases memAddrSafe_inBounds wSt.mem (airSt.env base) 0 hsafe with ⟨hib, heff⟩
                      have haddr0 : BitVec.ofNat 64 (effAddrNat wSt.mem.mode (airSt.env base) 0) = airSt.env base := by
                        rw [heff]; simp
                      refine ⟨wSt.setLocal (lm dst) (load64 airSt.mem (airSt.env base)), ?_, rfl, rfl, rfl,
                        wasmLocalsAgree_setLocal lm live dst _ airSt wSt hagree hnc⟩
                      simp [stepWasmSeq, stepWasm, hbase_eq, wasmLoad64, hib, haddr0, hagree.1]
                    · cases hm
                  | _ => simp [matchWasmInstLowering] at hm
                | nil => simp [matchWasmInstLowering] at hm
              | succ _ => simp [matchWasmInstLowering] at hm
            | _ => simp [matchWasmInstLowering] at hm
          | nil => simp [matchWasmInstLowering] at hm
        | _ => simp [matchWasmInstLowering] at hm
      | nil => simp [matchWasmInstLowering] at hm
    | binop op lhs rhs =>
      cases op with
      | add =>
        cases lhs with
        | var base =>
          cases rhs with
          | const off =>
            cases code with
            | cons i1 rest1 =>
              cases i1 with
              | localGet lb =>
                cases rest1 with
                | cons i2 rest2 =>
                  cases i2 with
                  | i64Load al woff =>
                    cases rest2 with
                    | cons i3 rest3 =>
                      cases i3 with
                      | localSet ld =>
                        simp only [matchWasmInstLowering] at hm
                        split at hm
                        · rename_i hcond
                          simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                          rcases hcond with ⟨⟨⟨⟨hbase, hnc⟩, hlb⟩, hld⟩, hoff⟩
                          subst hlb; subst hld; subst hoff
                          refine ⟨[.localGet (lm base), .i64Load al off.toNat, .localSet (lm dst)], rfl, ?_⟩
                          intro airSt airSt' wSt hagree hsafe hexec
                          simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                          subst hexec
                          have hbase_eq : wSt.locals (lm base) = airSt.env base :=
                            hagree.2 base (List.contains_iff_mem.mp hbase)
                          rcases memAddrSafe_inBounds wSt.mem (airSt.env base) off.toNat hsafe with ⟨hib, heff⟩
                          have haddr : BitVec.ofNat 64 (effAddrNat wSt.mem.mode (airSt.env base) off.toNat) =
                              airSt.env base + off := by
                            rw [heff, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                          refine ⟨wSt.setLocal (lm dst) (load64 airSt.mem (airSt.env base + off)), ?_,
                            rfl, rfl, rfl, wasmLocalsAgree_setLocal lm live dst _ airSt wSt hagree hnc⟩
                          simp [stepWasmSeq, stepWasm, hbase_eq, wasmLoad64, hib, haddr, hagree.1]
                        · cases hm
                      | _ => simp [matchWasmInstLowering] at hm
                    | nil => simp [matchWasmInstLowering] at hm
                  | _ => simp [matchWasmInstLowering] at hm
                | nil => simp [matchWasmInstLowering] at hm
              | _ => simp [matchWasmInstLowering] at hm
            | nil => simp [matchWasmInstLowering] at hm
          | _ => simp [matchWasmInstLowering] at hm
        | _ => simp [matchWasmInstLowering] at hm
      | _ => simp [matchWasmInstLowering] at hm
    | _ => simp [matchWasmInstLowering] at hm
  | store64 addr val =>
    cases val with
    | var v =>
      cases addr with
      | var base =>
        cases code with
        | cons i1 rest1 =>
          cases i1 with
          | localGet lb =>
            cases rest1 with
            | cons i2 rest2 =>
              cases i2 with
              | localGet lv =>
                cases rest2 with
                | cons i3 rest3 =>
                  cases i3 with
                  | i64Store al woff =>
                    cases woff with
                    | zero =>
                      simp only [matchWasmInstLowering] at hm
                      split at hm
                      · rename_i hcond
                        simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                        rcases hcond with ⟨⟨⟨hbase, hv⟩, hlb⟩, hlv⟩
                        subst hlb; subst hlv
                        refine ⟨[.localGet (lm base), .localGet (lm v), .i64Store al 0], rfl, ?_⟩
                        intro airSt airSt' wSt hagree hsafe hexec
                        simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                        subst hexec
                        have hbase_eq := hagree.2 base (List.contains_iff_mem.mp hbase)
                        have hv_eq := hagree.2 v (List.contains_iff_mem.mp hv)
                        rcases memAddrSafe_inBounds wSt.mem (airSt.env base) 0 hsafe with ⟨hib, heff⟩
                        have haddr0 : BitVec.ofNat 64 (effAddrNat wSt.mem.mode (airSt.env base) 0) =
                            airSt.env base := by rw [heff]; simp
                        refine ⟨{ wSt with mem := { wSt.mem with data := store64 airSt.mem (airSt.env base) (airSt.env v) } },
                          ?_, rfl, rfl, rfl, ⟨rfl, hagree.2⟩⟩
                        simp [stepWasmSeq, stepWasm, hbase_eq, hv_eq, wasmStore64, hib, haddr0, hagree.1]
                      · cases hm
                    | succ _ => simp [matchWasmInstLowering] at hm
                  | _ => simp [matchWasmInstLowering] at hm
                | nil => simp [matchWasmInstLowering] at hm
              | _ => simp [matchWasmInstLowering] at hm
            | nil => simp [matchWasmInstLowering] at hm
          | _ => simp [matchWasmInstLowering] at hm
        | nil => simp [matchWasmInstLowering] at hm
      | binop op lhs rhs =>
        cases op with
        | add =>
          cases lhs with
          | var base =>
            cases rhs with
            | const off =>
              cases code with
              | cons i1 rest1 =>
                cases i1 with
                | localGet lb =>
                  cases rest1 with
                  | cons i2 rest2 =>
                    cases i2 with
                    | localGet lv =>
                      cases rest2 with
                      | cons i3 rest3 =>
                        cases i3 with
                        | i64Store al woff =>
                          simp only [matchWasmInstLowering] at hm
                          split at hm
                          · rename_i hcond
                            simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                            rcases hcond with ⟨⟨⟨⟨hbase, hv⟩, hlb⟩, hlv⟩, hoff⟩
                            subst hlb; subst hlv; subst hoff
                            refine ⟨[.localGet (lm base), .localGet (lm v), .i64Store al off.toNat], rfl, ?_⟩
                            intro airSt airSt' wSt hagree hsafe hexec
                            simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                            subst hexec
                            have hbase_eq := hagree.2 base (List.contains_iff_mem.mp hbase)
                            have hv_eq := hagree.2 v (List.contains_iff_mem.mp hv)
                            rcases memAddrSafe_inBounds wSt.mem (airSt.env base) off.toNat hsafe with ⟨hib, heff⟩
                            have haddr : BitVec.ofNat 64 (effAddrNat wSt.mem.mode (airSt.env base) off.toNat) =
                                airSt.env base + off := by
                              rw [heff, BitVec.ofNat_toNat, BitVec.setWidth_eq]
                            refine ⟨{ wSt with mem := { wSt.mem with data := store64 airSt.mem (airSt.env base + off) (airSt.env v) } },
                              ?_, rfl, rfl, rfl, ⟨rfl, hagree.2⟩⟩
                            simp [stepWasmSeq, stepWasm, hbase_eq, hv_eq, wasmStore64, hib, haddr, hagree.1]
                          · cases hm
                        | _ => simp [matchWasmInstLowering] at hm
                      | nil => simp [matchWasmInstLowering] at hm
                    | _ => simp [matchWasmInstLowering] at hm
                  | nil => simp [matchWasmInstLowering] at hm
                | _ => simp [matchWasmInstLowering] at hm
              | nil => simp [matchWasmInstLowering] at hm
            | _ => simp [matchWasmInstLowering] at hm
          | _ => simp [matchWasmInstLowering] at hm
        | _ => simp [matchWasmInstLowering] at hm
      | _ => simp [matchWasmInstLowering] at hm
    | _ => simp [matchWasmInstLowering] at hm
  | assign dst rhs =>
    cases rhs with
    | var x =>
      cases code with
      | cons i1 rest1 =>
        cases i1 with
        | localGet lx =>
          cases rest1 with
          | cons i2 rest2 =>
            cases i2 with
            | localSet ld =>
              simp only [matchWasmInstLowering] at hm
              split at hm
              · rename_i hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨⟨hx, hnc⟩, hlx⟩, hld⟩
                subst hlx; subst hld
                refine ⟨[.localGet (lm x), .localSet (lm dst)], rfl, ?_⟩
                intro airSt airSt' wSt hagree _ hexec
                simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                subst hexec
                have hx_eq := hagree.2 x (List.contains_iff_mem.mp hx)
                refine ⟨wSt.setLocal (lm dst) (airSt.env x), ?_, rfl, rfl, rfl,
                  wasmLocalsAgree_setLocal lm live dst _ airSt wSt hagree hnc⟩
                simp [stepWasmSeq, stepWasm, hx_eq]
              · cases hm
            | _ => simp [matchWasmInstLowering] at hm
          | nil => simp [matchWasmInstLowering] at hm
        | _ => simp [matchWasmInstLowering] at hm
      | nil => simp [matchWasmInstLowering] at hm
    | const v =>
      cases code with
      | cons i1 rest1 =>
        cases i1 with
        | i64Const imm =>
          cases rest1 with
          | cons i2 rest2 =>
            cases i2 with
            | localSet ld =>
              simp only [matchWasmInstLowering] at hm
              split at hm
              · rename_i hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨hnc, himm⟩, hld⟩
                rcases himm with rfl; subst hld
                refine ⟨[.i64Const imm, .localSet (lm dst)], rfl, ?_⟩
                intro airSt airSt' wSt hagree _ hexec
                simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                subst hexec
                refine ⟨wSt.setLocal (lm dst) imm, ?_, rfl, rfl, rfl,
                  wasmLocalsAgree_setLocal lm live dst imm airSt wSt hagree hnc⟩
                simp [stepWasmSeq, stepWasm]
              · cases hm
            | _ => simp [matchWasmInstLowering] at hm
          | nil => simp [matchWasmInstLowering] at hm
        | _ => simp [matchWasmInstLowering] at hm
      | nil => simp [matchWasmInstLowering] at hm
    | unop uop a =>
      cases a with
      | var x =>
        cases uop with
        | not =>
          cases code with
          | cons i1 rest1 =>
            cases i1 with
            | localGet lx =>
              cases rest1 with
              | cons i2 rest2 =>
                cases i2 with
                | i64Const mask =>
                  cases rest2 with
                  | cons i3 rest3 =>
                    cases i3 with
                    | i64Xor =>
                      cases rest3 with
                      | cons i4 rest4 =>
                        cases i4 with
                        | localSet ld =>
                          simp only [matchWasmInstLowering] at hm
                          split at hm
                          · rename_i hcond
                            simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                            rcases hcond with ⟨⟨⟨⟨hx, hnc⟩, hlx⟩, hmask⟩, hld⟩
                            subst hlx; subst hmask; subst hld
                            refine ⟨[.localGet (lm x), .i64Const (BitVec.allOnes 64), .i64Xor, .localSet (lm dst)], rfl, ?_⟩
                            intro airSt airSt' wSt hagree _ hexec
                            simp only [execAirInst, evalExpr, evalUnOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                            subst hexec
                            have hx_eq := hagree.2 x (List.contains_iff_mem.mp hx)
                            have hnot : (airSt.env x ^^^ BitVec.allOnes 64) = ~~~(airSt.env x) := by
                              rw [BitVec.xor_allOnes]
                            refine ⟨wSt.setLocal (lm dst) (~~~airSt.env x), ?_, rfl, rfl, rfl,
                              wasmLocalsAgree_setLocal lm live dst _ airSt wSt hagree hnc⟩
                            simp only [stepWasmSeq, stepWasm, hx_eq, hnot]
                          · cases hm
                        | _ => simp [matchWasmInstLowering] at hm
                      | nil => simp [matchWasmInstLowering] at hm
                    | _ => simp [matchWasmInstLowering] at hm
                  | nil => simp [matchWasmInstLowering] at hm
                | _ => simp [matchWasmInstLowering] at hm
              | nil => simp [matchWasmInstLowering] at hm
            | _ => simp [matchWasmInstLowering] at hm
          | nil => simp [matchWasmInstLowering] at hm
        | neg =>
          cases code with
          | cons i1 rest1 =>
            cases i1 with
            | i64Const z =>
              cases rest1 with
              | cons i2 rest2 =>
                cases i2 with
                | localGet lx =>
                  cases rest2 with
                  | cons i3 rest3 =>
                    cases i3 with
                    | i64Sub =>
                      cases rest3 with
                      | cons i4 rest4 =>
                        cases i4 with
                        | localSet ld =>
                          simp only [matchWasmInstLowering] at hm
                          split at hm
                          · rename_i hcond
                            simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                            rcases hcond with ⟨⟨⟨⟨hx, hnc⟩, hz⟩, hlx⟩, hld⟩
                            subst hz; subst hlx; subst hld
                            refine ⟨[.i64Const 0#64, .localGet (lm x), .i64Sub, .localSet (lm dst)], rfl, ?_⟩
                            intro airSt airSt' wSt hagree _ hexec
                            simp only [execAirInst, evalExpr, evalUnOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                            subst hexec
                            have hx_eq := hagree.2 x (List.contains_iff_mem.mp hx)
                            have hneg : 0#64 - airSt.env x = -airSt.env x := by simp
                            refine ⟨wSt.setLocal (lm dst) (-airSt.env x), ?_, rfl, rfl, rfl,
                              wasmLocalsAgree_setLocal lm live dst _ airSt wSt hagree hnc⟩
                            simp [stepWasmSeq, stepWasm, hx_eq, hneg]
                          · cases hm
                        | _ => simp [matchWasmInstLowering] at hm
                      | nil => simp [matchWasmInstLowering] at hm
                    | _ => simp [matchWasmInstLowering] at hm
                  | nil => simp [matchWasmInstLowering] at hm
                | _ => simp [matchWasmInstLowering] at hm
              | nil => simp [matchWasmInstLowering] at hm
            | _ => simp [matchWasmInstLowering] at hm
          | nil => simp [matchWasmInstLowering] at hm
        | zext _ | trunc _ => simp [matchWasmInstLowering] at hm
      | _ => simp [matchWasmInstLowering] at hm
    | binop op lhs rhs =>
      cases lhs with
      | var x =>
        cases rhs with
        | var y =>
          cases code with
          | cons i1 rest1 =>
            cases i1 with
            | localGet lx =>
              cases rest1 with
              | cons i2 rest2 =>
                cases i2 with
                | localGet ly =>
                  cases rest2 with
                  | cons wop rest3 =>
                    cases rest3 with
                    | cons i4 rest4 =>
                      cases i4 with
                      | localSet ld =>
                        simp only [matchWasmInstLowering] at hm
                        split at hm
                        · rename_i hcond
                          simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                          rcases hcond with ⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hlx⟩, hly⟩, hld⟩, hop⟩
                          subst hlx; subst hly; subst hld
                          refine ⟨[.localGet (lm x), .localGet (lm y), wop, .localSet (lm dst)], rfl, ?_⟩
                          intro airSt airSt' wSt hagree _ hexec
                          simp only [execAirInst, evalExpr, Outcome.bind_ok] at hexec
                          cases hev : evalBinOp op (airSt.env x) (airSt.env y) with
                          | ub | trap => simp [hev] at hexec
                          | ok res =>
                            simp only [hev, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                            subst hexec
                            have hx_eq := hagree.2 x (List.contains_iff_mem.mp hx)
                            have hy_eq := hagree.2 y (List.contains_iff_mem.mp hy)
                            have hstep := airBinOpToWasm?_sound op wop hop (airSt.env x) (airSt.env y) res wSt hev
                            refine ⟨wSt.setLocal (lm dst) res, ?_, rfl, rfl, rfl,
                              wasmLocalsAgree_setLocal lm live dst res airSt wSt hagree hnc⟩
                            simp [stepWasmSeq, stepWasm, hx_eq, hy_eq, hstep]
                        · cases hm
                      | _ => simp [matchWasmInstLowering] at hm
                    | nil => simp [matchWasmInstLowering] at hm
                  | nil => simp [matchWasmInstLowering] at hm
                | _ => simp [matchWasmInstLowering] at hm
              | nil => simp [matchWasmInstLowering] at hm
            | _ => simp [matchWasmInstLowering] at hm
          | nil => simp [matchWasmInstLowering] at hm
        | const c =>
          cases code with
          | cons i1 rest1 =>
            cases i1 with
            | localGet lx =>
              cases rest1 with
              | cons i2 rest2 =>
                cases i2 with
                | i64Const imm =>
                  cases rest2 with
                  | cons wop rest3 =>
                    cases rest3 with
                    | cons i4 rest4 =>
                      cases i4 with
                      | localSet ld =>
                        simp only [matchWasmInstLowering] at hm
                        split at hm
                        · rename_i hcond
                          simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                          rcases hcond with ⟨⟨⟨⟨⟨hx, hnc⟩, hlx⟩, himm⟩, hld⟩, hop⟩
                          subst hlx; rcases himm with rfl; subst hld
                          refine ⟨[.localGet (lm x), .i64Const imm, wop, .localSet (lm dst)], rfl, ?_⟩
                          intro airSt airSt' wSt hagree _ hexec
                          simp only [execAirInst, evalExpr, Outcome.bind_ok] at hexec
                          cases hev : evalBinOp op (airSt.env x) imm with
                          | ub | trap => simp [hev] at hexec
                          | ok res =>
                            simp only [hev, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                            subst hexec
                            have hx_eq := hagree.2 x (List.contains_iff_mem.mp hx)
                            have hstep := airBinOpToWasm?_sound op wop hop (airSt.env x) imm res wSt hev
                            refine ⟨wSt.setLocal (lm dst) res, ?_, rfl, rfl, rfl,
                              wasmLocalsAgree_setLocal lm live dst res airSt wSt hagree hnc⟩
                            simp [stepWasmSeq, stepWasm, hx_eq, hstep]
                        · cases hm
                      | _ => simp [matchWasmInstLowering] at hm
                    | nil => simp [matchWasmInstLowering] at hm
                  | nil => simp [matchWasmInstLowering] at hm
                | _ => simp [matchWasmInstLowering] at hm
              | nil => simp [matchWasmInstLowering] at hm
            | _ => simp [matchWasmInstLowering] at hm
          | nil => simp [matchWasmInstLowering] at hm
        | _ => simp [matchWasmInstLowering] at hm
      | _ => simp [matchWasmInstLowering] at hm
    | cmp c lhs rhs =>
      cases lhs with
      | var x =>
        cases rhs with
        | var y =>
          cases code with
          | cons i1 rest1 =>
            cases i1 with
            | localGet l1 =>
              cases rest1 with
              | cons i2 rest2 =>
                cases i2 with
                | localGet l2 =>
                  cases rest2 with
                  | cons wcmp rest3 =>
                    cases rest3 with
                    | cons i4 rest4 =>
                      cases i4 with
                      | localSet ld =>
                        cases hspec : intCondToWasmSpec c with
                        | mk expOp swapped =>
                          cases swapped with
                          | false =>
                            simp only [matchWasmInstLowering, hspec, Bool.false_eq_true, ↓reduceIte] at hm
                            split at hm
                            · rename_i hcond
                              simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                              rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, ⟨hl1, hl2⟩⟩, hwcmp⟩, hld⟩
                              subst hl1; subst hl2; rcases hwcmp with rfl; subst hld
                              refine ⟨[.localGet (lm x), .localGet (lm y), wcmp, .localSet (lm dst)], rfl, ?_⟩
                              intro airSt airSt' wSt hagree _ hexec
                              simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                              subst hexec
                              have hx_eq := hagree.2 x (List.contains_iff_mem.mp hx)
                              have hy_eq := hagree.2 y (List.contains_iff_mem.mp hy)
                              have hcmp_thm := wasm_cmp_matches_intCond c (airSt.env x) (airSt.env y) wSt
                              simp only [hspec, Bool.false_eq_true, ↓reduceIte] at hcmp_thm
                              refine ⟨wSt.setLocal (lm dst) (if evalIntCond c (airSt.env x) (airSt.env y) then 1#64 else 0#64),
                                ?_, rfl, rfl, rfl,
                                wasmLocalsAgree_setLocal lm live dst _ airSt wSt hagree hnc⟩
                              simp [stepWasmSeq, stepWasm, hx_eq, hy_eq, hcmp_thm]
                            · cases hm
                          | true =>
                            simp only [matchWasmInstLowering, hspec, ↓reduceIte] at hm
                            split at hm
                            · rename_i hcond
                              simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                              rcases hcond with ⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, ⟨hl1, hl2⟩⟩, hwcmp⟩, hld⟩
                              subst hl1; subst hl2; rcases hwcmp with rfl; subst hld
                              refine ⟨[.localGet (lm y), .localGet (lm x), wcmp, .localSet (lm dst)], rfl, ?_⟩
                              intro airSt airSt' wSt hagree _ hexec
                              simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                              subst hexec
                              have hx_eq := hagree.2 x (List.contains_iff_mem.mp hx)
                              have hy_eq := hagree.2 y (List.contains_iff_mem.mp hy)
                              have hcmp_thm := wasm_cmp_matches_intCond c (airSt.env x) (airSt.env y) wSt
                              simp only [hspec, ↓reduceIte] at hcmp_thm
                              refine ⟨wSt.setLocal (lm dst) (if evalIntCond c (airSt.env x) (airSt.env y) then 1#64 else 0#64),
                                ?_, rfl, rfl, rfl,
                                wasmLocalsAgree_setLocal lm live dst _ airSt wSt hagree hnc⟩
                              simp [stepWasmSeq, stepWasm, hx_eq, hy_eq, hcmp_thm]
                            · cases hm
                      | _ => simp [matchWasmInstLowering] at hm
                    | nil => simp [matchWasmInstLowering] at hm
                  | nil => simp [matchWasmInstLowering] at hm
                | _ => simp [matchWasmInstLowering] at hm
              | nil => simp [matchWasmInstLowering] at hm
            | _ => simp [matchWasmInstLowering] at hm
          | nil => simp [matchWasmInstLowering] at hm
        | _ => simp [matchWasmInstLowering] at hm
      | _ => simp [matchWasmInstLowering] at hm
    | select cond tv fv =>
      cases tv with
      | var t =>
        cases fv with
        | var f =>
          cases cond with
          | var c =>
            cases code with
            | cons i1 rest1 =>
              cases i1 with
              | localGet lt =>
                cases rest1 with
                | cons i2 rest2 =>
                  cases i2 with
                  | localGet lf =>
                    cases rest2 with
                    | cons i3 rest3 =>
                      cases i3 with
                      | localGet lc =>
                        cases rest3 with
                        | cons i4 rest4 =>
                          cases i4 with
                          | select =>
                            cases rest4 with
                            | cons i5 rest5 =>
                              cases i5 with
                              | localSet ld =>
                                simp only [matchWasmInstLowering] at hm
                                split at hm
                                · rename_i hcond
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                                  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hc, ht⟩, hf⟩, hnc⟩, hlt⟩, hlf⟩, hlc⟩, hld⟩
                                  subst hlt; subst hlf; subst hlc; subst hld
                                  refine ⟨[.localGet (lm t), .localGet (lm f), .localGet (lm c), .select, .localSet (lm dst)], rfl, ?_⟩
                                  intro airSt airSt' wSt hagree _ hexec
                                  simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                                  subst hexec
                                  have hc_eq := hagree.2 c (List.contains_iff_mem.mp hc)
                                  have ht_eq := hagree.2 t (List.contains_iff_mem.mp ht)
                                  have hf_eq := hagree.2 f (List.contains_iff_mem.mp hf)
                                  refine ⟨wSt.setLocal (lm dst) (if airSt.env c != 0#64 then airSt.env t else airSt.env f),
                                    ?_, rfl, rfl, rfl,
                                    wasmLocalsAgree_setLocal lm live dst _ airSt wSt hagree hnc⟩
                                  simp [stepWasmSeq, stepWasm, hc_eq, ht_eq, hf_eq]
                                · cases hm
                              | _ => simp [matchWasmInstLowering] at hm
                            | nil => simp [matchWasmInstLowering] at hm
                          | _ => simp [matchWasmInstLowering] at hm
                        | nil => simp [matchWasmInstLowering] at hm
                      | _ => simp [matchWasmInstLowering] at hm
                    | nil => simp [matchWasmInstLowering] at hm
                  | _ => simp [matchWasmInstLowering] at hm
                | nil => simp [matchWasmInstLowering] at hm
              | _ => simp [matchWasmInstLowering] at hm
            | nil => simp [matchWasmInstLowering] at hm
          | cmp c ca cb =>
            cases ca with
            | var a =>
              cases cb with
              | var b =>
                cases code with
                | cons i1 rest1 =>
                  cases i1 with
                  | localGet lt =>
                    cases rest1 with
                    | cons i2 rest2 =>
                      cases i2 with
                      | localGet lf =>
                        cases rest2 with
                        | cons i3 rest3 =>
                          cases i3 with
                          | localGet l1 =>
                            cases rest3 with
                            | cons i4 rest4 =>
                              cases i4 with
                              | localGet l2 =>
                                cases rest4 with
                                | cons wcmp rest5 =>
                                  cases rest5 with
                                  | cons i6 rest6 =>
                                    cases i6 with
                                    | select =>
                                      cases rest6 with
                                      | cons i7 rest7 =>
                                        cases i7 with
                                        | localSet ld =>
                                          cases hspec : intCondToWasmSpec c with
                                          | mk expOp swapped =>
                                            cases swapped with
                                            | false =>
                                              simp only [matchWasmInstLowering, hspec, Bool.false_eq_true, ↓reduceIte] at hm
                                              split at hm
                                              · rename_i hcond
                                                simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                                                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                                                rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, hf⟩, hnc⟩, hlt⟩, hlf⟩, ⟨hl1, hl2⟩⟩, hwcmp⟩, hld⟩
                                                subst hlt; subst hlf; subst hl1; subst hl2; rcases hwcmp with rfl; subst hld
                                                refine ⟨[.localGet (lm t), .localGet (lm f), .localGet (lm a), .localGet (lm b), wcmp, .select, .localSet (lm dst)], rfl, ?_⟩
                                                intro airSt airSt' wSt hagree _ hexec
                                                simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                                                subst hexec
                                                have ha_eq := hagree.2 a (List.contains_iff_mem.mp ha)
                                                have hb_eq := hagree.2 b (List.contains_iff_mem.mp hb)
                                                have ht_eq := hagree.2 t (List.contains_iff_mem.mp ht)
                                                have hf_eq := hagree.2 f (List.contains_iff_mem.mp hf)
                                                let wStBase : WasmState := { wSt with stack := airSt.env f :: airSt.env t :: wSt.stack }
                                                have hcmp_thm := wasm_cmp_matches_intCond c (airSt.env a) (airSt.env b) wStBase
                                                simp only [hspec, Bool.false_eq_true, ↓reduceIte] at hcmp_thm
                                                refine ⟨wSt.setLocal (lm dst)
                                                  (if (if evalIntCond c (airSt.env a) (airSt.env b) then 1#64 else 0#64) != 0#64
                                                   then airSt.env t else airSt.env f),
                                                  ?_, rfl, rfl, rfl,
                                                  wasmLocalsAgree_setLocal lm live dst _ airSt wSt hagree hnc⟩
                                                simp only [stepWasmSeq, stepWasm, ht_eq, hf_eq, ha_eq, hb_eq]
                                                change (match stepWasm { wStBase with stack := airSt.env b :: airSt.env a :: wStBase.stack } wcmp with
                                                  | .cont st' => stepWasmSeq st' [.select, .localSet (lm dst)]
                                                  | .branch d st' => .branch d st'
                                                  | .trap => .trap) = _
                                                rw [hcmp_thm]
                                                simp [stepWasmSeq, stepWasm, wStBase]
                                              · cases hm
                                            | true =>
                                              simp only [matchWasmInstLowering, hspec, ↓reduceIte] at hm
                                              split at hm
                                              · rename_i hcond
                                                simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩
                                                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                                                rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, hf⟩, hnc⟩, hlt⟩, hlf⟩, ⟨hl1, hl2⟩⟩, hwcmp⟩, hld⟩
                                                subst hlt; subst hlf; subst hl1; subst hl2; rcases hwcmp with rfl; subst hld
                                                refine ⟨[.localGet (lm t), .localGet (lm f), .localGet (lm b), .localGet (lm a), wcmp, .select, .localSet (lm dst)], rfl, ?_⟩
                                                intro airSt airSt' wSt hagree _ hexec
                                                simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                                                subst hexec
                                                have ha_eq := hagree.2 a (List.contains_iff_mem.mp ha)
                                                have hb_eq := hagree.2 b (List.contains_iff_mem.mp hb)
                                                have ht_eq := hagree.2 t (List.contains_iff_mem.mp ht)
                                                have hf_eq := hagree.2 f (List.contains_iff_mem.mp hf)
                                                let wStBase : WasmState := { wSt with stack := airSt.env f :: airSt.env t :: wSt.stack }
                                                have hcmp_thm := wasm_cmp_matches_intCond c (airSt.env a) (airSt.env b) wStBase
                                                simp only [hspec, ↓reduceIte] at hcmp_thm
                                                refine ⟨wSt.setLocal (lm dst)
                                                  (if (if evalIntCond c (airSt.env a) (airSt.env b) then 1#64 else 0#64) != 0#64
                                                   then airSt.env t else airSt.env f),
                                                  ?_, rfl, rfl, rfl,
                                                  wasmLocalsAgree_setLocal lm live dst _ airSt wSt hagree hnc⟩
                                                simp only [stepWasmSeq, stepWasm, ht_eq, hf_eq, ha_eq, hb_eq]
                                                change (match stepWasm { wStBase with stack := airSt.env a :: airSt.env b :: wStBase.stack } wcmp with
                                                  | .cont st' => stepWasmSeq st' [.select, .localSet (lm dst)]
                                                  | .branch d st' => .branch d st'
                                                  | .trap => .trap) = _
                                                rw [hcmp_thm]
                                                simp [stepWasmSeq, stepWasm, wStBase]
                                              · cases hm
                                        | _ => simp [matchWasmInstLowering] at hm
                                      | nil => simp [matchWasmInstLowering] at hm
                                    | _ => simp [matchWasmInstLowering] at hm
                                  | nil => simp [matchWasmInstLowering] at hm
                                | nil => simp [matchWasmInstLowering] at hm
                              | _ => simp [matchWasmInstLowering] at hm
                            | nil => simp [matchWasmInstLowering] at hm
                          | _ => simp [matchWasmInstLowering] at hm
                        | nil => simp [matchWasmInstLowering] at hm
                      | _ => simp [matchWasmInstLowering] at hm
                    | nil => simp [matchWasmInstLowering] at hm
                  | _ => simp [matchWasmInstLowering] at hm
                | nil => simp [matchWasmInstLowering] at hm
              | _ => simp [matchWasmInstLowering] at hm
            | _ => simp [matchWasmInstLowering] at hm
          | _ => simp [matchWasmInstLowering] at hm
        | _ => simp [matchWasmInstLowering] at hm
      | _ => simp [matchWasmInstLowering] at hm
    | assume _ _ => simp [matchWasmInstLowering] at hm

private theorem matchWasmInstsLowering_sound
    (lm : WasmLocalMap) (insts : List AirInst) :
    ∀ (live liveOut : List ValId) (code rem : List WasmInst),
      matchWasmInstsLowering lm live insts code = some (liveOut, rem) →
      ∃ consumed, code = consumed ++ rem ∧
        ∀ (airSt airSt' : AirState) (wSt : WasmState),
          WasmLocalsAgree lm live airSt wSt →
          AirInstsMemSafe wSt.mem.mode wSt.mem.memBytes airSt insts →
          execAirInsts airSt insts = .ok airSt' →
          ∃ wSt', stepWasmSeq wSt consumed = .cont wSt' ∧
            wSt'.stack = wSt.stack ∧
            wSt'.mem.memBytes = wSt.mem.memBytes ∧
            wSt'.mem.mode = wSt.mem.mode ∧
            WasmLocalsAgree lm liveOut airSt' wSt' := by
  induction insts with
  | nil =>
    intro live liveOut code rem hm
    simp only [matchWasmInstsLowering, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩
    refine ⟨[], rfl, ?_⟩
    intro airSt airSt' wSt hagree _ hexec
    simp only [execAirInsts_nil, Outcome.ok.injEq] at hexec
    subst hexec
    exact ⟨wSt, rfl, rfl, rfl, rfl, hagree⟩
  | cons inst rest ih =>
    intro live liveOut code rem hm
    simp only [matchWasmInstsLowering] at hm
    cases h1 : matchWasmInstLowering lm live inst code with
    | none => simp [h1] at hm
    | some pair =>
      rcases pair with ⟨live1, code1⟩
      simp only [h1] at hm
      rcases matchWasmInstLowering_sound lm live live1 inst code code1 h1 with ⟨c1, hcode1, hstep1⟩
      rcases ih live1 liveOut code1 rem hm with ⟨c2, hcode2, hstep2⟩
      refine ⟨c1 ++ c2, by rw [hcode1, hcode2, List.append_assoc], ?_⟩
      intro airSt airSt' wSt hagree hsafe hexec
      simp only [execAirInsts_cons] at hexec
      cases hinst : execAirInst airSt inst with
      | ub | trap => simp [hinst] at hexec
      | ok airMid =>
        simp only [hinst, Outcome.bind_ok] at hexec
        rcases hsafe with ⟨hsafe1, hsafeRest⟩
        rcases hstep1 airSt airMid wSt hagree hsafe1 hinst with ⟨wMid, hw1, hstk1, hmb1, hmode1, hagreeMid⟩
        have hsafe2 : AirInstsMemSafe wMid.mem.mode wMid.mem.memBytes airMid rest := by
          rw [hmode1, hmb1]; exact hsafeRest airMid hinst
        rcases hstep2 airMid airSt' wMid hagreeMid hsafe2 hexec with ⟨wEnd, hw2, hstk2, hmb2, hmode2, hagreeEnd⟩
        refine ⟨wEnd, ?_, hstk2.trans hstk1, hmb2.trans hmb1, hmode2.trans hmode1, hagreeEnd⟩
        rw [stepWasmSeq_append wSt wMid c1 c2 hw1]
        exact hw2

/--
**Master Soundness Theorem (`validateWasmLowering_sound`)**:
Any WebAssembly lowering accepted by `validateWasmLowering` refines `BlazeAir` semantics AND
never traps out-of-bounds on valid linear memory (`Wasm32` or `Wasm64`)!
-/
theorem validateWasmLowering_sound
    (air : AirBlock) (code : List WasmInst) (lm : WasmLocalMap) (liveIn : List ValId)
    (hval : validateWasmLowering air code lm liveIn = true) :
    WasmLoweringRefines air code lm liveIn := by
  unfold validateWasmLowering at hval
  cases hm : matchWasmInstsLowering lm liveIn air.insts code with
  | none => simp [hm] at hval
  | some pair =>
    rcases pair with ⟨liveOut, rem⟩
    simp only [hm] at hval
    cases hterm : air.term with
    | jmp _ | br _ _ _ => simp [hterm] at hval
    | ret rExpr =>
      cases rExpr with
      | var r =>
        cases rem with
        | nil => simp [hterm] at hval
        | cons i1 rest1 =>
          cases i1 with
          | localGet lr =>
            cases rest1 with
            | nil =>
              simp only [hterm, Bool.and_eq_true, beq_iff_eq] at hval
              rcases hval with ⟨hr, hlr⟩
              subst hlr
              rcases matchWasmInstsLowering_sound lm air.insts liveIn liveOut code [.localGet (lm r)] hm with
                ⟨consumed, hcode, hsteps⟩
              intro airSt wSt hagree hsafe retVal airMem' hblk
              simp only [execAirBlock, hterm] at hblk
              cases hi : execAirInsts airSt air.insts with
              | ub | trap => simp [hi] at hblk
              | ok airEnd =>
                simp only [hi, Outcome.bind_ok, evalExpr, Outcome.ok.injEq, Prod.mk.injEq] at hblk
                rcases hblk with ⟨rfl, rfl⟩
                rcases hsteps airSt airEnd wSt hagree hsafe hi with
                  ⟨wEnd, hwEnd, hstkEnd, hmbEnd, hmodeEnd, hagreeEnd⟩
                have hr_eq : wEnd.locals (lm r) = airEnd.env r :=
                  hagreeEnd.2 r (List.contains_iff_mem.mp hr)
                refine ⟨{ wEnd with stack := airEnd.env r :: wEnd.stack }, ?_, ?_, hagreeEnd.1, hmbEnd, hmodeEnd⟩
                · rw [hcode, stepWasmSeq_append wSt wEnd consumed [.localGet (lm r)] hwEnd]
                  simp [stepWasmSeq, stepWasm, hr_eq]
                · simp [hstkEnd]
            | cons _ _ => simp [hterm] at hval
          | _ => simp [hterm] at hval
      | _ => simp [hterm] at hval

/--
**Composed Multi-Stage Pass Chain + WASM Lowering Soundness (`validatePassChainAndWasmLowering_sound`)**:
Combines `validateAirPassChain` (unoptimized → optimized AIR) with `validateWasmLowering`!
-/
theorem validatePassChainAndWasmLowering_sound
    (before : AirBlock) (mids : List AirBlock) (after : AirBlock)
    (code : List WasmInst) (lm : WasmLocalMap) (liveIn : List ValId)
    (hchain : validateAirPassChain before mids after = true)
    (hlow : validateWasmLowering after code lm liveIn = true) :
    ∀ (airSt : AirState) (wSt : WasmState),
      WasmLocalsAgree lm liveIn airSt wSt →
      AirBlockMemSafe wSt.mem.mode wSt.mem.memBytes after airSt →
      ∀ (retVal : BitVec 64) (airMem' : ByteMem),
        execAirBlock before airSt = .ok (retVal, airMem') →
        ∃ wSt', stepWasmSeq wSt code = .cont wSt' ∧
          wSt'.stack = retVal :: wSt.stack ∧
          wSt'.mem.data = airMem' ∧
          wSt'.mem.memBytes = wSt.mem.memBytes ∧
          wSt'.mem.mode = wSt.mem.mode := by
  have href := validateAirPassChain_sound before mids after hchain
  have hlo := validateWasmLowering_sound after code lm liveIn hlow
  intro airSt wSt hagree hsafe retVal airMem' hblk
  have hafter : execAirBlock after airSt = .ok (retVal, airMem') := by
    have hne : execAirBlock before airSt ≠ .ub := by rw [hblk]; intro h; cases h
    rw [href airSt hne, hblk]
  exact hlo airSt wSt hagree hsafe retVal airMem' hafter

/--
**Raw W3C WASM Bytecode End-to-End Soundness (`validateWasmLowering_raw_bytes_sound`)**:
Executing raw encoded WASM bytecode `encodeWasmSeq code` via `execWasmBytes` (decode + execute)
refines `BlazeAir` and never traps OOB on valid linear memory!
-/
theorem validateWasmLowering_raw_bytes_sound
    (air : AirBlock) (code : List WasmInst) (lm : WasmLocalMap) (liveIn : List ValId)
    (hval : validateWasmLowering air code lm liveIn = true) :
    ∀ (airSt : AirState) (wSt : WasmState),
      WasmLocalsAgree lm liveIn airSt wSt →
      AirBlockMemSafe wSt.mem.mode wSt.mem.memBytes air airSt →
      ∀ (retVal : BitVec 64) (airMem' : ByteMem),
        execAirBlock air airSt = .ok (retVal, airMem') →
        ∃ wSt', execWasmBytes wSt (encodeWasmSeq code) = .cont wSt' ∧
          wSt'.stack = retVal :: wSt.stack ∧
          wSt'.mem.data = airMem' ∧
          wSt'.mem.memBytes = wSt.mem.memBytes ∧
          wSt'.mem.mode = wSt.mem.mode := by
  have hlo := validateWasmLowering_sound air code lm liveIn hval
  intro airSt wSt hagree hsafe retVal airMem' hblk
  rcases hlo airSt wSt hagree hsafe retVal airMem' hblk with ⟨wSt', hseq, hrest⟩
  refine ⟨wSt', ?_, hrest⟩
  simp [execWasmBytes, decodeWasmSeq_encodeWasmSeq, hseq]


/-! ============================================================================
    PART 2: GPU DATA-PARALLEL THREAD-GROUP SEMANTICS & RACE-FREE VALIDATION
    ============================================================================ -/

/-- Contiguous half-open byte range `[base, base + len)` in 64-bit address space. -/
structure ByteRange where
  base : Nat
  len  : Nat
  deriving DecidableEq, Repr

/-- Separation-Logic spatial disjointness of two byte ranges: `r1 * r2`. -/
def DisjointRanges (r1 r2 : ByteRange) : Prop :=
  r1.base + r1.len ≤ r2.base ∨ r2.base + r2.len ≤ r1.base

theorem disjointRanges_symm {r1 r2 : ByteRange} (h : DisjointRanges r1 r2) :
    DisjointRanges r2 r1 :=
  h.elim Or.inr Or.inl

/-- Memory agreement on every byte inside range `r`. -/
def MemAgreeOn (r : ByteRange) (m1 m2 : ByteMem) : Prop :=
  ∀ q : BitVec 64, r.base ≤ q.toNat → q.toNat < r.base + r.len → m1 q = m2 q

theorem memAgreeOn_refl (r : ByteRange) (m : ByteMem) : MemAgreeOn r m m :=
  fun _ _ _ => rfl

theorem memAgreeOn_load64 {r : ByteRange} {m1 m2 : ByteMem} (h : MemAgreeOn r m1 m2)
    (a : BitVec 64) (ha : a.toNat + 8 ≤ 2 ^ 64)
    (hlo : r.base ≤ a.toNat) (hhi : a.toNat + 8 ≤ r.base + r.len) :
    load64 m1 a = load64 m2 a := by
  have hb : ∀ k : Nat, k < 8 → m1 (a + BitVec.ofNat 64 k) = m2 (a + BitVec.ofNat 64 k) := by
    intro k hk
    have hto := bitvec_toNat_add_nat_no_wrap a k (by omega)
    exact h (a + BitVec.ofNat 64 k) (by omega) (by omega)
  have h0 : m1 a = m2 a := h a hlo (by omega)
  unfold load64
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

/-- A recorded 64-bit little-endian write `(addr, val)`. -/
abbrev WriteOp := BitVec 64 × BitVec 64

/-- Apply a chronological list of 64-bit writes to a flat `ByteMem`. -/
def applyWrites (m : ByteMem) : List WriteOp → ByteMem
  | [] => m
  | (a, v) :: rest => applyWrites (store64 m a v) rest

@[simp] theorem applyWrites_nil (m : ByteMem) : applyWrites m [] = m := rfl

@[simp] theorem applyWrites_cons (m : ByteMem) (a v : BitVec 64) (rest : List WriteOp) :
    applyWrites m ((a, v) :: rest) = applyWrites (store64 m a v) rest := rfl

theorem applyWrites_append (m : ByteMem) (ws1 ws2 : List WriteOp) :
    applyWrites m (ws1 ++ ws2) = applyWrites (applyWrites m ws1) ws2 := by
  induction ws1 generalizing m with
  | nil => rfl
  | cons w rest ih =>
    rcases w with ⟨a, v⟩
    simp only [List.cons_append, applyWrites_cons]
    exact ih (store64 m a v)

/-- Separation-Logic write confinement: every 8-byte write in `ws` falls strictly inside `r` without 64-bit wrap. -/
def WritesInRange (r : ByteRange) (ws : List WriteOp) : Prop :=
  ∀ w ∈ ws, w.1.toNat + 8 ≤ 2 ^ 64 ∧ r.base ≤ w.1.toNat ∧ w.1.toNat + 8 ≤ r.base + r.len

theorem writesInRange_nil (r : ByteRange) : WritesInRange r [] := by
  intro w hw; cases hw

theorem writesInRange_append {r : ByteRange} {ws1 ws2 : List WriteOp}
    (h1 : WritesInRange r ws1) (h2 : WritesInRange r ws2) :
    WritesInRange r (ws1 ++ ws2) := by
  intro w hw
  rcases List.mem_append.mp hw with hm1 | hm2
  · exact h1 w hm1
  · exact h2 w hm2

theorem applyWrites_byte_outside (m : ByteMem) (r : ByteRange) (ws : List WriteOp) (q : BitVec 64)
    (hws : WritesInRange r ws)
    (hout : q.toNat < r.base ∨ r.base + r.len ≤ q.toNat) :
    applyWrites m ws q = m q := by
  induction ws generalizing m with
  | nil => rfl
  | cons w rest ih =>
    rcases w with ⟨a, v⟩
    have hw : a.toNat + 8 ≤ 2 ^ 64 ∧ r.base ≤ a.toNat ∧ a.toNat + 8 ≤ r.base + r.len :=
      hws (a, v) (List.Mem.head rest)
    have hrest : WritesInRange r rest := fun u hu => hws u (List.Mem.tail _ hu)
    rw [applyWrites_cons, ih (store64 m a v) hrest]
    exact store64_byte_outside m a q v hw.1 (by omega)

theorem applyWrites_memAgreeOn_disjoint (m : ByteMem) (rW rR : ByteRange) (ws : List WriteOp)
    (hws : WritesInRange rW ws) (hdisj : DisjointRanges rW rR) :
    MemAgreeOn rR (applyWrites m ws) m := by
  intro q hlo hhi
  apply applyWrites_byte_outside m rW ws q hws
  rcases hdisj with h1 | h2 <;> omega

theorem applyWrites_load64_disjoint (m : ByteMem) (rW rR : ByteRange) (ws : List WriteOp)
    (a : BitVec 64) (hws : WritesInRange rW ws) (hdisj : DisjointRanges rW rR)
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hlo : rR.base ≤ a.toNat) (hhi : a.toNat + 8 ≤ rR.base + rR.len) :
    load64 (applyWrites m ws) a = load64 m a :=
  memAgreeOn_load64 (applyWrites_memAgreeOn_disjoint m rW rR ws hws hdisj) a ha hlo hhi

private theorem applyWrites_store64_comm (m : ByteMem) (r1 r2 : ByteRange) (ws1 : List WriteOp)
    (a2 v2 : BitVec 64)
    (hws1 : WritesInRange r1 ws1) (hdisj : DisjointRanges r1 r2)
    (ha2 : a2.toNat + 8 ≤ 2 ^ 64) (hlo2 : r2.base ≤ a2.toNat) (hhi2 : a2.toNat + 8 ≤ r2.base + r2.len) :
    store64 (applyWrites m ws1) a2 v2 = applyWrites (store64 m a2 v2) ws1 := by
  induction ws1 generalizing m with
  | nil => rfl
  | cons w rest ih =>
    rcases w with ⟨a1, v1⟩
    have hw1 := hws1 (a1, v1) (List.Mem.head rest)
    dsimp only at hw1
    have hrest : WritesInRange r1 rest := fun u hu => hws1 u (List.Mem.tail _ hu)
    have hdisj12 : a1.toNat + 8 ≤ a2.toNat ∨ a2.toNat + 8 ≤ a1.toNat := by
      rcases hdisj with h | h <;> omega
    simp only [applyWrites_cons]
    rw [ih (store64 m a1 v1) hrest, store64_comm_disjoint m a1 a2 v1 v2 hw1.1 ha2 hdisj12]

/-- **Separation-Logic Write-Log Commutativity**: applying two spatially disjoint write logs commutes exactly! -/
theorem applyWrites_comm_disjoint (m : ByteMem) (r1 r2 : ByteRange) (ws1 ws2 : List WriteOp)
    (h1 : WritesInRange r1 ws1) (h2 : WritesInRange r2 ws2) (hdisj : DisjointRanges r1 r2) :
    applyWrites (applyWrites m ws1) ws2 = applyWrites (applyWrites m ws2) ws1 := by
  induction ws2 generalizing m with
  | nil => rfl
  | cons w rest ih =>
    rcases w with ⟨a2, v2⟩
    have hw2 := h2 (a2, v2) (List.Mem.head rest)
    have hrest : WritesInRange r2 rest := fun u hu => h2 u (List.Mem.tail _ hu)
    simp only [applyWrites_cons]
    rw [applyWrites_store64_comm m r1 r2 ws1 a2 v2 h1 hdisj hw2.1 hw2.2.1 hw2.2.2]
    exact ih (store64 m a2 v2) hrest

/-! ### GPU Workgroup Geometry, SIMT Lane Instructions & Barrier Grid Semantics -/

/-- GPU thread-group / workgroup memory geometry specification. -/
structure GpuWorkgroupSpec where
  numThreads : Nat
  inBase     : BitVec 64
  inSize     : Nat
  outBase    : BitVec 64
  outStride  : Nat
  sharedSize : Nat
  deriving DecidableEq, Repr

/-- Exclusive per-thread output footprint `[outBase + tid * outStride, outBase + (tid + 1) * outStride)`. -/
def laneWriteRange (spec : GpuWorkgroupSpec) (tid : Nat) : ByteRange :=
  ⟨spec.outBase.toNat + tid * spec.outStride, spec.outStride⟩

/-- Aggregate output buffer range `[outBase, outBase + numThreads * outStride)`. -/
def allOutputRange (spec : GpuWorkgroupSpec) : ByteRange :=
  ⟨spec.outBase.toNat, spec.numThreads * spec.outStride⟩

/-- Read-only global input buffer range `[inBase, inBase + inSize)`. -/
def inputRange (spec : GpuWorkgroupSpec) : ByteRange :=
  ⟨spec.inBase.toNat, spec.inSize⟩

/-- **Spatial Ownership Theorem**: distinct lanes `t1 ≠ t2` own strictly disjoint output slices! -/
theorem laneWriteRange_disjoint (spec : GpuWorkgroupSpec) (t1 t2 : Nat) (hne : t1 ≠ t2) :
    DisjointRanges (laneWriteRange spec t1) (laneWriteRange spec t2) := by
  unfold DisjointRanges laneWriteRange
  dsimp only
  by_cases hlt : t1 < t2
  · left
    have hle : t1 + 1 ≤ t2 := hlt
    have hmul : (t1 + 1) * spec.outStride ≤ t2 * spec.outStride := Nat.mul_le_mul_right spec.outStride hle
    have hadd : t1 * spec.outStride + spec.outStride = (t1 + 1) * spec.outStride := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  · right
    have hle : t2 + 1 ≤ t1 := by omega
    have hmul : (t2 + 1) * spec.outStride ≤ t1 * spec.outStride := Nat.mul_le_mul_right spec.outStride hle
    have hadd : t2 * spec.outStride + spec.outStride = (t2 + 1) * spec.outStride := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem laneWriteRange_sub_allOutput (spec : GpuWorkgroupSpec) (tid : Nat) (ht : tid < spec.numThreads) :
    (allOutputRange spec).base ≤ (laneWriteRange spec tid).base ∧
    (laneWriteRange spec tid).base + (laneWriteRange spec tid).len ≤
      (allOutputRange spec).base + (allOutputRange spec).len := by
  unfold allOutputRange laneWriteRange
  dsimp only
  have hle : tid + 1 ≤ spec.numThreads := ht
  have hmul : (tid + 1) * spec.outStride ≤ spec.numThreads * spec.outStride :=
    Nat.mul_le_mul_right spec.outStride hle
  have hadd : tid * spec.outStride + spec.outStride = (tid + 1) * spec.outStride := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

theorem laneWriteRange_disjoint_input (spec : GpuWorkgroupSpec) (tid : Nat)
    (ht : tid < spec.numThreads)
    (hio : DisjointRanges (allOutputRange spec) (inputRange spec)) :
    DisjointRanges (laneWriteRange spec tid) (inputRange spec) := by
  have hsub := laneWriteRange_sub_allOutput spec tid ht
  unfold DisjointRanges at hio ⊢
  rcases hio with h1 | h2 <;> omega

/-- Virtual per-lane GPU scalar register index. -/
abbrev GpuReg := Nat

/-- Core SIMT/SIMD GPU lane instructions (arithmetic, comparisons, select, global/shared memory, barrier). -/
inductive GpuInst where
  | movTid (rd : GpuReg)
  | movReg (rd rs : GpuReg)
  | movImm (rd : GpuReg) (imm : BitVec 64)
  | unop (op : Air.UnOp) (rd rs : GpuReg)
  | binop (op : Air.BinOp) (rd rx ry : GpuReg)
  | binopImm (op : Air.BinOp) (rd rx : GpuReg) (imm : BitVec 64)
  | cmp (c : IntCond) (rd rx ry : GpuReg)
  | select (rd rc rt rf : GpuReg)
  | loadGlobal (rd raddr : GpuReg) (off : Nat)
  | storeGlobal (raddr rval : GpuReg) (off : Nat)
  | loadShared (rd raddr : GpuReg) (off : Nat)
  | storeShared (raddr rval : GpuReg) (off : Nat)
  | barrier
  deriving DecidableEq, Repr

/-- Total GPU ALU evaluation matching `Air.evalBinOp` on all defined operations. -/
def evalGpuBinOp (op : Air.BinOp) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .add | .addNuw => a + b
  | .sub | .subNuw => a - b
  | .mul           => a * b
  | .udiv          => if b == 0#64 then 0#64 else a / b
  | .urem          => if b == 0#64 then 0#64 else a % b
  | .and           => a &&& b
  | .or            => a ||| b
  | .xor           => a ^^^ b
  | .shl           => a <<< (b.toNat % 64)
  | .lshr          => a >>> (b.toNat % 64)
  | .ashr          => BitVec.sshiftRight a (b.toNat % 64)

theorem evalGpuBinOp_matches_air (op : Air.BinOp) (a b res : BitVec 64)
    (h : evalBinOp op a b = .ok res) :
    evalGpuBinOp op a b = res := by
  cases op with
  | add | sub | mul | and | or | xor | shl | lshr | ashr =>
    simp only [evalBinOp, Outcome.ok.injEq] at h
    exact h
  | udiv | urem =>
    simp only [evalBinOp] at h
    split at h
    · cases h
    · rename_i hne
      simp only [Outcome.ok.injEq] at h
      simp [evalGpuBinOp, hne, h]
  | addNuw | subNuw =>
    simp only [evalBinOp] at h
    split at h
    · simp only [Outcome.ok.injEq] at h; exact h
    · cases h

/-- Per-lane GPU execution state with thread ID, register file, global/shared buffers, and write logs. -/
structure GpuLaneState where
  tid       : Nat
  regs      : GpuReg → BitVec 64
  globalMem : ByteMem
  sharedMem : ByteMem
  globalLog : List WriteOp
  sharedLog : List WriteOp

/-- Update one GPU lane register. -/
def GpuLaneState.setReg (st : GpuLaneState) (r : GpuReg) (v : BitVec 64) : GpuLaneState :=
  { st with regs := fun k => if k == r then v else st.regs k }

/-- Deterministic single-instruction SIMT lane step. -/
def stepGpuInst (st : GpuLaneState) : GpuInst → GpuLaneState
  | .movTid rd => st.setReg rd (BitVec.ofNat 64 st.tid)
  | .movReg rd rs => st.setReg rd (st.regs rs)
  | .movImm rd imm => st.setReg rd imm
  | .unop op rd rs => st.setReg rd (evalUnOp op (st.regs rs))
  | .binop op rd rx ry => st.setReg rd (evalGpuBinOp op (st.regs rx) (st.regs ry))
  | .binopImm op rd rx imm => st.setReg rd (evalGpuBinOp op (st.regs rx) imm)
  | .cmp c rd rx ry => st.setReg rd (if evalIntCond c (st.regs rx) (st.regs ry) then 1#64 else 0#64)
  | .select rd rc rt rf => st.setReg rd (if st.regs rc != 0#64 then st.regs rt else st.regs rf)
  | .loadGlobal rd raddr off =>
    st.setReg rd (load64 st.globalMem (st.regs raddr + BitVec.ofNat 64 off))
  | .storeGlobal raddr rval off =>
    let a := st.regs raddr + BitVec.ofNat 64 off
    let v := st.regs rval
    { st with globalMem := store64 st.globalMem a v, globalLog := st.globalLog ++ [(a, v)] }
  | .loadShared rd raddr off =>
    st.setReg rd (load64 st.sharedMem (st.regs raddr + BitVec.ofNat 64 off))
  | .storeShared raddr rval off =>
    let a := st.regs raddr + BitVec.ofNat 64 off
    let v := st.regs rval
    { st with sharedMem := store64 st.sharedMem a v, sharedLog := st.sharedLog ++ [(a, v)] }
  | .barrier => st

/-- Execute a list of GPU instructions on a single lane. -/
def execGpuInsts (st : GpuLaneState) : List GpuInst → GpuLaneState
  | [] => st
  | i :: rest => execGpuInsts (stepGpuInst st i) rest

@[simp] theorem execGpuInsts_nil (st : GpuLaneState) : execGpuInsts st [] = st := rfl

@[simp] theorem execGpuInsts_cons (st : GpuLaneState) (i : GpuInst) (rest : List GpuInst) :
    execGpuInsts st (i :: rest) = execGpuInsts (stepGpuInst st i) rest := rfl

theorem execGpuInsts_append (st : GpuLaneState) (xs ys : List GpuInst) :
    execGpuInsts st (xs ++ ys) = execGpuInsts (execGpuInsts st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons i rest ih => exact ih (stepGpuInst st i)

theorem execGpuInsts_tid (st : GpuLaneState) (code : List GpuInst) :
    (execGpuInsts st code).tid = st.tid := by
  induction code generalizing st with
  | nil => rfl
  | cons i rest ih =>
    rw [execGpuInsts_cons, ih]
    cases i <;> rfl

/-- Exact write-log faithfulness: `globalMem` after `execGpuInsts` equals applying the recorded delta writes! -/
theorem execGpuInsts_log_faithful (code : List GpuInst) :
    ∀ (st : GpuLaneState),
      ∃ delta,
        (execGpuInsts st code).globalLog = st.globalLog ++ delta ∧
        (execGpuInsts st code).globalMem = applyWrites st.globalMem delta := by
  induction code with
  | nil =>
    intro st
    exact ⟨[], by simp, rfl⟩
  | cons i rest ih =>
    intro st
    rcases ih (stepGpuInst st i) with ⟨dRest, hlogRest, hmemRest⟩
    cases i with
    | storeGlobal raddr rval off =>
      let a := st.regs raddr + BitVec.ofNat 64 off
      let v := st.regs rval
      refine ⟨(a, v) :: dRest, ?_, ?_⟩
      · rw [execGpuInsts_cons, hlogRest]
        simp [stepGpuInst, a, v, List.append_assoc]
      · rw [execGpuInsts_cons, hmemRest]
        simp [stepGpuInst, a, v, applyWrites_cons]
    | movTid _ | movReg _ _ | movImm _ _ | unop _ _ _ | binop _ _ _ _ | binopImm _ _ _ _
    | cmp _ _ _ _ | select _ _ _ _ | loadGlobal _ _ _ | loadShared _ _ _
    | storeShared _ _ _ | barrier =>
      refine ⟨dRest, ?_, ?_⟩
      · rw [execGpuInsts_cons, hlogRest]; rfl
      · rw [execGpuInsts_cons, hmemRest]; rfl

theorem execGpuInsts_globalMem_eq_applyWrites (st : GpuLaneState) (code : List GpuInst)
    (hempty : st.globalLog = []) :
    (execGpuInsts st code).globalMem = applyWrites st.globalMem (execGpuInsts st code).globalLog := by
  rcases execGpuInsts_log_faithful code st with ⟨delta, hlog, hmem⟩
  rw [hempty, List.nil_append] at hlog
  rw [hlog, hmem]

/-- Complete GPU thread-group / workgroup state (`GpuGrid`). -/
structure GpuGrid where
  spec      : GpuWorkgroupSpec
  laneRegs  : Nat → (GpuReg → BitVec 64)
  globalMem : ByteMem
  sharedMem : ByteMem

/-- Execute lane `tid` on `grid`, committing its global/shared memory writes in place. -/
def execGpuLaneOnGrid (grid : GpuGrid) (kernel : List GpuInst) (tid : Nat) : GpuGrid :=
  let st0 : GpuLaneState := ⟨tid, grid.laneRegs tid, grid.globalMem, grid.sharedMem, [], []⟩
  let st1 := execGpuInsts st0 kernel
  { grid with
      laneRegs  := fun t => if t == tid then st1.regs else grid.laneRegs t
      globalMem := st1.globalMem
      sharedMem := st1.sharedMem }

/-- Execute a workgroup across ANY concurrent thread schedule `sched : List Nat`! -/
def execGpuGridSchedule (grid : GpuGrid) (kernel : List GpuInst) : List Nat → GpuGrid
  | [] => grid
  | tid :: rest => execGpuGridSchedule (execGpuLaneOnGrid grid kernel tid) kernel rest

/-- Canonical sequential lane-order execution `[0, 1, ..., numThreads - 1]`. -/
def execGpuGridSequential (grid : GpuGrid) (kernel : List GpuInst) : GpuGrid :=
  execGpuGridSchedule grid kernel (List.range grid.spec.numThreads)

/-- Execute a multi-phase barrier-synchronized GPU kernel with an arbitrary per-phase schedule! -/
def execGpuMultiPhaseSchedule (grid : GpuGrid) : List (List GpuInst × List Nat) → GpuGrid
  | [] => grid
  | (phase, sched) :: rest =>
    execGpuMultiPhaseSchedule (execGpuGridSchedule grid phase sched) rest

/--
**Separation-Logic Disjoint Workgroup Ownership (`GpuDisjointWrites`)**:
Across EVERY pair of distinct threads `t1 ≠ t2` in `[0, numThreads)` and EVERY memory state,
lane `t1`'s writes lie strictly inside `laneWriteRange spec t1`, lane `t2`'s writes lie strictly
inside `laneWriteRange spec t2`, and the two footprints are spatially disjoint (`r1 * r2`)!
-/
def GpuDisjointWrites (spec : GpuWorkgroupSpec) (kernel : List GpuInst)
    (laneRegs0 : Nat → GpuReg → BitVec 64) : Prop :=
  ∀ (t1 t2 : Nat) (m1 m2 sh1 sh2 : ByteMem),
    t1 < spec.numThreads → t2 < spec.numThreads → t1 ≠ t2 →
    let ws1 := (execGpuInsts ⟨t1, laneRegs0 t1, m1, sh1, [], []⟩ kernel).globalLog
    let ws2 := (execGpuInsts ⟨t2, laneRegs0 t2, m2, sh2, [], []⟩ kernel).globalLog
    WritesInRange (laneWriteRange spec t1) ws1 ∧
    WritesInRange (laneWriteRange spec t2) ws2 ∧
    DisjointRanges (laneWriteRange spec t1) (laneWriteRange spec t2)

/--
**Per-Lane Separation-Logic Interference-Freedom Contract (`LaneSeparationSafe`)**:
Lane `tid` writes ONLY inside `laneWriteRange spec tid`, leaves `sharedMem` unchanged (no unguarded
shared writes), and produces identical registers and write logs under ANY global memory perturbation
outside `inputRange spec ∪ laneWriteRange spec tid`!
-/
def LaneSeparationSafe (spec : GpuWorkgroupSpec) (kernel : List GpuInst) (tid : Nat)
    (regs0 : GpuReg → BitVec 64) : Prop :=
  (∀ m sh,
    let st1 := execGpuInsts ⟨tid, regs0, m, sh, [], []⟩ kernel
    WritesInRange (laneWriteRange spec tid) st1.globalLog ∧
    st1.sharedMem = sh) ∧
  (∀ m1 m2 sh,
    MemAgreeOn (inputRange spec) m1 m2 →
    MemAgreeOn (laneWriteRange spec tid) m1 m2 →
    let s1 := execGpuInsts ⟨tid, regs0, m1, sh, [], []⟩ kernel
    let s2 := execGpuInsts ⟨tid, regs0, m2, sh, [], []⟩ kernel
    s1.regs = s2.regs ∧ s1.globalLog = s2.globalLog)

private theorem execGpuLaneOnGrid_comm
    (grid : GpuGrid) (kernel : List GpuInst) (x y : Nat)
    (hxy : x ≠ y) (hx : x < grid.spec.numThreads) (hy : y < grid.spec.numThreads)
    (hio : DisjointRanges (allOutputRange grid.spec) (inputRange grid.spec))
    (hsafeX : LaneSeparationSafe grid.spec kernel x (grid.laneRegs x))
    (hsafeY : LaneSeparationSafe grid.spec kernel y (grid.laneRegs y)) :
    execGpuLaneOnGrid (execGpuLaneOnGrid grid kernel x) kernel y =
    execGpuLaneOnGrid (execGpuLaneOnGrid grid kernel y) kernel x := by
  let stX0 : GpuLaneState := ⟨x, grid.laneRegs x, grid.globalMem, grid.sharedMem, [], []⟩
  let stY0 : GpuLaneState := ⟨y, grid.laneRegs y, grid.globalMem, grid.sharedMem, [], []⟩
  let stX1 := execGpuInsts stX0 kernel
  let stY1 := execGpuInsts stY0 kernel
  have hXconf := hsafeX.1 grid.globalMem grid.sharedMem
  have hYconf := hsafeY.1 grid.globalMem grid.sharedMem
  have hXmem : stX1.globalMem = applyWrites grid.globalMem stX1.globalLog :=
    execGpuInsts_globalMem_eq_applyWrites stX0 kernel rfl
  have hYmem : stY1.globalMem = applyWrites grid.globalMem stY1.globalLog :=
    execGpuInsts_globalMem_eq_applyWrites stY0 kernel rfl
  have hdisjXY : DisjointRanges (laneWriteRange grid.spec x) (laneWriteRange grid.spec y) :=
    laneWriteRange_disjoint grid.spec x y hxy
  have hdisjXIn : DisjointRanges (laneWriteRange grid.spec x) (inputRange grid.spec) :=
    laneWriteRange_disjoint_input grid.spec x hx hio
  have hdisjYIn : DisjointRanges (laneWriteRange grid.spec y) (inputRange grid.spec) :=
    laneWriteRange_disjoint_input grid.spec y hy hio
  -- Lane `y` running after `x` agrees on `inputRange` and `laneWriteRange y` with `grid.globalMem`
  have hY_after_X := hsafeY.2 stX1.globalMem grid.globalMem grid.sharedMem
    (by rw [hXmem]; exact applyWrites_memAgreeOn_disjoint _ _ _ _ hXconf.1 hdisjXIn)
    (by rw [hXmem]; exact applyWrites_memAgreeOn_disjoint _ _ _ _ hXconf.1 hdisjXY)
  -- Lane `x` running after `y` agrees on `inputRange` and `laneWriteRange x` with `grid.globalMem`
  have hX_after_Y := hsafeX.2 stY1.globalMem grid.globalMem grid.sharedMem
    (by rw [hYmem]; exact applyWrites_memAgreeOn_disjoint _ _ _ _ hYconf.1 hdisjYIn)
    (by rw [hYmem]; exact applyWrites_memAgreeOn_disjoint _ _ _ _ hYconf.1 (disjointRanges_symm hdisjXY))
  -- Expand both sides cleanly
  have hne_yx : (y == x) = false := beq_false_of_ne hxy.symm
  have hne_xy : (x == y) = false := beq_false_of_ne hxy
  let stY_afterX0 : GpuLaneState := ⟨y, grid.laneRegs y, stX1.globalMem, grid.sharedMem, [], []⟩
  let stX_afterY0 : GpuLaneState := ⟨x, grid.laneRegs x, stY1.globalMem, grid.sharedMem, [], []⟩
  have hmem_YX : (execGpuInsts stY_afterX0 kernel).globalMem =
      applyWrites (applyWrites grid.globalMem stX1.globalLog) stY1.globalLog := by
    rw [execGpuInsts_globalMem_eq_applyWrites stY_afterX0 kernel rfl, hXmem, hY_after_X.2]
  have hmem_XY : (execGpuInsts stX_afterY0 kernel).globalMem =
      applyWrites (applyWrites grid.globalMem stY1.globalLog) stX1.globalLog := by
    rw [execGpuInsts_globalMem_eq_applyWrites stX_afterY0 kernel rfl, hYmem, hX_after_Y.2]
  have hmem_eq : (execGpuInsts stY_afterX0 kernel).globalMem =
      (execGpuInsts stX_afterY0 kernel).globalMem := by
    rw [hmem_YX, hmem_XY]
    exact applyWrites_comm_disjoint grid.globalMem _ _ stX1.globalLog stY1.globalLog hXconf.1 hYconf.1 hdisjXY
  have hsh_YX : (execGpuInsts stY_afterX0 kernel).sharedMem = grid.sharedMem :=
    (hsafeY.1 stX1.globalMem grid.sharedMem).2
  have hsh_XY : (execGpuInsts stX_afterY0 kernel).sharedMem = grid.sharedMem :=
    (hsafeX.1 stY1.globalMem grid.sharedMem).2
  have hshX : stX1.sharedMem = grid.sharedMem := hXconf.2
  have hshY : stY1.sharedMem = grid.sharedMem := hYconf.2
  have h1 : execGpuInsts ⟨y, grid.laneRegs y, stX1.globalMem, stX1.sharedMem, [], []⟩ kernel =
      execGpuInsts stY_afterX0 kernel := by simp [stY_afterX0, hshX]
  have h2 : execGpuInsts ⟨x, grid.laneRegs x, stY1.globalMem, stY1.sharedMem, [], []⟩ kernel =
      execGpuInsts stX_afterY0 kernel := by simp [stX_afterY0, hshY]
  unfold execGpuLaneOnGrid
  dsimp only
  simp only [hne_yx, hne_xy, Bool.false_eq_true, ↓reduceIte]
  change GpuGrid.mk grid.spec
      (fun t => if (t == y) = true then (execGpuInsts ⟨y, grid.laneRegs y, stX1.globalMem, stX1.sharedMem, [], []⟩ kernel).regs
                else if (t == x) = true then stX1.regs else grid.laneRegs t)
      (execGpuInsts ⟨y, grid.laneRegs y, stX1.globalMem, stX1.sharedMem, [], []⟩ kernel).globalMem
      (execGpuInsts ⟨y, grid.laneRegs y, stX1.globalMem, stX1.sharedMem, [], []⟩ kernel).sharedMem =
    GpuGrid.mk grid.spec
      (fun t => if (t == x) = true then (execGpuInsts ⟨x, grid.laneRegs x, stY1.globalMem, stY1.sharedMem, [], []⟩ kernel).regs
                else if (t == y) = true then stY1.regs else grid.laneRegs t)
      (execGpuInsts ⟨x, grid.laneRegs x, stY1.globalMem, stY1.sharedMem, [], []⟩ kernel).globalMem
      (execGpuInsts ⟨x, grid.laneRegs x, stY1.globalMem, stY1.sharedMem, [], []⟩ kernel).sharedMem
  rw [h1, h2]
  congr 1
  · funext t
    by_cases htx : t = x
    · subst htx
      simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hxy, Bool.false_eq_true]
      exact hX_after_Y.1.symm
    · by_cases hty : t = y
      · subst hty
        simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne hxy.symm, Bool.false_eq_true]
        exact hY_after_X.1
      · simp [htx, hty]
  · rw [hsh_YX, hsh_XY]

/--
**Core Permutation-Invariance Theorem (`execGpuGridSchedule_perm`)**:
If every lane in a workgroup satisfies `LaneSeparationSafe` and input/output buffers are disjoint,
then executing ANY two permutations `s1.Perm s2` of thread IDs yields the **EXACT SAME** `GpuGrid`
(identical `globalMem`, `sharedMem`, and `laneRegs`)!
-/
theorem execGpuGridSchedule_perm
    (kernel : List GpuInst) (s1 s2 : List Nat) (hperm : s1.Perm s2) :
    ∀ (grid : GpuGrid),
      s1.Nodup →
      (∀ t ∈ s1, t < grid.spec.numThreads) →
      DisjointRanges (allOutputRange grid.spec) (inputRange grid.spec) →
      (∀ t ∈ s1, LaneSeparationSafe grid.spec kernel t (grid.laneRegs t)) →
      execGpuGridSchedule grid kernel s1 = execGpuGridSchedule grid kernel s2 := by
  induction hperm with
  | nil => intro _ _ _ _ _; rfl
  | @cons x l1 l2 hsub ih =>
    intro grid hnd hlt hio hsafe
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx_not_in, hnd1⟩
    simp only [execGpuGridSchedule]
    apply ih (execGpuLaneOnGrid grid kernel x) hnd1
    · intro t ht; exact hlt t (List.Mem.tail x ht)
    · exact hio
    · intro t ht
      have htx : t ≠ x := fun heq => hx_not_in (heq ▸ ht)
      have hreg : (execGpuLaneOnGrid grid kernel x).laneRegs t = grid.laneRegs t := by
        simp [execGpuLaneOnGrid, htx]
      rw [hreg]
      exact hsafe t (List.Mem.tail x ht)
  | @swap y x l =>
    intro grid hnd hlt hio hsafe
    rw [List.nodup_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hx_not, hy_not, _⟩
    have hxy : x ≠ y := fun heq => hx_not (heq ▸ List.Mem.head l)
    have hx_lt : x < grid.spec.numThreads := hlt x (List.Mem.head _)
    have hy_lt : y < grid.spec.numThreads := hlt y (List.Mem.tail _ (List.Mem.head _))
    have hsafeX : LaneSeparationSafe grid.spec kernel x (grid.laneRegs x) :=
      hsafe x (List.Mem.head _)
    have hsafeY : LaneSeparationSafe grid.spec kernel y (grid.laneRegs y) :=
      hsafe y (List.Mem.tail _ (List.Mem.head _))
    simp only [execGpuGridSchedule]
    rw [execGpuLaneOnGrid_comm grid kernel x y hxy hx_lt hy_lt hio hsafeX hsafeY]
  | @trans l1 l2 l3 h12 h23 ih12 ih23 =>
    intro grid hnd1 hlt1 hio hsafe1
    have hnd2 : l2.Nodup := (h12.nodup_iff).mp hnd1
    have hlt2 : ∀ t ∈ l2, t < grid.spec.numThreads := fun t ht => hlt1 t (h12.mem_iff.mpr ht)
    have hsafe2 : ∀ t ∈ l2, LaneSeparationSafe grid.spec kernel t (grid.laneRegs t) :=
      fun t ht => hsafe1 t (h12.mem_iff.mpr ht)
    exact (ih12 grid hnd1 hlt1 hio hsafe1).trans (ih23 grid hnd2 hlt2 hio hsafe2)

/-! ### Computable Certified Race-Free `AIR → GPU` Translation Validator (`validateGpuLowering`) -/

/-- Computable workgroup geometry & Separation-Logic buffer disjointness check. -/
def validateWorkgroupDisjoint (spec : GpuWorkgroupSpec) : Bool :=
  decide (0 < spec.numThreads) &&
  decide (8 ≤ spec.outStride) &&
  decide (spec.outBase.toNat + spec.numThreads * spec.outStride ≤ 2 ^ 64) &&
  decide (spec.inBase.toNat + spec.inSize ≤ 2 ^ 64) &&
  (decide (spec.outBase.toNat + spec.numThreads * spec.outStride ≤ spec.inBase.toNat) ||
   decide (spec.inBase.toNat + spec.inSize ≤ spec.outBase.toNat))

/-- Symbolic Separation-Logic address provenance tracked per SSA value during GPU validation. -/
inductive GpuProv where
  | unknown
  | tid
  | inBase
  | outBase
  | tidMul (stride : Nat)
  | inPtr (elemStride : Nat) (off : Nat)
  | outPtr (off : Nat)
  deriving DecidableEq, Repr

/-- Denotation of `GpuProv` for a specific lane `tid < spec.numThreads`. -/
def GpuProv.holds (spec : GpuWorkgroupSpec) (tid : Nat) (v : BitVec 64) : GpuProv → Prop
  | .unknown => True
  | .tid => v = BitVec.ofNat 64 tid
  | .inBase => v = spec.inBase
  | .outBase => v = spec.outBase
  | .tidMul stride =>
    v = BitVec.ofNat 64 (tid * stride) ∧ spec.numThreads * stride < 2 ^ 64
  | .inPtr elemStride off =>
    v = spec.inBase + BitVec.ofNat 64 (tid * elemStride + off) ∧
    spec.numThreads * elemStride + off ≤ spec.inSize
  | .outPtr off =>
    v = spec.outBase + BitVec.ofNat 64 (tid * spec.outStride + off) ∧
    off ≤ spec.outStride

/-- Association-list lookup for computable provenance maps. -/
def lookupProv (pm : List (ValId × GpuProv)) (v : ValId) : GpuProv :=
  match pm with
  | [] => .unknown
  | (k, p) :: rest => if k == v then p else lookupProv rest v

/-- Register allocation map assigning each AIR SSA `ValId` to a per-lane `GpuReg`. -/
abbrev GpuRegMap := ValId → GpuReg

/-- Non-clobbering check for GPU lane register allocation. -/
def gpuNoClobber (rm : GpuRegMap) (dst : ValId) (live : List ValId) : Bool :=
  live.all (fun v => v == dst || rm v != rm dst)

/-- Check whether `op` is a pure total AIR binary op directly executable on GPU ALUs. -/
def isGpuTotalBinOp : Air.BinOp → Bool
  | .udiv | .urem => false
  | _ => true

/-- Compute symbolic address provenance for an AIR binary operation from operand provenances. -/
def inferBinOpProv (spec : GpuWorkgroupSpec) (op : Air.BinOp) (px : GpuProv)
    (py : Option GpuProv) (constRhs : Option (BitVec 64)) : GpuProv :=
  match op, px, py, constRhs with
  | .shl, .tid, none, some k =>
    if k.toNat < 64 && decide (spec.numThreads * (2 ^ k.toNat) < 2 ^ 64) then
      .tidMul (2 ^ k.toNat)
    else .unknown
  | .mul, .tid, none, some c =>
    if decide (spec.numThreads * c.toNat < 2 ^ 64) then
      .tidMul c.toNat
    else .unknown
  | .add, .inBase, some (.tidMul s), none =>
    if decide (spec.numThreads * s ≤ spec.inSize) then .inPtr s 0 else .unknown
  | .addNuw, .inBase, some (.tidMul s), none =>
    if decide (spec.numThreads * s ≤ spec.inSize) then .inPtr s 0 else .unknown
  | .add, .outBase, some (.tidMul s), none =>
    if s == spec.outStride then .outPtr 0 else .unknown
  | .addNuw, .outBase, some (.tidMul s), none =>
    if s == spec.outStride then .outPtr 0 else .unknown
  | .add, .inBase, none, some c =>
    if decide (c.toNat ≤ spec.inSize) then .inPtr 0 c.toNat else .unknown
  | .add, .outPtr off, none, some c =>
    if decide (off + c.toNat ≤ spec.outStride) then .outPtr (off + c.toNat) else .unknown
  | _, _, _, _ => .unknown

/-- Check whether loading `8` bytes at `base + disp` is statically proven inside read-only `inputRange spec`. -/
def provLoadSafe (spec : GpuWorkgroupSpec) (p : GpuProv) (disp : Nat) : Bool :=
  match p with
  | .inBase => decide (disp + 8 ≤ spec.inSize)
  | .inPtr elemStride off => decide (spec.numThreads * elemStride + off + disp + 8 ≤ spec.inSize)
  | _ => false

/-- Check whether storing `8` bytes at `base + disp` is statically proven inside exclusive `laneWriteRange spec tid`. -/
def provStoreSafe (spec : GpuWorkgroupSpec) (p : GpuProv) (disp : Nat) : Bool :=
  match p with
  | .outPtr off => decide (off + disp + 8 ≤ spec.outStride)
  | _ => false

/-- Computable single-instruction `AIR → GPU` lowering + Separation-Logic address matcher. -/
def matchGpuInstLowering (spec : GpuWorkgroupSpec) (rm : GpuRegMap)
    (live : List ValId) (pm : List (ValId × GpuProv)) (inst : AirInst) (kernel : List GpuInst) :
    Option (List ValId × List (ValId × GpuProv) × List GpuInst) :=
  match inst with
  | .assume _ => some (live, pm, kernel)
  | .load64 dst (.var base) =>
    match kernel with
    | .loadGlobal rd rbase 0 :: rest =>
      if live.contains base && gpuNoClobber rm dst live &&
         rd == rm dst && rbase == rm base &&
         provLoadSafe spec (lookupProv pm base) 0
      then some (dst :: live, (dst, .unknown) :: pm, rest)
      else none
    | _ => none
  | .load64 dst (.binop .add (.var base) (.const off)) =>
    match kernel with
    | .loadGlobal rd rbase disp :: rest =>
      if live.contains base && gpuNoClobber rm dst live &&
         rd == rm dst && rbase == rm base && disp == off.toNat &&
         provLoadSafe spec (lookupProv pm base) off.toNat
      then some (dst :: live, (dst, .unknown) :: pm, rest)
      else none
    | _ => none
  | .store64 (.var base) (.var val) =>
    match kernel with
    | .storeGlobal rbase rval 0 :: rest =>
      if live.contains base && live.contains val &&
         rbase == rm base && rval == rm val &&
         provStoreSafe spec (lookupProv pm base) 0
      then some (live, pm, rest)
      else none
    | _ => none
  | .store64 (.binop .add (.var base) (.const off)) (.var val) =>
    match kernel with
    | .storeGlobal rbase rval disp :: rest =>
      if live.contains base && live.contains val &&
         rbase == rm base && rval == rm val && disp == off.toNat &&
         provStoreSafe spec (lookupProv pm base) off.toNat
      then some (live, pm, rest)
      else none
    | _ => none
  | .assign dst rhs =>
    match rhs, kernel with
    | .var x, .movReg rd rx :: rest =>
      if live.contains x && gpuNoClobber rm dst live && rd == rm dst && rx == rm x
      then some (dst :: live, (dst, lookupProv pm x) :: pm, rest)
      else none
    | .const v, .movImm rd imm :: rest =>
      if gpuNoClobber rm dst live && rd == rm dst && imm == v
      then some (dst :: live, (dst, .unknown) :: pm, rest)
      else none
    | .unop op (.var x), .unop gop rd rx :: rest =>
      if live.contains x && gpuNoClobber rm dst live &&
         gop == op && rd == rm dst && rx == rm x
      then some (dst :: live, (dst, .unknown) :: pm, rest)
      else none
    | .binop op (.var x) (.var y), .binop gop rd rx ry :: rest =>
      if live.contains x && live.contains y && gpuNoClobber rm dst live &&
         isGpuTotalBinOp op && gop == op && rd == rm dst && rx == rm x && ry == rm y
      then
        let p := inferBinOpProv spec op (lookupProv pm x) (some (lookupProv pm y)) none
        some (dst :: live, (dst, p) :: pm, rest)
      else none
    | .binop op (.var x) (.const c), .binopImm gop rd rx imm :: rest =>
      if live.contains x && gpuNoClobber rm dst live &&
         isGpuTotalBinOp op && gop == op && rd == rm dst && rx == rm x && imm == c
      then
        let p := inferBinOpProv spec op (lookupProv pm x) none (some c)
        some (dst :: live, (dst, p) :: pm, rest)
      else none
    | .cmp c (.var x) (.var y), .cmp gc rd rx ry :: rest =>
      if live.contains x && live.contains y && gpuNoClobber rm dst live &&
         gc == c && rd == rm dst && rx == rm x && ry == rm y
      then some (dst :: live, (dst, .unknown) :: pm, rest)
      else none
    | .select (.var c) (.var t) (.var f), .select rd rc rt rf :: rest =>
      if live.contains c && live.contains t && live.contains f && gpuNoClobber rm dst live &&
         rd == rm dst && rc == rm c && rt == rm t && rf == rm f
      then some (dst :: live, (dst, .unknown) :: pm, rest)
      else none
    | _, _ => none
  | _ => none

/-- Match a full list of AIR instructions against a GPU lane kernel, propagating address provenance. -/
def matchGpuInstsLowering (spec : GpuWorkgroupSpec) (rm : GpuRegMap) :
    List ValId → List (ValId × GpuProv) → List AirInst → List GpuInst → Option (List ValId)
  | live, _, [], [] => some live
  | live, pm, inst :: rest, kernel =>
    match matchGpuInstLowering spec rm live pm inst kernel with
    | none => none
    | some (live', pm', kernel') => matchGpuInstsLowering spec rm live' pm' rest kernel'
  | _, _, [], _ :: _ => none

/--
**Computable Certified Race-Free `AIR → GPU` Translation Validator (`validateGpuLowering`)**:
Returns `true` iff:
1. Workgroup geometry satisfies Separation-Logic disjointness (`validateWorkgroupDisjoint spec`),
2. Every global store targets lane `tid`'s exclusive slice `[outBase + tid * stride, outBase + (tid+1) * stride)`,
3. Every global load targets the disjoint read-only input buffer `[inBase, inBase + inSize)`,
4. Every lane's computation refines `air : AirBlock` and writes the return value to `retReg`!
-/
def validateGpuLowering (spec : GpuWorkgroupSpec) (air : AirBlock) (kernel : List GpuInst)
    (rm : GpuRegMap) (tidVal inBaseVal outBaseVal : ValId) (retReg : GpuReg)
    (liveIn : List ValId) : Bool :=
  validateWorkgroupDisjoint spec &&
  let pm0 : List (ValId × GpuProv) := [(tidVal, .tid), (inBaseVal, .inBase), (outBaseVal, .outBase)]
  match matchGpuInstsLowering spec rm liveIn pm0 air.insts kernel with
  | none => false
  | some liveOut =>
    match air.term with
    | .ret (.var r) => liveOut.contains r && rm r == retReg
    | _ => false

/-- Per-lane GPU/AIR correspondence predicate on live SSA values + symbolic address provenance. -/
def GpuLaneAgree (spec : GpuWorkgroupSpec) (rm : GpuRegMap)
    (live : List ValId) (pm : List (ValId × GpuProv))
    (airSt : AirState) (gSt : GpuLaneState) : Prop :=
  gSt.tid < spec.numThreads ∧
  gSt.globalMem = airSt.mem ∧
  (∀ v ∈ live, gSt.regs (rm v) = airSt.env v) ∧
  (∀ v ∈ live, (lookupProv pm v).holds spec gSt.tid (airSt.env v))

/-- Initial per-lane GPU register agreement with `tid`, `inBase`, and `outBase` bound. -/
def GpuLaneInitValid (spec : GpuWorkgroupSpec) (rm : GpuRegMap)
    (tidVal inBaseVal outBaseVal : ValId) (liveIn : List ValId)
    (tid : Nat) (regs : GpuReg → BitVec 64) : Prop :=
  tid < spec.numThreads ∧
  (tidVal ∈ liveIn → regs (rm tidVal) = BitVec.ofNat 64 tid) ∧
  (inBaseVal ∈ liveIn → regs (rm inBaseVal) = spec.inBase) ∧
  (outBaseVal ∈ liveIn → regs (rm outBaseVal) = spec.outBase) ∧
  tidVal ≠ inBaseVal ∧ tidVal ≠ outBaseVal ∧ inBaseVal ≠ outBaseVal

private theorem validateWorkgroupDisjoint_sound (spec : GpuWorkgroupSpec)
    (h : validateWorkgroupDisjoint spec = true) :
    0 < spec.numThreads ∧
    8 ≤ spec.outStride ∧
    spec.outBase.toNat + spec.numThreads * spec.outStride ≤ 2 ^ 64 ∧
    spec.inBase.toNat + spec.inSize ≤ 2 ^ 64 ∧
    DisjointRanges (allOutputRange spec) (inputRange spec) := by
  simp only [validateWorkgroupDisjoint, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem provLoadSafe_sound (spec : GpuWorkgroupSpec) (tid : Nat)
    (ht : tid < spec.numThreads) (hin : spec.inBase.toNat + spec.inSize ≤ 2 ^ 64)
    (base : BitVec 64) (p : GpuProv) (disp : Nat)
    (hp : p.holds spec tid base) (hsafe : provLoadSafe spec p disp = true) :
    let a := base + BitVec.ofNat 64 disp
    a.toNat + 8 ≤ 2 ^ 64 ∧
    (inputRange spec).base ≤ a.toNat ∧
    a.toNat + 8 ≤ (inputRange spec).base + (inputRange spec).len := by
  cases p with
  | unknown | tid | outBase | tidMul _ | outPtr _ => simp [provLoadSafe] at hsafe
  | inBase =>
    simp only [GpuProv.holds] at hp
    simp only [provLoadSafe, decide_eq_true_eq] at hsafe
    subst hp
    have hto := bitvec_toNat_add_nat_no_wrap spec.inBase disp (by omega)
    dsimp only [inputRange]
    omega
  | inPtr elemStride off =>
    simp only [GpuProv.holds] at hp
    simp only [provLoadSafe, decide_eq_true_eq] at hsafe
    rcases hp with ⟨rfl, _⟩
    have hmul : tid * elemStride + elemStride ≤ spec.numThreads * elemStride := by
      have hle : tid + 1 ≤ spec.numThreads := ht
      have := Nat.mul_le_mul_right elemStride hle
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have h1 : tid * elemStride + off < 2 ^ 64 := by omega
    have hadd_assoc : spec.inBase + BitVec.ofNat 64 (tid * elemStride + off) + BitVec.ofNat 64 disp =
        spec.inBase + BitVec.ofNat 64 (tid * elemStride + off + disp) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
    have hto : (spec.inBase + BitVec.ofNat 64 (tid * elemStride + off) + BitVec.ofNat 64 disp).toNat =
        spec.inBase.toNat + (tid * elemStride + off + disp) := by
      rw [hadd_assoc]
      exact bitvec_toNat_add_nat_no_wrap spec.inBase (tid * elemStride + off + disp) (by omega)
    dsimp only [inputRange]
    omega

private theorem provStoreSafe_sound (spec : GpuWorkgroupSpec) (tid : Nat)
    (ht : tid < spec.numThreads)
    (hout : spec.outBase.toNat + spec.numThreads * spec.outStride ≤ 2 ^ 64)
    (base : BitVec 64) (p : GpuProv) (disp : Nat)
    (hp : p.holds spec tid base) (hsafe : provStoreSafe spec p disp = true) :
    let a := base + BitVec.ofNat 64 disp
    a.toNat + 8 ≤ 2 ^ 64 ∧
    (laneWriteRange spec tid).base ≤ a.toNat ∧
    a.toNat + 8 ≤ (laneWriteRange spec tid).base + (laneWriteRange spec tid).len := by
  cases p with
  | unknown | tid | inBase | outBase | tidMul _ | inPtr _ _ => simp [provStoreSafe] at hsafe
  | outPtr off =>
    simp only [GpuProv.holds] at hp
    simp only [provStoreSafe, decide_eq_true_eq] at hsafe
    rcases hp with ⟨rfl, _⟩
    have hmul : tid * spec.outStride + spec.outStride ≤ spec.numThreads * spec.outStride := by
      have hle : tid + 1 ≤ spec.numThreads := ht
      have := Nat.mul_le_mul_right spec.outStride hle
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have hadd_assoc : spec.outBase + BitVec.ofNat 64 (tid * spec.outStride + off) + BitVec.ofNat 64 disp =
        spec.outBase + BitVec.ofNat 64 (tid * spec.outStride + off + disp) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
    have hto : (spec.outBase + BitVec.ofNat 64 (tid * spec.outStride + off) + BitVec.ofNat 64 disp).toNat =
        spec.outBase.toNat + (tid * spec.outStride + off + disp) := by
      rw [hadd_assoc]
      exact bitvec_toNat_add_nat_no_wrap spec.outBase (tid * spec.outStride + off + disp) (by omega)
    dsimp only [laneWriteRange]
    omega

private theorem inferBinOpProv_sound (spec : GpuWorkgroupSpec) (tid : Nat)
    (ht : tid < spec.numThreads)
    (op : Air.BinOp) (vx : BitVec 64) (px : GpuProv) (hpx : px.holds spec tid vx) :
    (∀ (vy : BitVec 64) (py : GpuProv), py.holds spec tid vy →
      (inferBinOpProv spec op px (some py) none).holds spec tid (evalGpuBinOp op vx vy)) ∧
    (∀ (c : BitVec 64),
      (inferBinOpProv spec op px none (some c)).holds spec tid (evalGpuBinOp op vx c)) := by
  refine ⟨?_, ?_⟩
  · intro vy py hpy
    cases op <;> cases px <;> cases py <;>
      first
      | trivial
      | (simp only [inferBinOpProv]
         split
         · rename_i hcond
           simp only [GpuProv.holds] at hpx hpy ⊢
           rcases hpy with ⟨rfl, _⟩
           subst hpx
           simp only [decide_eq_true_eq, beq_iff_eq] at hcond
           exact ⟨by simp [evalGpuBinOp, hcond], by omega⟩
         · trivial)
  · intro c
    cases op <;> cases px <;>
      first
      | trivial
      | (simp only [inferBinOpProv]
         split
         · rename_i hcond
           simp only [GpuProv.holds] at hpx ⊢
           simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
           first
           | (rcases hcond with ⟨hk, hbound⟩
              subst hpx
              refine ⟨?_, hbound⟩
              apply BitVec.eq_of_toNat_eq
              have hmod64 : c.toNat % 64 = c.toNat := Nat.mod_eq_of_lt hk
              have htid_lt : tid < 2 ^ 64 := by
                have hpos : 1 ≤ 2 ^ c.toNat := Nat.one_le_two_pow
                have : tid * 1 ≤ tid * 2 ^ c.toNat := Nat.mul_le_mul_left tid hpos
                have : tid * 2 ^ c.toNat ≤ spec.numThreads * 2 ^ c.toNat :=
                  Nat.mul_le_mul_right _ (Nat.le_of_lt ht)
                omega
              simp only [evalGpuBinOp, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, hmod64,
                Nat.mod_eq_of_lt htid_lt, Nat.shiftLeft_eq])
           | (subst hpx
              refine ⟨?_, hcond⟩
              apply BitVec.eq_of_toNat_eq
              simp [evalGpuBinOp, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod])
           | (subst hpx
              exact ⟨by simp [evalGpuBinOp], by omega⟩)
           | (rcases hpx with ⟨rfl, hoff⟩
              refine ⟨?_, hcond⟩
              simp only [evalGpuBinOp, BitVec.add_assoc]
              congr 1
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              omega)
         · trivial)

private theorem gpuRegs_setReg_agree (rm : GpuRegMap) (live : List ValId) (dst : ValId)
    (val : BitVec 64) (regs : GpuReg → BitVec 64) (env : ValId → BitVec 64)
    (hagree : ∀ v ∈ live, regs (rm v) = env v)
    (hnc : gpuNoClobber rm dst live = true) :
    ∀ v ∈ (dst :: live),
      (fun k => if k == rm dst then val else regs k) (rm v) =
      (fun k => if k == dst then val else env k) v := by
  simp only [gpuNoClobber, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hnc
  intro v hv
  cases hv with
  | head => simp
  | tail _ hv' =>
    rcases hnc v hv' with rfl | hne_reg
    · simp
    · have hne_val : v ≠ dst := fun heq => hne_reg (congrArg rm heq)
      simp [hne_reg, hne_val, hagree v hv']

private theorem provMap_cons_holds (spec : GpuWorkgroupSpec) (tid : Nat)
    (live : List ValId) (pm : List (ValId × GpuProv)) (dst : ValId) (p : GpuProv)
    (val : BitVec 64) (env : ValId → BitVec 64)
    (hpm : ∀ v ∈ live, (lookupProv pm v).holds spec tid (env v))
    (hp : p.holds spec tid val) :
    ∀ v ∈ (dst :: live),
      (lookupProv ((dst, p) :: pm) v).holds spec tid (if v == dst then val else env v) := by
  intro v hv
  cases hv with
  | head => simp [lookupProv, hp]
  | tail _ hv' =>
    by_cases hvd : v = dst
    · subst hvd; simp [lookupProv, hp]
    · have h1 : (dst == v) = false := beq_false_of_ne (Ne.symm hvd)
      have h2 : (v == dst) = false := beq_false_of_ne hvd
      simp [lookupProv, h1, h2, hpm v hv']

private theorem provMap_cons_holds_regs (spec : GpuWorkgroupSpec) (tid : Nat)
    (rm : GpuRegMap) (live : List ValId) (pm : List (ValId × GpuProv)) (dst : ValId) (p : GpuProv)
    (val : BitVec 64) (regs : GpuReg → BitVec 64)
    (hnc : gpuNoClobber rm dst live = true)
    (hpm : ∀ v ∈ live, (lookupProv pm v).holds spec tid (regs (rm v)))
    (hp : p.holds spec tid val) :
    ∀ v ∈ (dst :: live),
      (lookupProv ((dst, p) :: pm) v).holds spec tid
        ((fun k => if k == rm dst then val else regs k) (rm v)) := by
  simp only [gpuNoClobber, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hnc
  intro v hv
  cases hv with
  | head => simp [lookupProv, hp]
  | tail _ hv' =>
    rcases hnc v hv' with rfl | hne_reg
    · simp [lookupProv, hp]
    · have hvd : v ≠ dst := fun heq => hne_reg (congrArg rm heq)
      have h1 : (dst == v) = false := beq_false_of_ne (Ne.symm hvd)
      have h2 : (rm v == rm dst) = false := beq_false_of_ne hne_reg
      simp [lookupProv, h1, h2, hpm v hv']

private theorem matchGpuInstLowering_sound
    (spec : GpuWorkgroupSpec) (rm : GpuRegMap)
    (hgeom : validateWorkgroupDisjoint spec = true)
    (live live' : List ValId) (pm pm' : List (ValId × GpuProv))
    (inst : AirInst) (kernel kernel' : List GpuInst)
    (hm : matchGpuInstLowering spec rm live pm inst kernel = some (live', pm', kernel')) :
    ∃ consumed, kernel = consumed ++ kernel' ∧
      (∀ (airSt airSt' : AirState) (gSt : GpuLaneState),
        GpuLaneAgree spec rm live pm airSt gSt →
        execAirInst airSt inst = .ok airSt' →
        GpuLaneAgree spec rm live' pm' airSt' (execGpuInsts gSt consumed)) ∧
      (∀ (g1 g2 : GpuLaneState),
        g1.tid < spec.numThreads →
        g1.tid = g2.tid →
        g1.regs = g2.regs →
        (∀ v ∈ live, (lookupProv pm v).holds spec g1.tid (g1.regs (rm v))) →
        MemAgreeOn (inputRange spec) g1.globalMem g2.globalMem →
        g1.globalLog = g2.globalLog →
        let g1' := execGpuInsts g1 consumed
        let g2' := execGpuInsts g2 consumed
        (∃ delta, g1'.globalLog = g1.globalLog ++ delta ∧ WritesInRange (laneWriteRange spec g1.tid) delta) ∧
        g1'.sharedMem = g1.sharedMem ∧
        g1'.tid = g1.tid ∧ g2'.tid = g2.tid ∧
        g1'.regs = g2'.regs ∧
        (∀ v ∈ live', (lookupProv pm' v).holds spec g1'.tid (g1'.regs (rm v))) ∧
        MemAgreeOn (inputRange spec) g1'.globalMem g2'.globalMem ∧
        g1'.globalLog = g2'.globalLog) := by
  have ⟨_, _, houtBound, hinBound, hioDisj⟩ := validateWorkgroupDisjoint_sound spec hgeom
  cases inst with
  | checkedBounds _ _ => simp [matchGpuInstLowering] at hm
  | assume cond =>
    simp only [matchGpuInstLowering, Option.some.injEq, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl⟩
    refine ⟨[], rfl, ?_, ?_⟩
    · intro airSt airSt' gSt hagree hexec
      simp only [execAirInst] at hexec
      cases hc : evalExpr airSt.env cond with
      | ub | trap => simp [hc] at hexec
      | ok vc =>
        simp only [hc, Outcome.bind_ok] at hexec
        split at hexec
        · cases hexec
        · cases hexec; exact hagree
    · intro g1 g2 _ htid hregs hpm hmem hlog
      exact ⟨⟨[], by simp, writesInRange_nil _⟩, rfl, rfl, rfl, hregs, hpm, hmem, hlog⟩
  | load64 dst addr =>
    cases addr with
    | var base =>
      cases kernel with
      | nil => simp [matchGpuInstLowering] at hm
      | cons i1 rest =>
        cases i1 with
        | loadGlobal rd rbase disp =>
          cases disp with
          | zero =>
            simp only [matchGpuInstLowering] at hm
            split at hm
            · rename_i hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨⟨⟨⟨hbase, hnc⟩, hrd⟩, hrbase⟩, hpsafe⟩
              subst hrd; subst hrbase
              refine ⟨[.loadGlobal (rm dst) (rm base) 0], rfl, ?_, ?_⟩
              · intro airSt airSt' gSt hagree hexec
                simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                subst hexec
                rcases hagree with ⟨ht, hmem, hregs, hpm⟩
                have hbase_eq := hregs base (List.contains_iff_mem.mp hbase)
                refine ⟨ht, hmem, ?_, ?_⟩
                · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hmem, hbase_eq, AirState.set] using
                    gpuRegs_setReg_agree rm live dst (load64 airSt.mem (airSt.env base)) gSt.regs airSt.env hregs hnc
                · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, AirState.set] using
                    provMap_cons_holds spec gSt.tid live pm dst .unknown
                      (load64 airSt.mem (airSt.env base)) airSt.env hpm trivial
              · intro g1 g2 ht htid hregs hpm hmem hlog
                have hpbase := hpm base (List.contains_iff_mem.mp hbase)
                have hsafe := provLoadSafe_sound spec g1.tid ht hinBound (g1.regs (rm base)) _ 0 hpbase hpsafe
                have hld : load64 g1.globalMem (g2.regs (rm base) + BitVec.ofNat 64 0) =
                    load64 g2.globalMem (g2.regs (rm base) + BitVec.ofNat 64 0) := by
                  rw [← hregs]
                  exact memAgreeOn_load64 hmem _ hsafe.1 hsafe.2.1 hsafe.2.2
                refine ⟨⟨[], by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg], writesInRange_nil _⟩,
                  rfl, rfl, rfl, ?_, ?_, hmem, hlog⟩
                · simp only [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hregs, hld]
                · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg] using
                    provMap_cons_holds_regs spec g1.tid rm live pm dst .unknown _ g1.regs hnc hpm trivial
            · cases hm
          | succ _ => simp [matchGpuInstLowering] at hm
        | _ => simp [matchGpuInstLowering] at hm
    | binop op lhs rhs =>
      cases op with
      | add =>
        cases lhs with
        | var base =>
          cases rhs with
          | const off =>
            cases kernel with
            | nil => simp [matchGpuInstLowering] at hm
            | cons i1 rest =>
              cases i1 with
              | loadGlobal rd rbase disp =>
                simp only [matchGpuInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨hbase, hnc⟩, hrd⟩, hrbase⟩, hdisp⟩, hpsafe⟩
                  subst hrd; subst hrbase; subst hdisp
                  refine ⟨[.loadGlobal (rm dst) (rm base) off.toNat], rfl, ?_, ?_⟩
                  · intro airSt airSt' gSt hagree hexec
                    simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                    subst hexec
                    rcases hagree with ⟨ht, hmem, hregs, hpm⟩
                    have hbase_eq := hregs base (List.contains_iff_mem.mp hbase)
                    have hoff : BitVec.ofNat 64 off.toNat = off := by
                      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                    refine ⟨ht, hmem, ?_, ?_⟩
                    · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hmem, hbase_eq, hoff, AirState.set] using
                        gpuRegs_setReg_agree rm live dst (load64 airSt.mem (airSt.env base + off)) gSt.regs airSt.env hregs hnc
                    · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, AirState.set] using
                        provMap_cons_holds spec gSt.tid live pm dst .unknown
                          (load64 airSt.mem (airSt.env base + off)) airSt.env hpm trivial
                  · intro g1 g2 ht htid hregs hpm hmem hlog
                    have hpbase := hpm base (List.contains_iff_mem.mp hbase)
                    have hsafe := provLoadSafe_sound spec g1.tid ht hinBound (g1.regs (rm base)) _ off.toNat hpbase hpsafe
                    have hld : load64 g1.globalMem (g2.regs (rm base) + BitVec.ofNat 64 off.toNat) =
                        load64 g2.globalMem (g2.regs (rm base) + BitVec.ofNat 64 off.toNat) := by
                      rw [← hregs]
                      exact memAgreeOn_load64 hmem _ hsafe.1 hsafe.2.1 hsafe.2.2
                    refine ⟨⟨[], by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg], writesInRange_nil _⟩,
                      rfl, rfl, rfl, ?_, ?_, hmem, hlog⟩
                    · simp only [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hregs, hld]
                    · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg] using
                        provMap_cons_holds_regs spec g1.tid rm live pm dst .unknown _ g1.regs hnc hpm trivial
                · cases hm
              | _ => simp [matchGpuInstLowering] at hm
          | _ => simp [matchGpuInstLowering] at hm
        | _ => simp [matchGpuInstLowering] at hm
      | _ => simp [matchGpuInstLowering] at hm
    | _ => simp [matchGpuInstLowering] at hm
  | store64 addr val =>
    cases val with
    | var v =>
      cases addr with
      | var base =>
        cases kernel with
        | nil => simp [matchGpuInstLowering] at hm
        | cons i1 rest =>
          cases i1 with
          | storeGlobal rbase rval disp =>
            cases disp with
            | zero =>
              simp only [matchGpuInstLowering] at hm
              split at hm
              · rename_i hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨⟨⟨hbase, hv⟩, hrbase⟩, hrval⟩, hpsafe⟩
                subst hrbase; subst hrval
                refine ⟨[.storeGlobal (rm base) (rm v) 0], rfl, ?_, ?_⟩
                · intro airSt airSt' gSt hagree hexec
                  simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  rcases hagree with ⟨ht, hmem, hregs, hpm⟩
                  have hbase_eq := hregs base (List.contains_iff_mem.mp hbase)
                  have hv_eq := hregs v (List.contains_iff_mem.mp hv)
                  refine ⟨ht, ?_, hregs, hpm⟩
                  simp [execGpuInsts, stepGpuInst, hmem, hbase_eq, hv_eq]
                · intro g1 g2 ht htid hregs hpm hmem hlog
                  have hpbase := hpm base (List.contains_iff_mem.mp hbase)
                  have hsafe := provStoreSafe_sound spec g1.tid ht houtBound (g1.regs (rm base)) _ 0 hpbase hpsafe
                  have hdisj := laneWriteRange_disjoint_input spec g1.tid ht hioDisj
                  let a := g1.regs (rm base) + BitVec.ofNat 64 0
                  let w := g1.regs (rm v)
                  have hwr : WritesInRange (laneWriteRange spec g1.tid) [(a, w)] := by
                    intro u hu
                    simp only [List.mem_singleton] at hu
                    subst hu
                    exact hsafe
                  have hmem' : MemAgreeOn (inputRange spec) (store64 g1.globalMem a w) (store64 g2.globalMem a w) := by
                    intro q hlo hhi
                    have hout : q.toNat < a.toNat ∨ a.toNat + 8 ≤ q.toNat := by
                      dsimp only [a] at hsafe ⊢
                      rcases hdisj with h1 | h2 <;> omega
                    rw [store64_byte_outside g1.globalMem a q w hsafe.1 hout,
                        store64_byte_outside g2.globalMem a q w hsafe.1 hout]
                    exact hmem q hlo hhi
                  refine ⟨⟨[(a, w)], rfl, hwr⟩, rfl, rfl, rfl, hregs, hpm, ?_, ?_⟩
                  · simpa [execGpuInsts, stepGpuInst, hregs, a, w] using hmem'
                  · simp [execGpuInsts, stepGpuInst, hregs, hlog]
              · cases hm
            | succ _ => simp [matchGpuInstLowering] at hm
          | _ => simp [matchGpuInstLowering] at hm
      | binop op lhs rhs =>
        cases op with
        | add =>
          cases lhs with
          | var base =>
            cases rhs with
            | const off =>
              cases kernel with
              | nil => simp [matchGpuInstLowering] at hm
              | cons i1 rest =>
                cases i1 with
                | storeGlobal rbase rval disp =>
                  simp only [matchGpuInstLowering] at hm
                  split at hm
                  · rename_i hcond
                    simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
                    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                    rcases hcond with ⟨⟨⟨⟨⟨hbase, hv⟩, hrbase⟩, hrval⟩, hdisp⟩, hpsafe⟩
                    subst hrbase; subst hrval; subst hdisp
                    refine ⟨[.storeGlobal (rm base) (rm v) off.toNat], rfl, ?_, ?_⟩
                    · intro airSt airSt' gSt hagree hexec
                      simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                      subst hexec
                      rcases hagree with ⟨ht, hmem, hregs, hpm⟩
                      have hbase_eq := hregs base (List.contains_iff_mem.mp hbase)
                      have hv_eq := hregs v (List.contains_iff_mem.mp hv)
                      have hoff : BitVec.ofNat 64 off.toNat = off := by
                        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
                      refine ⟨ht, ?_, hregs, hpm⟩
                      simp [execGpuInsts, stepGpuInst, hmem, hbase_eq, hv_eq, hoff]
                    · intro g1 g2 ht htid hregs hpm hmem hlog
                      have hpbase := hpm base (List.contains_iff_mem.mp hbase)
                      have hsafe := provStoreSafe_sound spec g1.tid ht houtBound (g1.regs (rm base)) _ off.toNat hpbase hpsafe
                      have hdisj := laneWriteRange_disjoint_input spec g1.tid ht hioDisj
                      let a := g1.regs (rm base) + BitVec.ofNat 64 off.toNat
                      let w := g1.regs (rm v)
                      have hwr : WritesInRange (laneWriteRange spec g1.tid) [(a, w)] := by
                        intro u hu
                        simp only [List.mem_singleton] at hu
                        subst hu
                        exact hsafe
                      have hmem' : MemAgreeOn (inputRange spec) (store64 g1.globalMem a w) (store64 g2.globalMem a w) := by
                        intro q hlo hhi
                        have hout : q.toNat < a.toNat ∨ a.toNat + 8 ≤ q.toNat := by
                          dsimp only [a] at hsafe ⊢
                          rcases hdisj with h1 | h2 <;> omega
                        rw [store64_byte_outside g1.globalMem a q w hsafe.1 hout,
                            store64_byte_outside g2.globalMem a q w hsafe.1 hout]
                        exact hmem q hlo hhi
                      refine ⟨⟨[(a, w)], rfl, hwr⟩, rfl, rfl, rfl, hregs, hpm, ?_, ?_⟩
                      · simpa [execGpuInsts, stepGpuInst, hregs, a, w] using hmem'
                      · simp [execGpuInsts, stepGpuInst, hregs, hlog]
                  · cases hm
                | _ => simp [matchGpuInstLowering] at hm
            | _ => simp [matchGpuInstLowering] at hm
          | _ => simp [matchGpuInstLowering] at hm
        | _ => simp [matchGpuInstLowering] at hm
      | _ => simp [matchGpuInstLowering] at hm
    | _ => simp [matchGpuInstLowering] at hm
  | assign dst rhs =>
    cases rhs with
    | var x =>
      cases kernel with
      | nil => simp [matchGpuInstLowering] at hm
      | cons i1 rest =>
        cases i1 with
        | movReg rd rx =>
          simp only [matchGpuInstLowering] at hm
          split at hm
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨⟨hx, hnc⟩, hrd⟩, hrx⟩
            subst hrd; subst hrx
            refine ⟨[.movReg (rm dst) (rm x)], rfl, ?_, ?_⟩
            · intro airSt airSt' gSt hagree hexec
              simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
              subst hexec
              rcases hagree with ⟨ht, hmem, hregs, hpm⟩
              have hx_eq := hregs x (List.contains_iff_mem.mp hx)
              have hpx := hpm x (List.contains_iff_mem.mp hx)
              refine ⟨ht, hmem, ?_, ?_⟩
              · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hx_eq, AirState.set] using
                  gpuRegs_setReg_agree rm live dst (airSt.env x) gSt.regs airSt.env hregs hnc
              · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, AirState.set] using
                  provMap_cons_holds spec gSt.tid live pm dst (lookupProv pm x) (airSt.env x) airSt.env hpm hpx
            · intro g1 g2 _ _ hregs hpm hmem hlog
              have hpx := hpm x (List.contains_iff_mem.mp hx)
              refine ⟨⟨[], by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg], writesInRange_nil _⟩,
                rfl, rfl, rfl, by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hregs], ?_, hmem, hlog⟩
              simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg] using
                provMap_cons_holds_regs spec g1.tid rm live pm dst (lookupProv pm x) (g1.regs (rm x)) g1.regs hnc hpm hpx
          · cases hm
        | _ => simp [matchGpuInstLowering] at hm
    | const v =>
      cases kernel with
      | nil => simp [matchGpuInstLowering] at hm
      | cons i1 rest =>
        cases i1 with
        | movImm rd imm =>
          simp only [matchGpuInstLowering] at hm
          split at hm
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            rcases hcond with ⟨⟨hnc, hrd⟩, himm⟩
            subst hrd; rcases himm with rfl
            refine ⟨[.movImm (rm dst) imm], rfl, ?_, ?_⟩
            · intro airSt airSt' gSt hagree hexec
              simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
              subst hexec
              rcases hagree with ⟨ht, hmem, hregs, hpm⟩
              refine ⟨ht, hmem, ?_, ?_⟩
              · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, AirState.set] using
                  gpuRegs_setReg_agree rm live dst imm gSt.regs airSt.env hregs hnc
              · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, AirState.set] using
                  provMap_cons_holds spec gSt.tid live pm dst .unknown imm airSt.env hpm trivial
            · intro g1 g2 _ _ hregs hpm hmem hlog
              refine ⟨⟨[], by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg], writesInRange_nil _⟩,
                rfl, rfl, rfl, by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hregs], ?_, hmem, hlog⟩
              simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg] using
                provMap_cons_holds_regs spec g1.tid rm live pm dst .unknown imm g1.regs hnc hpm trivial
          · cases hm
        | _ => simp [matchGpuInstLowering] at hm
    | unop uop a =>
      cases a with
      | var x =>
        cases kernel with
        | nil => simp [matchGpuInstLowering] at hm
        | cons i1 rest =>
          cases i1 with
          | unop gop rd rx =>
            simp only [matchGpuInstLowering] at hm
            split at hm
            · rename_i hcond
              simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨⟨⟨⟨hx, hnc⟩, hgop⟩, hrd⟩, hrx⟩
              rcases hgop with rfl; subst hrd; subst hrx
              refine ⟨[.unop gop (rm dst) (rm x)], rfl, ?_, ?_⟩
              · intro airSt airSt' gSt hagree hexec
                simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                subst hexec
                rcases hagree with ⟨ht, hmem, hregs, hpm⟩
                have hx_eq := hregs x (List.contains_iff_mem.mp hx)
                refine ⟨ht, hmem, ?_, ?_⟩
                · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hx_eq, AirState.set] using
                    gpuRegs_setReg_agree rm live dst (evalUnOp gop (airSt.env x)) gSt.regs airSt.env hregs hnc
                · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, AirState.set] using
                    provMap_cons_holds spec gSt.tid live pm dst .unknown _ airSt.env hpm trivial
              · intro g1 g2 _ _ hregs hpm hmem hlog
                refine ⟨⟨[], by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg], writesInRange_nil _⟩,
                  rfl, rfl, rfl, by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hregs], ?_, hmem, hlog⟩
                simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg] using
                  provMap_cons_holds_regs spec g1.tid rm live pm dst .unknown _ g1.regs hnc hpm trivial
            · cases hm
          | _ => simp [matchGpuInstLowering] at hm
      | _ => simp [matchGpuInstLowering] at hm
    | binop op lhs rhs =>
      cases lhs with
      | var x =>
        cases rhs with
        | var y =>
          cases kernel with
          | nil => simp [matchGpuInstLowering] at hm
          | cons i1 rest =>
            cases i1 with
            | binop gop rd rx ry =>
              simp only [matchGpuInstLowering] at hm
              split at hm
              · rename_i hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, _⟩, hgop⟩, hrd⟩, hrx⟩, hry⟩
                rcases hgop with rfl; subst hrd; subst hrx; subst hry
                refine ⟨[.binop gop (rm dst) (rm x) (rm y)], rfl, ?_, ?_⟩
                · intro airSt airSt' gSt hagree hexec
                  simp only [execAirInst, evalExpr, Outcome.bind_ok] at hexec
                  cases hev : evalBinOp gop (airSt.env x) (airSt.env y) with
                  | ub | trap => simp [hev] at hexec
                  | ok res =>
                    simp only [hev, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                    subst hexec
                    rcases hagree with ⟨ht, hmem, hregs, hpm⟩
                    have hx_eq := hregs x (List.contains_iff_mem.mp hx)
                    have hy_eq := hregs y (List.contains_iff_mem.mp hy)
                    have hpx := hpm x (List.contains_iff_mem.mp hx)
                    have hpy := hpm y (List.contains_iff_mem.mp hy)
                    have hres := evalGpuBinOp_matches_air gop (airSt.env x) (airSt.env y) res hev
                    have hpinf := (inferBinOpProv_sound spec gSt.tid ht gop (airSt.env x) _ hpx).1
                      (airSt.env y) _ hpy
                    rw [hres] at hpinf
                    refine ⟨ht, hmem, ?_, ?_⟩
                    · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hx_eq, hy_eq, hres, AirState.set] using
                        gpuRegs_setReg_agree rm live dst res gSt.regs airSt.env hregs hnc
                    · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, AirState.set] using
                        provMap_cons_holds spec gSt.tid live pm dst _ res airSt.env hpm hpinf
                · intro g1 g2 ht _ hregs hpm hmem hlog
                  have hpx := hpm x (List.contains_iff_mem.mp hx)
                  have hpy := hpm y (List.contains_iff_mem.mp hy)
                  have hpinf := (inferBinOpProv_sound spec g1.tid ht gop (g1.regs (rm x)) _ hpx).1
                    (g1.regs (rm y)) _ hpy
                  refine ⟨⟨[], by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg], writesInRange_nil _⟩,
                    rfl, rfl, rfl, by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hregs], ?_, hmem, hlog⟩
                  simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg] using
                    provMap_cons_holds_regs spec g1.tid rm live pm dst _ _ g1.regs hnc hpm hpinf
              · cases hm
            | _ => simp [matchGpuInstLowering] at hm
        | const c =>
          cases kernel with
          | nil => simp [matchGpuInstLowering] at hm
          | cons i1 rest =>
            cases i1 with
            | binopImm gop rd rx imm =>
              simp only [matchGpuInstLowering] at hm
              split at hm
              · rename_i hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨⟨⟨⟨⟨hx, hnc⟩, _⟩, hgop⟩, hrd⟩, hrx⟩, himm⟩
                rcases hgop with rfl; subst hrd; subst hrx; rcases himm with rfl
                refine ⟨[.binopImm gop (rm dst) (rm x) imm], rfl, ?_, ?_⟩
                · intro airSt airSt' gSt hagree hexec
                  simp only [execAirInst, evalExpr, Outcome.bind_ok] at hexec
                  cases hev : evalBinOp gop (airSt.env x) imm with
                  | ub | trap => simp [hev] at hexec
                  | ok res =>
                    simp only [hev, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                    subst hexec
                    rcases hagree with ⟨ht, hmem, hregs, hpm⟩
                    have hx_eq := hregs x (List.contains_iff_mem.mp hx)
                    have hpx := hpm x (List.contains_iff_mem.mp hx)
                    have hres := evalGpuBinOp_matches_air gop (airSt.env x) imm res hev
                    have hpinf := (inferBinOpProv_sound spec gSt.tid ht gop (airSt.env x) _ hpx).2 imm
                    rw [hres] at hpinf
                    refine ⟨ht, hmem, ?_, ?_⟩
                    · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hx_eq, hres, AirState.set] using
                        gpuRegs_setReg_agree rm live dst res gSt.regs airSt.env hregs hnc
                    · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, AirState.set] using
                        provMap_cons_holds spec gSt.tid live pm dst _ res airSt.env hpm hpinf
                · intro g1 g2 ht _ hregs hpm hmem hlog
                  have hpx := hpm x (List.contains_iff_mem.mp hx)
                  have hpinf := (inferBinOpProv_sound spec g1.tid ht gop (g1.regs (rm x)) _ hpx).2 imm
                  refine ⟨⟨[], by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg], writesInRange_nil _⟩,
                    rfl, rfl, rfl, by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hregs], ?_, hmem, hlog⟩
                  simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg] using
                    provMap_cons_holds_regs spec g1.tid rm live pm dst _ _ g1.regs hnc hpm hpinf
              · cases hm
            | _ => simp [matchGpuInstLowering] at hm
        | _ => simp [matchGpuInstLowering] at hm
      | _ => simp [matchGpuInstLowering] at hm
    | cmp c lhs rhs =>
      cases lhs with
      | var x =>
        cases rhs with
        | var y =>
          cases kernel with
          | nil => simp [matchGpuInstLowering] at hm
          | cons i1 rest =>
            cases i1 with
            | cmp gc rd rx ry =>
              simp only [matchGpuInstLowering] at hm
              split at hm
              · rename_i hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                rcases hcond with ⟨⟨⟨⟨⟨⟨hx, hy⟩, hnc⟩, hgc⟩, hrd⟩, hrx⟩, hry⟩
                rcases hgc with rfl; subst hrd; subst hrx; subst hry
                refine ⟨[.cmp gc (rm dst) (rm x) (rm y)], rfl, ?_, ?_⟩
                · intro airSt airSt' gSt hagree hexec
                  simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                  subst hexec
                  rcases hagree with ⟨ht, hmem, hregs, hpm⟩
                  have hx_eq := hregs x (List.contains_iff_mem.mp hx)
                  have hy_eq := hregs y (List.contains_iff_mem.mp hy)
                  refine ⟨ht, hmem, ?_, ?_⟩
                  · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hx_eq, hy_eq, AirState.set] using
                      gpuRegs_setReg_agree rm live dst _ gSt.regs airSt.env hregs hnc
                  · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, AirState.set] using
                      provMap_cons_holds spec gSt.tid live pm dst .unknown _ airSt.env hpm trivial
                · intro g1 g2 _ _ hregs hpm hmem hlog
                  refine ⟨⟨[], by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg], writesInRange_nil _⟩,
                    rfl, rfl, rfl, by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hregs], ?_, hmem, hlog⟩
                  simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg] using
                    provMap_cons_holds_regs spec g1.tid rm live pm dst .unknown _ g1.regs hnc hpm trivial
              · cases hm
            | _ => simp [matchGpuInstLowering] at hm
        | _ => simp [matchGpuInstLowering] at hm
      | _ => simp [matchGpuInstLowering] at hm
    | select cond tv fv =>
      cases cond with
      | var c =>
        cases tv with
        | var t =>
          cases fv with
          | var f =>
            cases kernel with
            | nil => simp [matchGpuInstLowering] at hm
            | cons i1 rest =>
              cases i1 with
              | select rd rc rt rf =>
                simp only [matchGpuInstLowering] at hm
                split at hm
                · rename_i hcond
                  simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨hc, ht⟩, hf⟩, hnc⟩, hrd⟩, hrc⟩, hrt⟩, hrf⟩
                  subst hrd; subst hrc; subst hrt; subst hrf
                  refine ⟨[.select (rm dst) (rm c) (rm t) (rm f)], rfl, ?_, ?_⟩
                  · intro airSt airSt' gSt hagree hexec
                    simp only [execAirInst, evalExpr, Outcome.bind_ok, Outcome.ok.injEq] at hexec
                    subst hexec
                    rcases hagree with ⟨htid, hmem, hregs, hpm⟩
                    have hc_eq := hregs c (List.contains_iff_mem.mp hc)
                    have ht_eq := hregs t (List.contains_iff_mem.mp ht)
                    have hf_eq := hregs f (List.contains_iff_mem.mp hf)
                    refine ⟨htid, hmem, ?_, ?_⟩
                    · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hc_eq, ht_eq, hf_eq, AirState.set] using
                        gpuRegs_setReg_agree rm live dst _ gSt.regs airSt.env hregs hnc
                    · simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg, AirState.set] using
                        provMap_cons_holds spec gSt.tid live pm dst .unknown _ airSt.env hpm trivial
                  · intro g1 g2 _ _ hregs hpm hmem hlog
                    refine ⟨⟨[], by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg], writesInRange_nil _⟩,
                      rfl, rfl, rfl, by simp [execGpuInsts, stepGpuInst, GpuLaneState.setReg, hregs], ?_, hmem, hlog⟩
                    simpa [execGpuInsts, stepGpuInst, GpuLaneState.setReg] using
                      provMap_cons_holds_regs spec g1.tid rm live pm dst .unknown _ g1.regs hnc hpm trivial
                · cases hm
              | _ => simp [matchGpuInstLowering] at hm
          | _ => simp [matchGpuInstLowering] at hm
        | _ => simp [matchGpuInstLowering] at hm
      | _ => simp [matchGpuInstLowering] at hm
    | assume _ _ => simp [matchGpuInstLowering] at hm

private theorem matchGpuInstsLowering_sound
    (spec : GpuWorkgroupSpec) (rm : GpuRegMap)
    (hgeom : validateWorkgroupDisjoint spec = true)
    (insts : List AirInst) :
    ∀ (live liveOut : List ValId) (pm : List (ValId × GpuProv)) (kernel : List GpuInst),
      matchGpuInstsLowering spec rm live pm insts kernel = some liveOut →
      (∀ (airSt airSt' : AirState) (gSt : GpuLaneState),
        GpuLaneAgree spec rm live pm airSt gSt →
        execAirInsts airSt insts = .ok airSt' →
        let gEnd := execGpuInsts gSt kernel
        gEnd.globalMem = airSt'.mem ∧
        ∀ v ∈ liveOut, gEnd.regs (rm v) = airSt'.env v) ∧
      (∀ (g1 g2 : GpuLaneState),
        g1.tid < spec.numThreads →
        g1.tid = g2.tid →
        g1.regs = g2.regs →
        (∀ v ∈ live, (lookupProv pm v).holds spec g1.tid (g1.regs (rm v))) →
        MemAgreeOn (inputRange spec) g1.globalMem g2.globalMem →
        g1.globalLog = g2.globalLog →
        let g1' := execGpuInsts g1 kernel
        let g2' := execGpuInsts g2 kernel
        (∃ delta, g1'.globalLog = g1.globalLog ++ delta ∧ WritesInRange (laneWriteRange spec g1.tid) delta) ∧
        g1'.sharedMem = g1.sharedMem ∧
        g1'.regs = g2'.regs ∧
        g1'.globalLog = g2'.globalLog) := by
  induction insts with
  | nil =>
    intro live liveOut pm kernel hm
    cases kernel with
    | cons _ _ => simp [matchGpuInstsLowering] at hm
    | nil =>
      simp only [matchGpuInstsLowering, Option.some.injEq] at hm
      subst hm
      refine ⟨?_, ?_⟩
      · intro airSt airSt' gSt hagree hexec
        simp only [execAirInsts_nil, Outcome.ok.injEq] at hexec
        subst hexec
        exact ⟨hagree.2.1, hagree.2.2.1⟩
      · intro g1 g2 _ _ hregs _ _ hlog
        exact ⟨⟨[], by simp, writesInRange_nil _⟩, rfl, hregs, hlog⟩
  | cons inst rest ih =>
    intro live liveOut pm kernel hm
    simp only [matchGpuInstsLowering] at hm
    cases h1 : matchGpuInstLowering spec rm live pm inst kernel with
    | none => simp [h1] at hm
    | some triple =>
      rcases triple with ⟨live1, pm1, kernel1⟩
      simp only [h1] at hm
      rcases matchGpuInstLowering_sound spec rm hgeom live live1 pm pm1 inst kernel kernel1 h1 with
        ⟨consumed, hkern, href1, hsep1⟩
      rcases ih live1 liveOut pm1 kernel1 hm with ⟨href2, hsep2⟩
      refine ⟨?_, ?_⟩
      · intro airSt airSt' gSt hagree hexec
        simp only [execAirInsts_cons] at hexec
        cases hi : execAirInst airSt inst with
        | ub | trap => simp [hi] at hexec
        | ok airMid =>
          simp only [hi, Outcome.bind_ok] at hexec
          have hagreeMid := href1 airSt airMid gSt hagree hi
          rw [hkern, execGpuInsts_append]
          exact href2 airMid airSt' (execGpuInsts gSt consumed) hagreeMid hexec
      · intro g1 g2 ht htid hregs hpm hmem hlog
        rcases hsep1 g1 g2 ht htid hregs hpm hmem hlog with
          ⟨⟨d1, hlog1, hwr1⟩, hsh1, htid1, htid2, hregs1, hpm1, hmem1, hlogeq1⟩
        have ht1 : (execGpuInsts g1 consumed).tid < spec.numThreads := by rw [htid1]; exact ht
        have htid12 : (execGpuInsts g1 consumed).tid = (execGpuInsts g2 consumed).tid := by
          rw [htid1, htid2, htid]
        rcases hsep2 (execGpuInsts g1 consumed) (execGpuInsts g2 consumed)
            ht1 htid12 hregs1 hpm1 hmem1 hlogeq1 with
          ⟨⟨d2, hlog2, hwr2⟩, hsh2, hregs2, hlogeq2⟩
        rw [hkern, execGpuInsts_append, execGpuInsts_append]
        refine ⟨⟨d1 ++ d2, ?_, ?_⟩, hsh2.trans hsh1, hregs2, hlogeq2⟩
        · rw [hlog2, hlog1, List.append_assoc]
        · rw [htid1] at hwr2
          exact writesInRange_append hwr1 hwr2

private theorem init_prov_holds (spec : GpuWorkgroupSpec) (rm : GpuRegMap)
    (tidVal inBaseVal outBaseVal : ValId) (liveIn : List ValId)
    (tid : Nat) (regs : GpuReg → BitVec 64)
    (hinit : GpuLaneInitValid spec rm tidVal inBaseVal outBaseVal liveIn tid regs) :
    ∀ v ∈ liveIn,
      (lookupProv [(tidVal, .tid), (inBaseVal, .inBase), (outBaseVal, .outBase)] v).holds
        spec tid (regs (rm v)) := by
  rcases hinit with ⟨_, htid, hin, hout, _, _, _⟩
  intro v hv
  by_cases h1 : tidVal = v
  · subst h1; simp [lookupProv, GpuProv.holds, htid hv]
  · by_cases h2 : inBaseVal = v
    · subst h2; simp [lookupProv, h1, GpuProv.holds, hin hv]
    · by_cases h3 : outBaseVal = v
      · subst h3; simp [lookupProv, h1, h2, GpuProv.holds, hout hv]
      · simp [lookupProv, h1, h2, h3, GpuProv.holds]

/--
**Master GPU Semantic Soundness Theorem (`validateGpuLowering_sound`)**:
Any GPU kernel validated by `validateGpuLowering` refines `BlazeAir` (`execAirBlock`) on every
lane `tid < spec.numThreads`, producing exact `retVal` in `retReg` and exact `airMem'` in `globalMem`!
-/
theorem validateGpuLowering_sound
    (spec : GpuWorkgroupSpec) (air : AirBlock) (kernel : List GpuInst)
    (rm : GpuRegMap) (tidVal inBaseVal outBaseVal : ValId) (retReg : GpuReg) (liveIn : List ValId)
    (hval : validateGpuLowering spec air kernel rm tidVal inBaseVal outBaseVal retReg liveIn = true) :
    ∀ (airSt : AirState) (gSt : GpuLaneState),
      GpuLaneInitValid spec rm tidVal inBaseVal outBaseVal liveIn gSt.tid gSt.regs →
      gSt.globalMem = airSt.mem →
      (∀ v ∈ liveIn, gSt.regs (rm v) = airSt.env v) →
      ∀ (retVal : BitVec 64) (airMem' : ByteMem),
        execAirBlock air airSt = .ok (retVal, airMem') →
        let gEnd := execGpuInsts gSt kernel
        gEnd.regs retReg = retVal ∧ gEnd.globalMem = airMem' := by
  unfold validateGpuLowering at hval
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨hgeom, hm_rest⟩
  cases hm : matchGpuInstsLowering spec rm liveIn [(tidVal, .tid), (inBaseVal, .inBase), (outBaseVal, .outBase)] air.insts kernel with
  | none => simp [hm] at hm_rest
  | some liveOut =>
    simp only [hm] at hm_rest
    cases hterm : air.term with
    | jmp _ | br _ _ _ => simp [hterm] at hm_rest
    | ret rExpr =>
      cases rExpr with
      | var r =>
        simp only [hterm, Bool.and_eq_true, beq_iff_eq] at hm_rest
        rcases hm_rest with ⟨hr, hrmr⟩
        have href := (matchGpuInstsLowering_sound spec rm hgeom air.insts liveIn liveOut _ kernel hm).1
        intro airSt gSt hinit hmem hregs retVal airMem' hblk
        simp only [execAirBlock, hterm] at hblk
        cases hi : execAirInsts airSt air.insts with
        | ub | trap => simp [hi] at hblk
        | ok airEnd =>
          simp only [hi, Outcome.bind_ok, evalExpr, Outcome.ok.injEq, Prod.mk.injEq] at hblk
          rcases hblk with ⟨rfl, rfl⟩
          have hpm : ∀ v ∈ liveIn,
              (lookupProv [(tidVal, .tid), (inBaseVal, .inBase), (outBaseVal, .outBase)] v).holds
                spec gSt.tid (airSt.env v) := by
            intro v hv
            rw [← hregs v hv]
            exact init_prov_holds spec rm tidVal inBaseVal outBaseVal liveIn gSt.tid gSt.regs hinit v hv
          have hagree : GpuLaneAgree spec rm liveIn _ airSt gSt := ⟨hinit.1, hmem, hregs, hpm⟩
          rcases href airSt airEnd gSt hagree hi with ⟨hmemEnd, hregsEnd⟩
          exact ⟨by rw [← hrmr]; exact hregsEnd r (List.contains_iff_mem.mp hr), hmemEnd⟩
      | _ => simp [hterm] at hm_rest

/--
**Master Separation-Logic Disjoint Workgroup Ownership Theorem (`validateGpuLowering_disjoint_writes`)**:
Any GPU kernel validated by `validateGpuLowering` satisfies `GpuDisjointWrites` across all distinct
threads `t1 ≠ t2` in `[0, spec.numThreads)`!
-/
theorem validateGpuLowering_disjoint_writes
    (spec : GpuWorkgroupSpec) (air : AirBlock) (kernel : List GpuInst)
    (rm : GpuRegMap) (tidVal inBaseVal outBaseVal : ValId) (retReg : GpuReg) (liveIn : List ValId)
    (hval : validateGpuLowering spec air kernel rm tidVal inBaseVal outBaseVal retReg liveIn = true)
    (laneRegs0 : Nat → GpuReg → BitVec 64)
    (hinit : ∀ t < spec.numThreads, GpuLaneInitValid spec rm tidVal inBaseVal outBaseVal liveIn t (laneRegs0 t)) :
    GpuDisjointWrites spec kernel laneRegs0 := by
  unfold validateGpuLowering at hval
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨hgeom, hm_rest⟩
  cases hm : matchGpuInstsLowering spec rm liveIn [(tidVal, .tid), (inBaseVal, .inBase), (outBaseVal, .outBase)] air.insts kernel with
  | none => simp [hm] at hm_rest
  | some liveOut =>
    have hsep := (matchGpuInstsLowering_sound spec rm hgeom air.insts liveIn liveOut _ kernel hm).2
    intro t1 t2 m1 m2 sh1 sh2 ht1 ht2 hne
    have hpm1 := init_prov_holds spec rm tidVal inBaseVal outBaseVal liveIn t1 (laneRegs0 t1) (hinit t1 ht1)
    have hpm2 := init_prov_holds spec rm tidVal inBaseVal outBaseVal liveIn t2 (laneRegs0 t2) (hinit t2 ht2)
    let s1 : GpuLaneState := ⟨t1, laneRegs0 t1, m1, sh1, [], []⟩
    let s2 : GpuLaneState := ⟨t2, laneRegs0 t2, m2, sh2, [], []⟩
    rcases hsep s1 s1 ht1 rfl rfl hpm1 (memAgreeOn_refl _ m1) rfl with ⟨⟨d1, hd1, hwr1⟩, _⟩
    rcases hsep s2 s2 ht2 rfl rfl hpm2 (memAgreeOn_refl _ m2) rfl with ⟨⟨d2, hd2, hwr2⟩, _⟩
    simp only [s1, s2, List.nil_append] at hd1 hd2
    refine ⟨?_, ?_, laneWriteRange_disjoint spec t1 t2 hne⟩
    · rw [hd1]; exact hwr1
    · rw [hd2]; exact hwr2

/--
**Master Race-Freedom & Permutation Determinism Theorem (`validateGpuLowering_race_free`)**:
For ANY GPU kernel validated by `validateGpuLowering` and **ANY permutation `sched` of thread IDs
`[0, 1, ..., numThreads - 1]`**, concurrent workgroup execution `execGpuGridSchedule grid kernel sched`
yields the **EXACT SAME deterministic `GpuGrid`** (byte-identical `globalMem`, `sharedMem`, and every
lane's registers) as sequential lane order `execGpuGridSequential grid kernel`!
-/
theorem validateGpuLowering_race_free
    (spec : GpuWorkgroupSpec) (air : AirBlock) (kernel : List GpuInst)
    (rm : GpuRegMap) (tidVal inBaseVal outBaseVal : ValId) (retReg : GpuReg) (liveIn : List ValId)
    (hval : validateGpuLowering spec air kernel rm tidVal inBaseVal outBaseVal retReg liveIn = true)
    (grid : GpuGrid) (hspec : grid.spec = spec)
    (hinit : ∀ t < spec.numThreads, GpuLaneInitValid spec rm tidVal inBaseVal outBaseVal liveIn t (grid.laneRegs t))
    (sched : List Nat) (hperm : sched.Perm (List.range spec.numThreads)) :
    execGpuGridSchedule grid kernel sched = execGpuGridSequential grid kernel := by
  subst hspec
  unfold validateGpuLowering at hval
  simp only [Bool.and_eq_true] at hval
  rcases hval with ⟨hgeom, hm_rest⟩
  have hio := (validateWorkgroupDisjoint_sound grid.spec hgeom).2.2.2.2
  cases hm : matchGpuInstsLowering grid.spec rm liveIn [(tidVal, .tid), (inBaseVal, .inBase), (outBaseVal, .outBase)] air.insts kernel with
  | none => simp [hm] at hm_rest
  | some liveOut =>
    have hsep := (matchGpuInstsLowering_sound grid.spec rm hgeom air.insts liveIn liveOut _ kernel hm).2
    have hlaneSafe : ∀ t < grid.spec.numThreads, LaneSeparationSafe grid.spec kernel t (grid.laneRegs t) := by
      intro t ht
      have hpm := init_prov_holds grid.spec rm tidVal inBaseVal outBaseVal liveIn t (grid.laneRegs t) (hinit t ht)
      refine ⟨?_, ?_⟩
      · intro m sh
        let s : GpuLaneState := ⟨t, grid.laneRegs t, m, sh, [], []⟩
        rcases hsep s s ht rfl rfl hpm (memAgreeOn_refl _ m) rfl with ⟨⟨d, hd, hwr⟩, hsh, _⟩
        simp only [s, List.nil_append] at hd
        exact ⟨by rw [hd]; exact hwr, hsh⟩
      · intro m1 m2 sh hmIn _
        let s1 : GpuLaneState := ⟨t, grid.laneRegs t, m1, sh, [], []⟩
        let s2 : GpuLaneState := ⟨t, grid.laneRegs t, m2, sh, [], []⟩
        rcases hsep s1 s2 ht rfl rfl hpm hmIn rfl with ⟨_, _, hregsEq, hlogEq⟩
        exact ⟨hregsEq, hlogEq⟩
    have hndRange : (List.range grid.spec.numThreads).Nodup := List.nodup_range
    have hndSched : sched.Nodup := (hperm.nodup_iff).mpr hndRange
    have hltSched : ∀ t ∈ sched, t < grid.spec.numThreads := by
      intro t ht
      exact List.mem_range.mp (hperm.mem_iff.mp ht)
    unfold execGpuGridSequential
    exact execGpuGridSchedule_perm kernel sched (List.range grid.spec.numThreads) hperm
      grid hndSched hltSched hio (fun t ht => hlaneSafe t (hltSched t ht))

/--
**Multi-Phase Barrier-Synchronized Race-Freedom Theorem (`execGpuMultiPhase_race_free`)**:
Across arbitrarily many barrier-separated phases where each phase satisfies `LaneSeparationSafe`,
ANY per-phase schedule permutations yield the EXACT same final `GpuGrid` as sequential lane order!
-/
theorem execGpuMultiPhase_race_free
    (phases : List (List GpuInst × List Nat)) :
    ∀ (grid : GpuGrid),
      DisjointRanges (allOutputRange grid.spec) (inputRange grid.spec) →
      (∀ p ∈ phases,
        p.2.Perm (List.range grid.spec.numThreads) ∧
        ∀ (regs : Nat → GpuReg → BitVec 64) (t : Nat),
          t < grid.spec.numThreads → LaneSeparationSafe grid.spec p.1 t (regs t)) →
      execGpuMultiPhaseSchedule grid phases =
      execGpuMultiPhaseSchedule grid (phases.map fun p => (p.1, List.range grid.spec.numThreads)) := by
  induction phases with
  | nil => intro _ _ _; rfl
  | cons hd rest ih =>
    rcases hd with ⟨phase, sched⟩
    intro grid hio hall
    have hhd := hall (phase, sched) (List.Mem.head rest)
    have hrest : ∀ p ∈ rest,
        p.2.Perm (List.range grid.spec.numThreads) ∧
        ∀ (regs : Nat → GpuReg → BitVec 64) (t : Nat),
          t < grid.spec.numThreads → LaneSeparationSafe grid.spec p.1 t (regs t) :=
      fun p hp => hall p (List.Mem.tail _ hp)
    have hndSched : sched.Nodup := (hhd.1.nodup_iff).mpr List.nodup_range
    have hltSched : ∀ t ∈ sched, t < grid.spec.numThreads :=
      fun t ht => List.mem_range.mp (hhd.1.mem_iff.mp ht)
    have hstepEq : execGpuGridSchedule grid phase sched =
        execGpuGridSchedule grid phase (List.range grid.spec.numThreads) :=
      execGpuGridSchedule_perm phase sched (List.range grid.spec.numThreads) hhd.1
        grid hndSched hltSched hio (fun t ht => hhd.2 grid.laneRegs t (hltSched t ht))
    have hspecEq : (execGpuGridSchedule grid phase (List.range grid.spec.numThreads)).spec = grid.spec := by
      suffices ∀ (g : GpuGrid) (s : List Nat), (execGpuGridSchedule g phase s).spec = g.spec from this grid _
      intro g s
      induction s generalizing g with
      | nil => rfl
      | cons t ts iht => exact iht (execGpuLaneOnGrid g phase t)
    simp only [execGpuMultiPhaseSchedule, List.map_cons, hstepEq]
    have hio' : DisjointRanges (allOutputRange (execGpuGridSchedule grid phase (List.range grid.spec.numThreads)).spec)
        (inputRange (execGpuGridSchedule grid phase (List.range grid.spec.numThreads)).spec) := by
      rw [hspecEq]; exact hio
    have hrest' : ∀ p ∈ rest,
        p.2.Perm (List.range (execGpuGridSchedule grid phase (List.range grid.spec.numThreads)).spec.numThreads) ∧
        ∀ (regs : Nat → GpuReg → BitVec 64) (t : Nat),
          t < (execGpuGridSchedule grid phase (List.range grid.spec.numThreads)).spec.numThreads →
          LaneSeparationSafe (execGpuGridSchedule grid phase (List.range grid.spec.numThreads)).spec p.1 t (regs t) := by
      rw [hspecEq]; exact hrest
    simpa [hspecEq] using ih (execGpuGridSchedule grid phase (List.range grid.spec.numThreads)) hio' hrest'


/-! ============================================================================
    PART 3: CONCRETE `decide`-VERIFIED END-TO-END PROOFS (WASM & 4-LANE GPU)
    ============================================================================ -/

/-! ### 3A. End-to-End `AIR → WASM` Raw Bytecode Proofs -/

/-- Identity local map for WASM examples (`ValId i ↦ LocalIdx i`). -/
def exampleWasmLocalMap : WasmLocalMap := fun v => v

/--
Concrete W3C WebAssembly lowering of `exampleAirAfter` (from `BlazeSemantics.TransVal`):
- `v2 := v0 << 3` (`local.get 0; i64.const 3; i64.shl; local.set 2`)
- `v3 := v2 + v1` (`local.get 2; local.get 1; i64.add; local.set 3`)
- `v4 := v3 - v0` (`local.get 3; local.get 0; i64.sub; local.set 4`)
- `v5 := select (v4 <u v1) v3 v4` (`local.get 3; local.get 4; local.get 4; local.get 1; i64.lt_u; select; local.set 5`)
- `ret v5` (`local.get 5`)
-/
def exampleWasmOptCode : List WasmInst :=
  [ .localGet 0, .i64Const 3#64, .i64Shl, .localSet 2
  , .localGet 2, .localGet 1, .i64Add, .localSet 3
  , .localGet 3, .localGet 0, .i64Sub, .localSet 4
  , .localGet 3, .localGet 4, .localGet 4, .localGet 1, .i64LtU, .select, .localSet 5
  , .localGet 5 ]

/-- Exact byte length of raw W3C WASM bytecode `encodeWasmSeq exampleWasmOptCode` (35 bytes). -/
theorem exampleWasmOptCode_byte_len : (encodeWasmSeq exampleWasmOptCode).length = 35 := by decide

/-- Raw W3C WASM bytecode round-trip verified by `decide`. -/
theorem exampleWasmOptCode_roundtrip :
    decodeWasmSeq (encodeWasmSeq exampleWasmOptCode) = some exampleWasmOptCode := by decide

/--
**End-to-End Optimized `AIR → Raw WASM Bytecode` Theorem**:
Decoding and executing the 34 raw W3C WASM bytes `encodeWasmSeq exampleWasmOptCode` via
`execWasmBytes` refines unoptimized `exampleAirBefore` across ALL `2^128` pairs of 64-bit inputs
with ZERO traps on both `Wasm32` and `Wasm64`!
-/
theorem example_wasm_e2e_opt_raw_bytes_verified :
    ∀ (airSt : AirState) (wSt : WasmState),
      WasmLocalsAgree exampleWasmLocalMap [0, 1] airSt wSt →
      ∀ (retVal : BitVec 64) (airMem' : ByteMem),
        execAirBlock exampleAirBefore airSt = .ok (retVal, airMem') →
        ∃ wSt', execWasmBytes wSt (encodeWasmSeq exampleWasmOptCode) = .cont wSt' ∧
          wSt'.stack = retVal :: wSt.stack ∧
          wSt'.mem.data = airMem' ∧
          wSt'.mem.memBytes = wSt.mem.memBytes ∧
          wSt'.mem.mode = wSt.mem.mode := by
  have hchain := validatePassChainAndWasmLowering_sound exampleAirBefore [exampleAirMid] exampleAirAfter
    exampleWasmOptCode exampleWasmLocalMap [0, 1] (by decide) (by decide)
  intro airSt wSt hagree retVal airMem' hblk
  have hsafe : AirBlockMemSafe wSt.mem.mode wSt.mem.memBytes exampleAirAfter airSt := by
    simp [AirBlockMemSafe, AirInstsMemSafe, AirInstMemSafe, exampleAirAfter]
  rcases hchain airSt wSt hagree hsafe retVal airMem' hblk with ⟨wSt', hseq, hrest⟩
  refine ⟨wSt', ?_, hrest⟩
  simp [execWasmBytes, decodeWasmSeq_encodeWasmSeq, hseq]

/--
Memory-using AIR block (load + add + mul + store + signed `select`):
- `v2 := load64 (v0 + 16)`
- `v3 := v2 + 8`
- `v4 := v3 * v1`
- `store64 (v0 + 24) v4`
- `v5 := select (v4 >s v2) v4 v3`
- `ret v5`
-/
def exampleWasmMemAir : AirBlock :=
  { insts :=
      [ .load64 2 (.binop .add (.var 0) (.const 16#64))
      , .assign 3 (.binop .add (.var 2) (.const 8#64))
      , .assign 4 (.binop .mul (.var 3) (.var 1))
      , .store64 (.binop .add (.var 0) (.const 24#64)) (.var 4)
      , .assign 5 (.select (.cmp .sgt (.var 4) (.var 2)) (.var 4) (.var 3)) ]
  , term := .ret (.var 5) }

/-- Concrete W3C WASM bytecode lowering of `exampleWasmMemAir` (with `i64.load align=3 offset=16` & `i64.store align=3 offset=24`). -/
def exampleWasmMemCode : List WasmInst :=
  [ .localGet 0, .i64Load 3 16, .localSet 2
  , .localGet 2, .i64Const 8#64, .i64Add, .localSet 3
  , .localGet 3, .localGet 1, .i64Mul, .localSet 4
  , .localGet 0, .localGet 4, .i64Store 3 24
  , .localGet 4, .localGet 3, .localGet 4, .localGet 2, .i64GtS, .select, .localSet 5
  , .localGet 5 ]

/-- Exact byte length of `encodeWasmSeq exampleWasmMemCode` (42 bytes). -/
theorem exampleWasmMemCode_byte_len : (encodeWasmSeq exampleWasmMemCode).length = 42 := by decide

/--
**End-to-End Memory-Safe `AIR → Raw WASM Bytecode` Theorem (Both `Wasm32` & `Wasm64`)**:
Whenever the base pointer `v0` satisfies `v0.toNat + 32 ≤ wSt.mem.memBytes ≤ mode.maxMemBytes`,
decoding and executing the 42 raw W3C WASM bytes NEVER traps out-of-bounds, returns exact `retVal`
on top of stack, and matches `airMem'` byte-for-byte!
-/
theorem example_wasm_mem_raw_bytes_verified :
    ∀ (airSt : AirState) (wSt : WasmState),
      WasmLocalsAgree exampleWasmLocalMap [0, 1] airSt wSt →
      (airSt.env 0).toNat + 32 ≤ wSt.mem.memBytes →
      wSt.mem.memBytes ≤ wSt.mem.mode.maxMemBytes →
      ∀ (retVal : BitVec 64) (airMem' : ByteMem),
        execAirBlock exampleWasmMemAir airSt = .ok (retVal, airMem') →
        ∃ wSt', execWasmBytes wSt (encodeWasmSeq exampleWasmMemCode) = .cont wSt' ∧
          wSt'.stack = retVal :: wSt.stack ∧
          wSt'.mem.data = airMem' ∧
          wSt'.mem.memBytes = wSt.mem.memBytes ∧
          wSt'.mem.mode = wSt.mem.mode := by
  have hraw := validateWasmLowering_raw_bytes_sound exampleWasmMemAir exampleWasmMemCode
    exampleWasmLocalMap [0, 1] (by decide)
  intro airSt wSt hagree hbound hmax retVal airMem' hblk
  have hsafe : AirBlockMemSafe wSt.mem.mode wSt.mem.memBytes exampleWasmMemAir airSt := by
    simp only [AirBlockMemSafe, AirInstsMemSafe, AirInstMemSafe, exampleWasmMemAir, MemAddrSafe]
    have h16 : (16#64 : BitVec 64).toNat = 16 := rfl
    have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
    refine ⟨⟨by omega, hmax⟩, fun st1 h1 => ?_⟩
    simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at h1
    subst h1
    refine ⟨trivial, fun st2 h2 => ?_⟩
    simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at h2
    subst h2
    refine ⟨trivial, fun st3 h3 => ?_⟩
    simp only [execAirInst, evalExpr, evalBinOp, Outcome.bind_ok, Outcome.ok.injEq] at h3
    subst h3
    refine ⟨?_, fun st4 h4 => ?_⟩
    · simp only [AirState.set]
      change (airSt.env 0).toNat + (24#64 : BitVec 64).toNat + 8 ≤ wSt.mem.memBytes ∧
        wSt.mem.memBytes ≤ wSt.mem.mode.maxMemBytes
      exact ⟨by omega, hmax⟩
    · exact ⟨trivial, fun _ _ => trivial⟩
  exact hraw airSt wSt hagree hsafe retVal airMem' hblk

/-- Concrete structured control-flow WASM bytecode (`block` + `br_if 0` + `br 0`) verified by `decide`. -/
def exampleWasmBlockCode : List WasmInst :=
  [ .block
      [ .localGet 0
      , .i64Const 10#64
      , .i64LtU
      , .brIf 0
      , .i64Const 99#64
      , .localSet 1
      , .br 0
      , .i64Const 777#64
      , .localSet 1 ]
  , .localGet 1 ]

theorem example_wasm_block_raw_bytes_roundtrip :
    decodeWasmSeq (encodeWasmSeq exampleWasmBlockCode) = some exampleWasmBlockCode := by decide

theorem example_wasm_block_concrete_exec :
    let zeroMem : WasmLinearMem := ⟨.wasm64, 65536, fun _ => 0#8⟩
    let stSkip : WasmState := ⟨[], fun | 0 => 5#64 | 1 => 42#64 | _ => 0#64, zeroMem⟩
    let stFall : WasmState := ⟨[], fun | 0 => 20#64 | 1 => 42#64 | _ => 0#64, zeroMem⟩
    (match execWasmBytes stSkip (encodeWasmSeq exampleWasmBlockCode) with
     | .cont s => s.stack == [42#64]
     | _ => false) = true ∧
    (match execWasmBytes stFall (encodeWasmSeq exampleWasmBlockCode) with
     | .cont s => s.stack == [99#64]
     | _ => false) = true := by decide

/-! ### 3B. End-to-End `AIR → GPU` 4-Lane Parallel Kernel Race-Freedom & Output Proofs -/

/--
Concrete 4-lane GPU workgroup geometry:
- `numThreads = 4` (4 SIMT lanes: `tid ∈ {0, 1, 2, 3}`)
- Read-only input buffer: `[0x0000, 0x0040)` (`inSize = 64` bytes; 4 × 8-byte inputs with headroom)
- Disjoint per-lane output slices: `[0x1000 + tid * 16, 0x1000 + (tid + 1) * 16)` (`outStride = 16` bytes)
-/
def exampleGpuSpec : GpuWorkgroupSpec :=
  { numThreads := 4
  , inBase     := 0x0000#64
  , inSize     := 64
  , outBase    := 0x1000#64
  , outStride  := 16
  , sharedSize := 256 }

/--
Concrete per-lane GPU `AirBlock`:
- Live inputs: `v0 = tid`, `v1 = inBase`, `v2 = outBase`
- `v3 := v0 << 3`                 (`tid * 8`, input element byte offset)
- `v4 := v1 + v3`                 (`inBase + tid * 8`)
- `v5 := load64 v4`               (`x = input[tid]`)
- `v6 := v5 + v0`                 (`x + tid`)
- `v7 := v6 << 2`                 (`(x + tid) * 4`)
- `v8 := const 100`
- `v9 := v5 <u v8`                (`x <u 100`)
- `v10 := select v9 v7 v6`        (`if x <u 100 then (x + tid) * 4 else (x + tid)`)
- `v11 := v0 << 4`                (`tid * 16`, exclusive output lane offset)
- `v12 := v2 + v11`               (`outBase + tid * 16`)
- `store64 v12 v10`               (`output[tid * 2] = result`)
- `ret v10`
-/
def exampleGpuAir : AirBlock :=
  { insts :=
      [ .assign 3 (.binop .shl (.var 0) (.const 3#64))
      , .assign 4 (.binop .add (.var 1) (.var 3))
      , .load64 5 (.var 4)
      , .assign 6 (.binop .add (.var 5) (.var 0))
      , .assign 7 (.binop .shl (.var 6) (.const 2#64))
      , .assign 8 (.const 100#64)
      , .assign 9 (.cmp .ult (.var 5) (.var 8))
      , .assign 10 (.select (.var 9) (.var 7) (.var 6))
      , .assign 11 (.binop .shl (.var 0) (.const 4#64))
      , .assign 12 (.binop .add (.var 2) (.var 11))
      , .store64 (.var 12) (.var 10) ]
  , term := .ret (.var 10) }

/-- Identity GPU virtual register map (`ValId i ↦ GpuReg i`). -/
def exampleGpuRegMap : GpuRegMap := fun v => v

/-- Concrete 11-instruction SIMT GPU kernel lowering `exampleGpuAir`. -/
def exampleGpuKernel : List GpuInst :=
  [ .binopImm .shl 3 0 3#64
  , .binop .add 4 1 3
  , .loadGlobal 5 4 0
  , .binop .add 6 5 0
  , .binopImm .shl 7 6 2#64
  , .movImm 8 100#64
  , .cmp .ult 9 5 8
  , .select 10 9 7 6
  , .binopImm .shl 11 0 4#64
  , .binop .add 12 2 11
  , .storeGlobal 12 10 0 ]

/-- `decide`-verified certification of `exampleGpuKernel` (semantic equivalence + Separation-Logic disjointness!). -/
theorem example_gpu_4lane_validated :
    validateGpuLowering exampleGpuSpec exampleGpuAir exampleGpuKernel
      exampleGpuRegMap 0 1 2 10 [0, 1, 2] = true := by decide

/-- Standard initial register file for lane `tid` binding `r0 = tid`, `r1 = inBase`, `r2 = outBase`. -/
def exampleGpuLaneRegs (tid : Nat) : GpuReg → BitVec 64
  | 0 => BitVec.ofNat 64 tid
  | 1 => exampleGpuSpec.inBase
  | 2 => exampleGpuSpec.outBase
  | _ => 0#64

private theorem exampleGpuLaneRegs_init (t : Nat) (ht : t < 4) :
    GpuLaneInitValid exampleGpuSpec exampleGpuRegMap 0 1 2 [0, 1, 2] t (exampleGpuLaneRegs t) := by
  refine ⟨ht, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · intro _; rfl
  · intro _; rfl
  · intro _; rfl

/--
**End-to-End 4-Lane GPU Per-Lane Refinement Theorem (`example_gpu_4lane_e2e_verified`)**:
Every lane `tid < 4` of `exampleGpuKernel` refines `exampleGpuAir` for ALL initial global memories!
-/
theorem example_gpu_4lane_e2e_verified :
    ∀ (tid : Nat) (_ht : tid < 4) (airSt : AirState) (sh : ByteMem),
      airSt.env 0 = BitVec.ofNat 64 tid →
      airSt.env 1 = exampleGpuSpec.inBase →
      airSt.env 2 = exampleGpuSpec.outBase →
      ∀ (retVal : BitVec 64) (airMem' : ByteMem),
        execAirBlock exampleGpuAir airSt = .ok (retVal, airMem') →
        let gEnd := execGpuInsts ⟨tid, exampleGpuLaneRegs tid, airSt.mem, sh, [], []⟩ exampleGpuKernel
        gEnd.regs 10 = retVal ∧ gEnd.globalMem = airMem' := by
  have hlo := validateGpuLowering_sound exampleGpuSpec exampleGpuAir exampleGpuKernel
    exampleGpuRegMap 0 1 2 10 [0, 1, 2] example_gpu_4lane_validated
  intro tid ht airSt sh h0 h1 h2 retVal airMem' hblk
  apply hlo airSt ⟨tid, exampleGpuLaneRegs tid, airSt.mem, sh, [], []⟩
    (exampleGpuLaneRegs_init tid ht) rfl _ retVal airMem' hblk
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · simp [exampleGpuRegMap, exampleGpuLaneRegs, h0]
  · simp [exampleGpuRegMap, exampleGpuLaneRegs, h1]
  · simp [exampleGpuRegMap, exampleGpuLaneRegs, h2]

/--
**End-to-End 4-Lane GPU Separation-Logic Disjointness Theorem (`example_gpu_4lane_disjoint_writes`)**:
All 4 concurrent lanes write strictly to disjoint 16-byte slices `[0x1000 + tid * 16, 0x1000 + (tid + 1) * 16)`.
-/
theorem example_gpu_4lane_disjoint_writes :
    GpuDisjointWrites exampleGpuSpec exampleGpuKernel exampleGpuLaneRegs :=
  validateGpuLowering_disjoint_writes exampleGpuSpec exampleGpuAir exampleGpuKernel
    exampleGpuRegMap 0 1 2 10 [0, 1, 2] example_gpu_4lane_validated
    exampleGpuLaneRegs exampleGpuLaneRegs_init

/--
**End-to-End 4-Lane GPU Race-Freedom & Permutation Determinism Theorem (`example_gpu_4lane_race_free`)**:
For **EVERY** permutation `sched` of `[0, 1, 2, 3]` and **EVERY** initial global/shared memory,
concurrent execution produces the **EXACT SAME deterministic global memory and lane registers**
as sequential lane order `[0, 1, 2, 3]`!
-/
theorem example_gpu_4lane_race_free :
    ∀ (mem0 sh0 : ByteMem) (sched : List Nat),
      sched.Perm [0, 1, 2, 3] →
      let grid0 : GpuGrid := ⟨exampleGpuSpec, exampleGpuLaneRegs, mem0, sh0⟩
      execGpuGridSchedule grid0 exampleGpuKernel sched =
      execGpuGridSequential grid0 exampleGpuKernel := by
  intro mem0 sh0 sched hperm
  exact validateGpuLowering_race_free exampleGpuSpec exampleGpuAir exampleGpuKernel
    exampleGpuRegMap 0 1 2 10 [0, 1, 2] example_gpu_4lane_validated
    ⟨exampleGpuSpec, exampleGpuLaneRegs, mem0, sh0⟩ rfl exampleGpuLaneRegs_init
    sched hperm

/-- Concrete 4-lane initial input memory (`in[0]=10, in[1]=20, in[2]=150, in[3]=5`). -/
def exampleGpuInputMem : ByteMem :=
  let m0 : ByteMem := fun _ => 0#8
  let m1 := store64 m0 0x0000#64 10#64
  let m2 := store64 m1 0x0008#64 20#64
  let m3 := store64 m2 0x0010#64 150#64
  store64 m3 0x0018#64 5#64

/--
**Concrete 4-Lane Deterministic Output Verification (by `decide`)**:
Running `exampleGpuKernel` under scrambled schedule `[3, 1, 0, 2]` on `[10, 20, 150, 5]` writes:
- Lane 0 (`10 < 100`): `(10 + 0) * 4 = 40` at `0x1000`
- Lane 1 (`20 < 100`): `(20 + 1) * 4 = 84` at `0x1010`
- Lane 2 (`150 ≥ 100`): `150 + 2 = 152` at `0x1020`
- Lane 3 (`5 < 100`): `(5 + 3) * 4 = 32` at `0x1030`
matching sequential `[0, 1, 2, 3]` bit-for-bit!
-/
theorem example_gpu_4lane_concrete_output :
    let grid0 : GpuGrid := ⟨exampleGpuSpec, exampleGpuLaneRegs, exampleGpuInputMem, fun _ => 0#8⟩
    let gScrambled := execGpuGridSchedule grid0 exampleGpuKernel [3, 1, 0, 2]
    let gSeq := execGpuGridSequential grid0 exampleGpuKernel
    load64 gScrambled.globalMem 0x1000#64 = 40#64 ∧
    load64 gScrambled.globalMem 0x1010#64 = 84#64 ∧
    load64 gScrambled.globalMem 0x1020#64 = 152#64 ∧
    load64 gScrambled.globalMem 0x1030#64 = 32#64 ∧
    load64 gScrambled.globalMem 0x1000#64 = load64 gSeq.globalMem 0x1000#64 ∧
    load64 gScrambled.globalMem 0x1010#64 = load64 gSeq.globalMem 0x1010#64 ∧
    load64 gScrambled.globalMem 0x1020#64 = load64 gSeq.globalMem 0x1020#64 ∧
    load64 gScrambled.globalMem 0x1030#64 = load64 gSeq.globalMem 0x1030#64 := by decide

end BlazeSemantics.WasmGpu

