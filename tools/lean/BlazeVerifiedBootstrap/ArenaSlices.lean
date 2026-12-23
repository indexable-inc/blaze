import BlazeAarch64.Armv8Isa
import BlazeAarch64.BinaryVerifier
import BlazeSemantics.AArch64
import BlazeVerifiedBootstrap.MiniBlaze
import BlazeVerifiedBootstrap.RefCompiler
import BlazeVerifiedBootstrap.QttErasure
import BlazeVerifiedBootstrap.MultiFunc

/-!
# BlazeVerifiedBootstrap.ArenaSlices — Formally Verified Bump Arena (`using alloc`) & Bounds-Checked Slices

Extends `MiniBlaze`, `QttErasure`, `RefCompiler`, and `MultiFunc` (zero duplicate ISA or memory
models) with Blaze's core `using alloc` bump-arena memory management and `Qty.zero`-erased
bounds-check elimination (BCE):

1. **Deterministic Bump-Arena Allocator (`BumpArena`, `alloc_bump`, `alloc_bump_aligned`)**:
   - `BumpArena { base, cursor, limit }` models an O(1) monotonic bump allocator inside a bounded
     linear-memory slice.
   - `bump_alloc_preserves_wf`: allocation preserves `base ≤ cursor ≤ limit`.
   - `bump_alloc_within_bounds`: every successful allocation `s` lies strictly inside `[base, limit)`.
   - `bump_alloc_disjoint`: consecutive allocations never overlap (`s1.ptr + s1.len ≤ s2.ptr`).
   - `bump_alloc_chain_disjoint`: ANY two allocations along an arbitrary allocation chain are
     pairwise disjoint.
   - `bump_alloc_aligned_within_bounds` & `bump_alloc_aligned_disjoint`: 8-byte / arbitrary-alignment
     bump allocations preserve alignment, bounds, and disjointness.
   - `bump_alloc_in_sfi_slice`: when `a.limit ≤ 2^k` and `ValidSlice cfg k`, every byte offset inside
     an allocated `Slice` maps without wraparound under `sliceAddr cfg` (`x26 + (off &&& x25) = x26 + off`).
2. **Bounds-Checked Slices & `Qty.zero`-Erased BCE (`Slice`, `slice_bounds_safe`)**:
   - `Slice { ptr, len }` models a contiguous byte/word slice `[ptr, ptr + len)` in linear memory.
   - `ErasedBoundProof` wraps an index-in-bounds proof `i < s.len` at `Qty.zero` multiplicity.
   - `slice_bounds_safe`: with a `Qty.zero`-erased proof `i < s.len`, bounds check elimination
     (`bce`) is 100% sound (checked load == unchecked load, zero trap, strict memory containment in
     `[base, limit)` and SFI slice `[cfg.base, cfg.base + 2^k)`).
   - `qtt_bce_eraseGhost_preserves_semantics` & `qtt_bce_zero_proof_overhead`: connects `Qty.zero`
     ghost bounds assertions directly to `QttErasure.eraseGhost` and `RefCompiler.compileToWords`
     (0 emitted AArch64 instructions for the proof, strict SFI safety).
3. **Executable `MultiFunc` Bump Allocator (`fnBumpAlloc`)**:
   - Real `MultiFunc.MFunc` implementing `using alloc` over a 3-word arena header
     `[base, cursor, limit]` in linear memory, proved to refine `alloc_bump`!

Core Lean 4 only — zero `sorry`, zero custom axioms.
-/

namespace BlazeVerifiedBootstrap.ArenaSlices

open BlazeAarch64
open BlazeSemantics
open BlazeSemantics.AArch64 hiding Reg Cond Mem decode
open BlazeVerifiedBootstrap.MiniBlaze
open BlazeVerifiedBootstrap.RefCompiler
open BlazeVerifiedBootstrap.QttErasure
open BlazeVerifiedBootstrap.MultiFunc

/-! ### Section 1: Deterministic Bump-Arena State & Slices -/

/-- Deterministic bump-arena allocator state (`using alloc`) over a bounded byte range `[base, limit)`. -/
structure BumpArena where
  base   : Nat
  cursor : Nat
  limit  : Nat
  deriving DecidableEq, Repr

/-- Contiguous slice `[ptr, ptr + len)` inside linear memory. -/
structure Slice where
  ptr : Nat
  len : Nat
  deriving DecidableEq, Repr

/-- Well-formedness invariant for a `BumpArena`: `base ≤ cursor ≤ limit`. -/
def BumpArena.WellFormed (a : BumpArena) : Prop :=
  a.base ≤ a.cursor ∧ a.cursor ≤ a.limit

/-- Initialize an empty bump arena covering `[base, limit)`. -/
def BumpArena.init (base limit : Nat) : BumpArena :=
  ⟨base, base, limit⟩

theorem BumpArena.init_wf (base limit : Nat) (h : base ≤ limit) :
    (BumpArena.init base limit).WellFormed :=
  ⟨Nat.le_refl base, h⟩

/-- Round `n` up to the nearest multiple of `align` (identity when `align = 0`). -/
def alignUp (n align : Nat) : Nat :=
  if align = 0 then n else ((n + align - 1) / align) * align

theorem le_alignUp (n align : Nat) : n ≤ alignUp n align := by
  unfold alignUp
  split
  · exact Nat.le_refl n
  · rename_i hne
    have hpos : 0 < align := Nat.pos_of_ne_zero hne
    have hmod := Nat.mod_lt (n + align - 1) hpos
    have hdiv := Nat.div_add_mod (n + align - 1) align
    have hmul : align * ((n + align - 1) / align) = ((n + align - 1) / align) * align :=
      Nat.mul_comm _ _
    omega

theorem alignUp_dvd (n align : Nat) (hpos : 0 < align) : align ∣ alignUp n align := by
  unfold alignUp
  have hne : align ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  exact ⟨(n + align - 1) / align, Nat.mul_comm _ _⟩

/-- Byte-interval membership predicate: `addr ∈ [s.ptr, s.ptr + s.len)`. -/
def Slice.contains (s : Slice) (addr : Nat) : Prop :=
  s.ptr ≤ addr ∧ addr < s.ptr + s.len

/-- Exact byte-level disjointness of two slices: no byte address lies in both `s1` and `s2`. -/
def Slice.Disjoint (s1 s2 : Slice) : Prop :=
  ∀ addr : Nat, ¬ (s1.contains addr ∧ s2.contains addr)

theorem Slice.disjoint_of_le (s1 s2 : Slice) (h : s1.ptr + s1.len ≤ s2.ptr) :
    Slice.Disjoint s1 s2 := by
  intro addr ⟨h1, h2⟩
  unfold Slice.contains at h1 h2
  omega

theorem Slice.disjoint_symm {s1 s2 : Slice} (h : Slice.Disjoint s1 s2) :
    Slice.Disjoint s2 s1 := by
  intro addr ⟨h2, h1⟩
  exact h addr ⟨h1, h2⟩

/--
Deterministic O(1) bump-arena allocation (`alloc_bump`):
allocates a contiguous `Slice` of `size` bytes at `a.cursor` if `a.cursor + size ≤ a.limit`,
advancing `cursor` monotonically to `a.cursor + size`. Returns `none` on OOM.
-/
def alloc_bump (a : BumpArena) (size : Nat) : Option (Slice × BumpArena) :=
  if a.cursor + size ≤ a.limit then
    some (⟨a.cursor, size⟩, { a with cursor := a.cursor + size })
  else
    none

/-- Aligned O(1) bump-arena allocation (`alloc_bump_aligned`) rounding `cursor` up to `align`. -/
def alloc_bump_aligned (a : BumpArena) (size align : Nat) : Option (Slice × BumpArena) :=
  let aligned := alignUp a.cursor align
  if aligned + size ≤ a.limit then
    some (⟨aligned, size⟩, { a with cursor := aligned + size })
  else
    none

/-! ### Section 2: Bump-Arena Safety, Bounds, Monotonicity & Disjointness Proofs -/

/-- `alloc_bump` preserves arena well-formedness (`base ≤ cursor ≤ limit`). -/
theorem bump_alloc_preserves_wf {a a' : BumpArena} {size : Nat} {s : Slice}
    (hwf : a.WellFormed) (halloc : alloc_bump a size = some (s, a')) :
    a'.WellFormed := by
  unfold alloc_bump at halloc
  split at halloc
  · rename_i hle
    cases halloc
    exact ⟨by dsimp only; have := hwf.1; omega, hle⟩
  · cases halloc

/-- `alloc_bump` preserves `base` and `limit` and advances `cursor` monotonically. -/
theorem bump_alloc_monotone {a a' : BumpArena} {size : Nat} {s : Slice}
    (halloc : alloc_bump a size = some (s, a')) :
    a'.base = a.base ∧ a'.limit = a.limit ∧
    s.ptr = a.cursor ∧ s.len = size ∧
    a.cursor ≤ a'.cursor ∧ s.ptr + s.len = a'.cursor := by
  unfold alloc_bump at halloc
  split at halloc
  · cases halloc
    exact ⟨rfl, rfl, rfl, rfl, by dsimp only; omega, rfl⟩
  · cases halloc

/--
**Master Theorem 1 (`bump_alloc_within_bounds`)**:
Every successful `alloc_bump` produces a `Slice` strictly contained inside `[a.base, a.limit)`:
`a.base ≤ s.ptr`, `s.ptr + s.len ≤ a.limit`, and every byte `addr ∈ [s.ptr, s.ptr + s.len)`
satisfies `a.base ≤ addr < a.limit`.
-/
theorem bump_alloc_within_bounds {a a' : BumpArena} {size : Nat} {s : Slice}
    (hwf : a.WellFormed) (halloc : alloc_bump a size = some (s, a')) :
    a.base ≤ s.ptr ∧ s.ptr + s.len ≤ a.limit ∧
    (∀ addr : Nat, s.contains addr → a.base ≤ addr ∧ addr < a.limit) := by
  unfold alloc_bump at halloc
  split at halloc
  · rename_i hle
    cases halloc
    refine ⟨hwf.1, hle, ?_⟩
    intro addr haddr
    unfold Slice.contains at haddr
    dsimp only at haddr
    exact ⟨by have := hwf.1; omega, by omega⟩
  · cases halloc

/--
**Master Theorem 2 (`bump_alloc_disjoint`)**:
Any two consecutive bump-arena allocations `s1` and `s2` are strictly non-overlapping:
`s1.ptr + s1.len ≤ s2.ptr` and `Slice.Disjoint s1 s2`!
-/
theorem bump_alloc_disjoint {a0 a1 a2 : BumpArena} {n1 n2 : Nat} {s1 s2 : Slice}
    (h1 : alloc_bump a0 n1 = some (s1, a1))
    (h2 : alloc_bump a1 n2 = some (s2, a2)) :
    s1.ptr + s1.len ≤ s2.ptr ∧ Slice.Disjoint s1 s2 := by
  rcases bump_alloc_monotone h1 with ⟨_, _, _, _, _, hend1⟩
  rcases bump_alloc_monotone h2 with ⟨_, _, hptr2, _, _, _⟩
  have hle : s1.ptr + s1.len ≤ s2.ptr := by omega
  exact ⟨hle, Slice.disjoint_of_le s1 s2 hle⟩

/-- Multi-step bump-arena allocation sequence predicate (`AllocChain a0 aN`). -/
inductive AllocChain : BumpArena → BumpArena → Prop where
  | refl (a : BumpArena) : AllocChain a a
  | step {a0 a1 a2 : BumpArena} {n : Nat} {s : Slice} :
      alloc_bump a0 n = some (s, a1) →
      AllocChain a1 a2 →
      AllocChain a0 a2

theorem allocChain_cursor_le {a0 aN : BumpArena} (hc : AllocChain a0 aN) :
    a0.cursor ≤ aN.cursor ∧ aN.base = a0.base ∧ aN.limit = a0.limit := by
  induction hc with
  | refl a => exact ⟨Nat.le_refl _, rfl, rfl⟩
  | step hstep _ ih =>
    rcases bump_alloc_monotone hstep with ⟨hb, hl, _, _, hcur, _⟩
    exact ⟨Nat.le_trans hcur ih.1, ih.2.1.trans hb, ih.2.2.trans hl⟩

/-- Any two allocations separated by an arbitrary `AllocChain` are strictly disjoint! -/
theorem bump_alloc_chain_disjoint {a0 a1 a2 a3 : BumpArena} {n1 n2 : Nat} {s1 s2 : Slice}
    (h1 : alloc_bump a0 n1 = some (s1, a1))
    (hchain : AllocChain a1 a2)
    (h2 : alloc_bump a2 n2 = some (s2, a3)) :
    s1.ptr + s1.len ≤ s2.ptr ∧ Slice.Disjoint s1 s2 := by
  rcases bump_alloc_monotone h1 with ⟨_, _, _, _, _, hend1⟩
  rcases allocChain_cursor_le hchain with ⟨hcur, _, _⟩
  rcases bump_alloc_monotone h2 with ⟨_, _, hptr2, _, _, _⟩
  have hle : s1.ptr + s1.len ≤ s2.ptr := by omega
  exact ⟨hle, Slice.disjoint_of_le s1 s2 hle⟩

/-- Aligned bump allocations stay within `[base, limit)` and satisfy `align ∣ s.ptr`. -/
theorem bump_alloc_aligned_within_bounds {a a' : BumpArena} {size align : Nat} {s : Slice}
    (hwf : a.WellFormed) (halign : 0 < align)
    (halloc : alloc_bump_aligned a size align = some (s, a')) :
    a.base ≤ s.ptr ∧ s.ptr + s.len ≤ a.limit ∧ align ∣ s.ptr ∧ a'.WellFormed := by
  unfold alloc_bump_aligned at halloc
  dsimp only at halloc
  split at halloc
  · rename_i hle
    cases halloc
    have hge : a.cursor ≤ alignUp a.cursor align := le_alignUp a.cursor align
    have hdvd : align ∣ alignUp a.cursor align := alignUp_dvd a.cursor align halign
    exact ⟨Nat.le_trans hwf.1 hge, hle, hdvd, ⟨by dsimp only; have := hwf.1; omega, hle⟩⟩
  · cases halloc

/-- Consecutive aligned bump allocations are strictly disjoint. -/
theorem bump_alloc_aligned_disjoint {a0 a1 a2 : BumpArena} {n1 n2 al1 al2 : Nat} {s1 s2 : Slice}
    (h1 : alloc_bump_aligned a0 n1 al1 = some (s1, a1))
    (h2 : alloc_bump_aligned a1 n2 al2 = some (s2, a2)) :
    s1.ptr + s1.len ≤ s2.ptr ∧ Slice.Disjoint s1 s2 := by
  unfold alloc_bump_aligned at h1 h2
  dsimp only at h1 h2
  split at h1
  · cases h1
    split at h2
    · cases h2
      have hge := le_alignUp (alignUp a0.cursor al1 + n1) al2
      exact ⟨hge, Slice.disjoint_of_le _ _ hge⟩
    · cases h2
  · cases h1

/--
When `a.limit ≤ 2^k` and `ValidSlice cfg k`, every offset `off < a.limit` inside a bump-allocated
slice maps **without wraparound** through `MiniBlaze.sliceAddr cfg`:
`sliceAddr cfg (BitVec.ofNat 64 off) = cfg.base + BitVec.ofNat 64 off`, and lies strictly inside
`[cfg.base, cfg.base + 2^k)`!
-/
theorem bump_alloc_in_sfi_slice {cfg : SliceConfig} {k : Nat} (hvs : ValidSlice cfg k)
    {a a' : BumpArena} {size : Nat} {s : Slice}
    (hwf : a.WellFormed) (hlim : a.limit ≤ 2 ^ k)
    (halloc : alloc_bump a size = some (s, a'))
    {addr : Nat} (haddr : s.contains addr) :
    addr < 2 ^ k ∧
    sliceAddr cfg (BitVec.ofNat 64 addr) = cfg.base + BitVec.ofNat 64 addr ∧
    cfg.base.toNat ≤ (sliceAddr cfg (BitVec.ofNat 64 addr)).toNat ∧
    (sliceAddr cfg (BitVec.ofNat 64 addr)).toNat < cfg.base.toNat + 2 ^ k := by
  rcases bump_alloc_within_bounds hwf halloc with ⟨_, _, hcontains⟩
  have hlt_lim : addr < a.limit := (hcontains addr haddr).2
  have hlt_pow : addr < 2 ^ k := Nat.lt_of_lt_of_le hlt_lim hlim
  have hk64 : k < 64 := hvs.1
  have h2k_le : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  have haddr64 : addr < 2 ^ 64 := Nat.lt_of_lt_of_le hlt_pow h2k_le
  have hmask_eq : (BitVec.ofNat 64 addr) &&& cfg.mask = BitVec.ofNat 64 addr := by
    rw [hvs.2.1]
    apply BitVec.eq_of_toNat_eq
    have h1 : (((1#64 : BitVec 64) <<< k) - 1#64).toNat = 2 ^ k - 1 := by
      have hshl : ((1#64 : BitVec 64) <<< k).toNat = 2 ^ k := by
        rw [BitVec.toNat_shiftLeft]
        simp only [BitVec.toNat_ofNat]
        have h1lt : 1 % 2 ^ 64 = 1 := by decide
        rw [h1lt, Nat.one_shiftLeft]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk64)
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [BitVec.toNat_sub, hshl]
      simp only [BitVec.toNat_ofNat]
      have hlt64 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk64
      have hmod1 : 1 % 2 ^ 64 = 1 := by decide
      rw [hmod1]
      have : (2 ^ 64 - 1 + 2 ^ k) % 2 ^ 64 = 2 ^ k - 1 := by
        have hsum : 2 ^ 64 - 1 + 2 ^ k = 2 ^ 64 + (2 ^ k - 1) := by omega
        rw [hsum, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      exact this
    rw [BitVec.toNat_and, h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr64]
    exact Nat.and_two_pow_sub_one_eq_mod addr k |>.trans (Nat.mod_eq_of_lt hlt_pow)
  have hslice_eq : sliceAddr cfg (BitVec.ofNat 64 addr) = cfg.base + BitVec.ofNat 64 addr := by
    unfold sliceAddr
    rw [hmask_eq]
  have hbounds := sliceAddr_in_bounds cfg (BitVec.ofNat 64 addr) k hvs.1 hvs.2.1 (by have := hvs.2.2; omega)
  exact ⟨hlt_pow, hslice_eq, hbounds.1, hbounds.2⟩

/-! ### Section 3: Bounds-Checked Slices & `Qty.zero`-Erased BCE (`slice_bounds_safe`) -/

/-- Bounds-checked byte load from slice `s` at index `i` relative to `base`. -/
def Slice.checkedLoadByte (mem : BlazeAarch64.Mem) (base : BitVec 64)
    (s : Slice) (i : Nat) : Option (BitVec 8) :=
  if i < s.len then
    some (mem (base + BitVec.ofNat 64 (s.ptr + i)))
  else
    none

/-- Unchecked (BCE-optimized) byte load from slice `s` at index `i` relative to `base`. -/
def Slice.uncheckedLoadByte (mem : BlazeAarch64.Mem) (base : BitVec 64)
    (s : Slice) (i : Nat) : BitVec 8 :=
  mem (base + BitVec.ofNat 64 (s.ptr + i))

/-- Bounds-checked 64-bit word load from slice `s` at word index `i` (`8 * (i + 1) ≤ s.len`). -/
def Slice.checkedLoad64 (mem : BlazeAarch64.Mem) (base : BitVec 64)
    (s : Slice) (i : Nat) : Option (BitVec 64) :=
  if 8 * (i + 1) ≤ s.len then
    some (BlazeAarch64.load64 mem (base + BitVec.ofNat 64 (s.ptr + 8 * i)))
  else
    none

/-- Unchecked (BCE-optimized) 64-bit word load from slice `s` at word index `i`. -/
def Slice.uncheckedLoad64 (mem : BlazeAarch64.Mem) (base : BitVec 64)
    (s : Slice) (i : Nat) : BitVec 64 :=
  BlazeAarch64.load64 mem (base + BitVec.ofNat 64 (s.ptr + 8 * i))

/--
An erased quantitative proof token carrying a compile-time bounds proof `i < s.len` at exact
multiplicity `Qty.zero` (0 runtime bits, 0 emitted AArch64 instructions after `eraseGhost`).
-/
structure ErasedBoundProof (s : Slice) (i : Nat) where
  qty    : Qty
  isZero : qty = .zero
  bound  : i < s.len

/-- BCE (bounds-check-eliminated) load taking a `Qty.zero` erased proof token. -/
def Slice.bceLoadByte (mem : BlazeAarch64.Mem) (base : BitVec 64)
    (s : Slice) (i : Nat) (_pf : ErasedBoundProof s i) : BitVec 8 :=
  s.uncheckedLoadByte mem base i

/--
**Master Theorem 3 (`slice_bounds_safe`)**:
Given a bump-allocated slice `s` from a well-formed arena `a` (within SFI slice `cfg` of size `2^k`)
and a `Qty.zero`-erased bounds proof `pf : ErasedBoundProof s i` (`pf.qty = .zero` and `i < s.len`):
1. **BCE Soundness**: `s.checkedLoadByte mem cfg.base i = some (s.bceLoadByte mem cfg.base i pf)`
   (eliminating the runtime bounds check NEVER traps and returns the exact same byte!).
2. **Arena Containment**: byte address `s.ptr + i` lies strictly in `[a.base, a.limit)`.
3. **SFI Slice Exactness**: `sliceAddr cfg (BitVec.ofNat 64 (s.ptr + i)) = cfg.base + BitVec.ofNat 64 (s.ptr + i)`
   and lies strictly inside `[cfg.base, cfg.base + 2^k)`.
-/
theorem slice_bounds_safe
    {cfg : SliceConfig} {k : Nat} (hvs : ValidSlice cfg k)
    {a a' : BumpArena} {size : Nat} {s : Slice}
    (hwf : a.WellFormed) (hlim : a.limit ≤ 2 ^ k)
    (halloc : alloc_bump a size = some (s, a'))
    (mem : BlazeAarch64.Mem) (i : Nat) (pf : ErasedBoundProof s i) :
    pf.qty = .zero ∧
    s.checkedLoadByte mem cfg.base i = some (s.bceLoadByte mem cfg.base i pf) ∧
    (a.base ≤ s.ptr + i ∧ s.ptr + i < a.limit) ∧
    sliceAddr cfg (BitVec.ofNat 64 (s.ptr + i)) = cfg.base + BitVec.ofNat 64 (s.ptr + i) ∧
    (cfg.base.toNat ≤ (sliceAddr cfg (BitVec.ofNat 64 (s.ptr + i))).toNat ∧
     (sliceAddr cfg (BitVec.ofNat 64 (s.ptr + i))).toNat < cfg.base.toNat + 2 ^ k) := by
  have hcontains : s.contains (s.ptr + i) := ⟨by omega, by have := pf.bound; omega⟩
  have hcheck : s.checkedLoadByte mem cfg.base i = some (s.bceLoadByte mem cfg.base i pf) := by
    unfold Slice.checkedLoadByte Slice.bceLoadByte Slice.uncheckedLoadByte
    simp [pf.bound]
  rcases bump_alloc_within_bounds hwf halloc with ⟨_, _, hwb⟩
  rcases bump_alloc_in_sfi_slice hvs hwf hlim halloc hcontains with ⟨_, haddr_eq, hb1, hb2⟩
  exact ⟨pf.isZero, hcheck, hwb (s.ptr + i) hcontains, haddr_eq, hb1, hb2⟩

/-- 64-bit word BCE soundness: when `8 * (i + 1) ≤ s.len`, all 8 bytes of word `i` lie strictly
inside `[a.base, a.limit)` and checked 64-bit load equals unchecked 64-bit load. -/
theorem slice_word64_bounds_safe
    {a a' : BumpArena} {size : Nat} {s : Slice}
    (hwf : a.WellFormed) (halloc : alloc_bump a size = some (s, a'))
    (mem : BlazeAarch64.Mem) (base : BitVec 64) (i : Nat)
    (hi : 8 * (i + 1) ≤ s.len) :
    s.checkedLoad64 mem base i = some (s.uncheckedLoad64 mem base i) ∧
    (∀ b : Nat, b < 8 → a.base ≤ s.ptr + 8 * i + b ∧ s.ptr + 8 * i + b < a.limit) := by
  have hcheck : s.checkedLoad64 mem base i = some (s.uncheckedLoad64 mem base i) := by
    unfold Slice.checkedLoad64 Slice.uncheckedLoad64
    simp [hi]
  rcases bump_alloc_within_bounds hwf halloc with ⟨_, _, hwb⟩
  refine ⟨hcheck, ?_⟩
  intro b hb
  exact hwb (s.ptr + 8 * i + b) ⟨by omega, by omega⟩

/-! ### Section 4: `QttStmt`-Level BCE with `Qty.zero` Proof Erasure & Zero Instructions -/

/--
Runtime bounds-checked 64-bit slice read in `QttStmt`:
if `idx < len`, stores `load64(ptr + idx * 8)` into `dst`, else stores sentinel `0`.
-/
def checkedSliceLoadQtt (dst : VarId) (ptrExpr lenExpr idxExpr : Expr) : QttStmt :=
  .ifElse (.binary .ult idxExpr lenExpr)
    (.letBind dst .many (.load64 (.binary .add ptrExpr (.binary .mul idxExpr (.const 8#64)))))
    (.letBind dst .many (.const 0#64))

/--
BCE-optimized 64-bit slice read in `QttStmt`:
replaces the runtime branch with a `Qty.zero` ghost assertion `ghostAssert (idx < len)` followed
directly by the unchecked `load64(ptr + idx * 8)`!
-/
def bceSliceLoadQtt (dst : VarId) (ptrExpr lenExpr idxExpr : Expr) : QttStmt :=
  .seq
    (.ghostAssert (.binary .ult idxExpr lenExpr))
    (.letBind dst .many (.load64 (.binary .add ptrExpr (.binary .mul idxExpr (.const 8#64)))))

/--
**`QttStmt` BCE Soundness Theorem (`qtt_bce_preserves_semantics`)**:
When `idx < len` holds in state `st` (64-bit unsigned comparison), the erased `bceSliceLoadQtt`
produces the **EXACT SAME** `MiniBlaze` execution state as the erased `checkedSliceLoadQtt`,
while emitting **0 AArch64 instructions** for the `Qty.zero` ghost proof!
-/
theorem qtt_bce_preserves_semantics
    (cfg : SliceConfig) (fuel : Nat) (st : ExecState)
    (dst : VarId) (ptrExpr lenExpr idxExpr : Expr)
    (hfuel : 2 ≤ fuel)
    (hbound : (evalExpr cfg st idxExpr).ult (evalExpr cfg st lenExpr) = true) :
    evalStmt cfg fuel st (eraseGhost (bceSliceLoadQtt dst ptrExpr lenExpr idxExpr)) =
    evalStmt cfg fuel st (eraseGhost (checkedSliceLoadQtt dst ptrExpr lenExpr idxExpr)) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
  simp only [bceSliceLoadQtt, checkedSliceLoadQtt, eraseGhost, evalStmt, evalExpr, evalBinOp, hbound]
  rfl

/-- The `Qty.zero` bounds proof inside `bceSliceLoadQtt` compiles to literally 0 AArch64 instructions! -/
theorem qtt_bce_proof_zero_instructions (lenExpr idxExpr : Expr) :
    compileStmt (eraseGhost (.ghostAssert (.binary .ult idxExpr lenExpr))) = some [] :=
  eraseGhost_zero_instructions (.ghostAssert (.binary .ult idxExpr lenExpr)) (by trivial)

/--
Concrete `QttProg` using `bceSliceLoadQtt` (`Qty.zero` erased bounds proof `v2 < v1`) to load
`slice[idx]` with zero runtime branch instructions, compiling to strict-SFI AArch64 words!
Parameters: `v0 = slice.ptr` (`ω`), `v1 = slice.len` (`ω`), `v2 = idx` (`ω`).
-/
def qttBceSliceProg : QttProg where
  entry :=
    { name := "bce_slice_load64"
      paramQtys := [.many, .many, .many]
      numLocals := 4
      body := bceSliceLoadQtt 3 (.var 0) (.var 1) (.var 2)
      retExpr := .var 3 }

def qttBceSliceWords : List (BitVec 32) :=
  (compileToWords (eraseGhostProg qttBceSliceProg)).getD []

theorem qttBceSliceProg_compiles :
    compileToWords (eraseGhostProg qttBceSliceProg) = some qttBceSliceWords := by
  decide

theorem qttBceSliceProg_sfi_verified :
    verifyAarch64Blob qttBceSliceWords .strict = true :=
  compileToWords_sfi_safe _ qttBceSliceWords qttBceSliceProg_compiles

/-! ### Section 5: Executable `MultiFunc` `using alloc` Bump Allocator (`fnBumpAlloc`) -/

/--
Executable `MultiFunc` bump-allocator function `bump_alloc(arenaPtr, size)`:
Reads a 3-word arena header `[base, cursor, limit]` from linear memory at `arenaPtr`:
- `mem[arenaPtr + 0]  = base`
- `mem[arenaPtr + 8]  = cursor`
- `mem[arenaPtr + 16] = limit`

If `cursor + size ≤ limit` (checked via `lnot(limit < cursor + size)`), bumps `cursor` in place
and returns the old `cursor`; otherwise returns `0` (OOM).
Uses 2 parameters (`v0 = arenaPtr`, `v1 = size`) and 4 locals (`v0..v3`).
-/
def fnBumpAlloc : MFunc where
  name := "bump_alloc"
  numParams := 2
  numLocals := 4
  body :=
    .seq (.letBind 2 (.load64 (.binary .add (.var 0) (.const 8#64))))
    (.seq (.letBind 3 (.load64 (.binary .add (.var 0) (.const 16#64))))
      (.ifElse (.unary .lnot (.binary .ult (.var 3) (.binary .add (.var 2) (.var 1))))
        (.store64 (.binary .add (.var 0) (.const 8#64)) (.binary .add (.var 2) (.var 1)))
        (.assign 2 (.const 0#64))))
  retExpr := .var 2

/-- Store a `BumpArena` header `[base, cursor, limit]` into linear memory at offset `arenaPtr`. -/
def storeArenaHeader (cfg : SliceConfig) (mem : BlazeAarch64.Mem)
    (arenaPtr : Nat) (a : BumpArena) : BlazeAarch64.Mem :=
  let m0 := BlazeAarch64.store64 mem (sliceAddr cfg (BitVec.ofNat 64 arenaPtr)) (BitVec.ofNat 64 a.base)
  let m1 := BlazeAarch64.store64 m0 (sliceAddr cfg (BitVec.ofNat 64 (arenaPtr + 8))) (BitVec.ofNat 64 a.cursor)
  BlazeAarch64.store64 m1 (sliceAddr cfg (BitVec.ofNat 64 (arenaPtr + 16))) (BitVec.ofNat 64 a.limit)

/-- Standalone `MProgram` wrapping `fnBumpAlloc` for direct compilation & verification. -/
def progBumpAlloc : MProgram where
  funcs := [fnBumpAlloc]
  entryId := 0

def bumpAllocCompiled : CompiledMultiFunc :=
  (compileMultiFunc progBumpAlloc).getD ⟨[], [], [], 0⟩

theorem progBumpAlloc_compiles :
    compileMultiFunc progBumpAlloc = some bumpAllocCompiled := by decide

/-- Concrete witness: allocating 64 bytes from `BumpArena(0x100, 0x100, 0x400)` returns `0x100`
and bumps cursor in memory to `0x140`, matching `alloc_bump`! -/
theorem fnBumpAlloc_witness_ok :
    let a0 : BumpArena := ⟨0x100, 0x100, 0x400⟩
    let mem0 := storeArenaHeader demoSlice zeroMem 0x40 a0
    (evalMProg demoSlice 10 mem0 [0x40#64, 64#64] progBumpAlloc).map
      (fun (ptr, mem1) => (ptr, BlazeAarch64.load64 mem1 (sliceAddr demoSlice (0x40#64 + 8#64)))) =
    (alloc_bump a0 64).map
      (fun (sl, a1) => (BitVec.ofNat 64 sl.ptr, BitVec.ofNat 64 a1.cursor)) := by
  decide

/--
**Universal Refinement Theorem (`fnBumpAlloc_refines_alloc_bump`)**:
For EVERY `cfg`, `mem`, `arenaPtr`, `a`, and `size` (without 64-bit wraparound):
when the arena header `[cursor, limit]` sits at `arenaPtr + 8` and `arenaPtr + 16` in `mem` and
`alloc_bump a size = some (s, a')`, executing `progBumpAlloc` returns `some (s.ptr, mem')` where
`mem'` updates ONLY the arena cursor slot to `a'.cursor`!
-/
theorem fnBumpAlloc_refines_alloc_bump
    (cfg : SliceConfig) (mem : BlazeAarch64.Mem) (arenaPtr : BitVec 64)
    (a a' : BumpArena) (size : Nat) (s : Slice)
    (hcur : BlazeAarch64.load64 mem (sliceAddr cfg (arenaPtr + 8#64)) = BitVec.ofNat 64 a.cursor)
    (hlim : BlazeAarch64.load64 mem (sliceAddr cfg (arenaPtr + 16#64)) = BitVec.ofNat 64 a.limit)
    (hsum64 : a.cursor + size < 2 ^ 64)
    (hlim64 : a.limit < 2 ^ 64)
    (halloc : alloc_bump a size = some (s, a')) :
    evalMProg cfg 10 mem [arenaPtr, BitVec.ofNat 64 size] progBumpAlloc =
      some (BitVec.ofNat 64 s.ptr,
            BlazeAarch64.store64 mem (sliceAddr cfg (arenaPtr + 8#64)) (BitVec.ofNat 64 a'.cursor)) := by
  unfold alloc_bump at halloc
  split at halloc
  · rename_i hle
    cases halloc
    have hadd : BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 size = BitVec.ofNat 64 (a.cursor + size) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.cursor < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : size < 2 ^ 64),
          Nat.mod_eq_of_lt hsum64]
    have hult : (BitVec.ofNat 64 a.limit).ult (BitVec.ofNat 64 (a.cursor + size)) = false := by
      rw [BitVec.ult_eq_decide]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlim64, Nat.mod_eq_of_lt hsum64,
        decide_eq_false_iff_not]
      omega
    simp only [evalMProg, progBumpAlloc, fnBumpAlloc, List.getElem?_cons_zero,
      evalMStmt, evalMExpr, evalBinOp, evalUnOp, initialEnv, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Env.update, beq_self_eq_true, ↓reduceIte]
    simp only [show (0 == 2) = false by decide, show (0 == 3) = false by decide,
      show (1 == 2) = false by decide, show (1 == 3) = false by decide,
      show (2 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte,
      hcur, hlim, hadd, hult]
    rfl
  · cases halloc

/--
**Universal OOM Safety (`fnBumpAlloc_oom_preserves_mem`)**:
When `alloc_bump a size = none` (`a.limit < a.cursor + size`), executing `progBumpAlloc` returns
`0#64` and leaves linear memory `mem` 100% unmodified!
-/
theorem fnBumpAlloc_oom_preserves_mem
    (cfg : SliceConfig) (mem : BlazeAarch64.Mem) (arenaPtr : BitVec 64)
    (a : BumpArena) (size : Nat)
    (hcur : BlazeAarch64.load64 mem (sliceAddr cfg (arenaPtr + 8#64)) = BitVec.ofNat 64 a.cursor)
    (hlim : BlazeAarch64.load64 mem (sliceAddr cfg (arenaPtr + 16#64)) = BitVec.ofNat 64 a.limit)
    (hsum64 : a.cursor + size < 2 ^ 64)
    (hlim64 : a.limit < 2 ^ 64)
    (hoom : alloc_bump a size = none) :
    evalMProg cfg 10 mem [arenaPtr, BitVec.ofNat 64 size] progBumpAlloc = some (0#64, mem) := by
  unfold alloc_bump at hoom
  split at hoom
  · cases hoom
  · rename_i hgt
    have hadd : BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 size = BitVec.ofNat 64 (a.cursor + size) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : a.cursor < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : size < 2 ^ 64),
          Nat.mod_eq_of_lt hsum64]
    have hult : (BitVec.ofNat 64 a.limit).ult (BitVec.ofNat 64 (a.cursor + size)) = true := by
      rw [BitVec.ult_eq_decide]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlim64, Nat.mod_eq_of_lt hsum64,
        decide_eq_true_eq]
      omega
    simp only [evalMProg, progBumpAlloc, fnBumpAlloc, List.getElem?_cons_zero,
      evalMStmt, evalMExpr, evalBinOp, evalUnOp, initialEnv, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, Env.update, beq_self_eq_true, ↓reduceIte]
    simp only [show (0 == 2) = false by decide, show (0 == 3) = false by decide,
      show (1 == 2) = false by decide, show (1 == 3) = false by decide,
      show (2 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte,
      hcur, hlim, hadd, hult]
    rfl

end BlazeVerifiedBootstrap.ArenaSlices
