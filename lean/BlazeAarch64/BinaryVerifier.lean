import BlazeAarch64.Armv8Isa
import BlazeAarch64.Encode
import BlazeAarch64.SotaRefinement
import BlazeAarch64.BareMetalSafety

/-!
# VeriWasm-Style Verified Raw AArch64 Binary Checker (Zero-TCB)

This module removes the entire compiler (200K+ lines of front-end, LIR, register allocator,
and `blaze-emit`) from the trusted computing base (TCB) for bare-metal serverless isolation.

We define a small, total, executable Lean 4 binary verifier:
```lean
verifyAarch64Blob (words : List (BitVec 32)) (policy : VerifyPolicy) : Bool
```
that inspects **raw emitted 32-bit AArch64 machine words** directly through `decode`, and we
prove the **Master Zero-TCB Soundness Theorem (`verifyAarch64Blob_sound`)**:

If `verifyAarch64Blob words policy = true`, then **no matter how `words` were produced**
(even by a buggy or adversarial compiler):
1. **No forbidden instructions:** `words` contains zero `SVC` syscalls (`0xD400_0001`),
   zero `MRS` system-register/timer reads (e.g. `MRS Xt, CNTVCT_EL0` = `0xD53B_E040`),
   zero unknown opcodes, zero raw unguarded `BR`/`BLR`/`BL` indirect transfers, and zero
   non-`LR` `RET` ROP gadgets.
2. **Entry hardening:** Under `VerifyPolicy.slh` and `VerifyPolicy.strict`, entry word 0 is
   `BTI c` (`0xD503_245F`); under `VerifyPolicy.strict`, word 1 is `MSR SSBS, #0` (`0xD503_403F`).
3. **Memory confinement:** For every adversarial misprediction schedule, each traced address
   is inside the tenant slice, the bounded stack below entry SP, or the hostcall table.
   Every table load covers one complete eight-byte slot, and SP stays within the frame budget.
4. **Guaranteed Termination (Zero Infinite Loops):** Starting at entry with signed fuel
   `F₀ = (readGpr s0 X27).toInt.toNat`, architectural execution MUST halt (via `RET` to host,
   `BRK` trap, or exiting `words`) in at most `F₀ * (words.length + 2) + words.length + 2` steps!
-/

namespace BlazeAarch64

/-! ### Pinned Bare-Metal Serverless ABI Registers & Forbidden Word Predicates -/

/-- Pinned fuel counter register (`x27`). -/
def FUEL_REG : Reg := X27

/-- Pinned power-of-two aligned `TenantMemorySlice` base pointer (`x26`, read-only in tenant code). -/
def SLICE_BASE_REG : Reg := 26#5

/-- Pinned power-of-two bitmask `(1 <<< k) - 1` (`x25`, read-only in tenant code). -/
def SLICE_MASK_REG : Reg := 25#5

/-- Pinned tenant slice length `len` (`0 < len ≤ 2^k`) (`x24`, read-only in tenant code). -/
def SLICE_LEN_REG : Reg := 24#5

/-- Pinned read-only hostcall jump-table base pointer (`x23`, read-only in tenant code). -/
def HOSTCALL_TABLE_REG : Reg := 23#5

/-- Scratch register for verified hostcall trampoline dispatch (`x16` / IP0). -/
def HOSTCALL_SCRATCH_REG : Reg := 16#5

/-- Number of eight-byte entries provisioned by the launcher. -/
def HOSTCALL_TABLE_SLOTS : Nat := 64

/-- Verification hardening policy enforced on a raw AArch64 machine-code blob. -/
inductive VerifyPolicy where
  | basic   -- Forbidden-inst rejection + fuel-metered loops + slice isolation
  | slh     -- `basic` + mandatory `BTI c` entry landing pad
  | strict  -- `slh` + mandatory `MSR SSBS, #0` immediately after `BTI c`
  | uxtw4GiB -- Requires unscaled UXTW addressing, absent from this ISA subset
  | andMaskPht -- Only register offsets immediately masked with x25
  deriving DecidableEq, Repr

/-- Exact Armv8-A 32-bit opcode mask & match bits for `SVC #imm16` (`1101_0100_000_imm16_00001`). -/
def SVC_MASK : BitVec 32 := 0xFFE0001F#32
def SVC_BITS : BitVec 32 := 0xD4000001#32

/-- Exact Armv8-A 32-bit opcode mask & match bits for `MRS Xt, <sysreg>` (incl. `CNTVCT_EL0`). -/
def MRS_MASK : BitVec 32 := 0xFFF00000#32
def MRS_BITS : BitVec 32 := 0xD5300000#32

/-- `true` iff raw 32-bit word `w` is an Armv8-A `SVC #imm16` supervisor syscall instruction. -/
def isSvcWord (w : BitVec 32) : Bool :=
  (w &&& SVC_MASK) == SVC_BITS

/-- `true` iff raw 32-bit word `w` is an Armv8-A `MRS Xt, <sysreg>` instruction (e.g. `CNTVCT_EL0`). -/
def isMrsWord (w : BitVec 32) : Bool :=
  (w &&& MRS_MASK) == MRS_BITS

/-- `true` iff `r` is an immutable pinned sandbox ABI register (`x23, x24, x25, x26, x30`). -/
def isPinnedAbiReg (r : Reg) : Bool :=
  r == HOSTCALL_TABLE_REG || r == SLICE_BASE_REG || r == SLICE_MASK_REG ||
  r == SLICE_LEN_REG || r == LR_REG

/-- `true` iff `r` is any reserved sandbox register (`x23, x24, x25, x26, x27, x30`). -/
def isReservedReg (r : Reg) : Bool :=
  isPinnedAbiReg r || r == FUEL_REG

/-- `true` iff `inst` is a hostcall jump-table slot load `ldr x16, [x23, #(imm12 * 8)]`. -/
def isHostcallLoadInst : ArmInst → Bool
  | .ldrImm64 rt rn slot =>
    rt == HOSTCALL_SCRATCH_REG && rn == HOSTCALL_TABLE_REG && slot.toNat < HOSTCALL_TABLE_SLOTS
  | _                 => false

/--
`true` iff index `i` begins a verified 2-word `x23` hostcall trampoline:
- `words[i]`     = `ldr x16, [x23, #(imm12 * 8)]`
- `words[i + 1]` = `blr x16`
-/
def isHostcallTrampolineStart (words : List (BitVec 32)) (i : Nat) : Bool :=
  match words[i]?, words[i + 1]? with
  | some w0, some w1 =>
    match decode w0, decode w1 with
    | some inst, some (.blr rcall) =>
      isHostcallLoadInst inst && rcall == HOSTCALL_SCRATCH_REG
    | _, _ => false
  | _, _ => false

/-- `true` iff index `i` is the `blr x16` of a verified `x23` hostcall trampoline (`i - 1`, `i`). -/
def isVerifiedHostcallBlrAt (words : List (BitVec 32)) (i : Nat) : Bool :=
  1 ≤ i && isHostcallTrampolineStart words (i - 1)

/-- `true` iff `inst` is an unconditional/unguarded forbidden indirect transfer (`BR`, `BLR`, `BL`, or non-`LR` `RET`). -/
def isForbiddenInst : ArmInst → Bool
  | .br _   => true
  | .blr _  => true
  | .bl _   => true
  | .ret rn => rn != LR_REG
  | _       => false

/--
`true` iff `inst` at index `i` is a forbidden indirect transfer:
forbids ALL `BR`, `BL`, non-`LR` `RET`, and every `BLR` EXCEPT a verified `x23` hostcall
trampoline (`ldr x16, [x23, #imm]` immediately followed by `blr x16`).
-/
def isForbiddenInstAt (words : List (BitVec 32)) (i : Nat) : ArmInst → Bool
  | .br _   => true
  | .bl _   => true
  | .blr rn => !(rn == HOSTCALL_SCRATCH_REG && isVerifiedHostcallBlrAt words i)
  | .ret rn => rn != LR_REG
  | _       => false

/-- List of GPRs written by an architectural instruction (excluding `SP` and `XZR`). -/
def writtenGprs : ArmInst → List Reg
  | .addImm rd _ _ _       => [rd]
  | .addsImm rd _ _ _      => [rd]
  | .subImm rd _ _ _       => [rd]
  | .subsImm rd _ _ _      => [rd]
  | .movz rd _ _           => [rd]
  | .movk rd _ _           => [rd]
  | .addReg rd _ _         => [rd]
  | .addsReg rd _ _        => [rd]
  | .subReg rd _ _         => [rd]
  | .subsReg rd _ _        => [rd]
  | .andReg rd _ _         => [rd]
  | .orrReg rd _ _         => [rd]
  | .eorReg rd _ _         => [rd]
  | .lslv rd _ _           => [rd]
  | .lsrv rd _ _           => [rd]
  | .asrv rd _ _           => [rd]
  | .madd rd _ _ _         => [rd]
  | .udiv rd _ _           => [rd]
  | .sdiv rd _ _           => [rd]
  | .csel rd _ _ _         => [rd]
  | .ldrImm64 rt _ _       => [rt]
  | .ldrReg64 rt _ _       => [rt]
  | .ldrbImm rt _ _        => [rt]
  | .stpPre64 _ _ rn _     => if rn == SP_REG then [] else [rn]
  | .ldpPost64 rt rt2 rn _ => if rn == SP_REG then [rt, rt2] else [rt, rt2, rn]
  | .ldpOff64 rt rt2 _ _   => [rt, rt2]
  | .bl _                  => [LR_REG]
  | .blr _                 => [LR_REG]
  | _                      => []

/-- PC-relative branch word delta (`some delta` for `B`, `B.cond`, `CBZ`, `CBNZ`; `none` otherwise). -/
def branchDelta : ArmInst → Option Int
  | .b imm26     => some imm26.toInt
  | .bCond _ i19 => some i19.toInt
  | .cbz _ i19   => some i19.toInt
  | .cbnz _ i19  => some i19.toInt
  | _            => none

/-- `true` iff `inst` is a valid fuel decrement `SUBS x27, x27, #weight` with `1 ≤ weight`. -/
def isFuelDecInst : ArmInst → Bool
  | .subsImm rd rn w false => rd == FUEL_REG && rn == FUEL_REG && (1 ≤ w.toNat)
  | _ => false

/-- `true` iff index `i` holds a `B.le` branch whose target index `i + imm19.toInt` holds `BRK`. -/
def isFuelTrapBranchAt (words : List (BitVec 32)) (i : Nat) : Bool :=
  match words[i]? with
  | some w =>
    match decode w with
    | some (.bCond .le imm19) =>
      let tgt : Int := (i : Int) + imm19.toInt
      if 0 ≤ tgt && tgt < (words.length : Int) then
        match words[tgt.toNat]? with
        | some tw =>
          match decode tw with
          | some (.brk _) => true
          | _ => false
        | none => false
      else false
    | _ => false
  | none => false

/-- `true` iff index `i` is the `SUBS x27, x27, #w` of a verified fuel check (`i` and `i+1`). -/
def isFuelCheckStart (words : List (BitVec 32)) (i : Nat) : Bool :=
  match words[i]? with
  | some w =>
    match decode w with
    | some inst => isFuelDecInst inst && isFuelTrapBranchAt words (i + 1)
    | none => false
  | none => false

/-- `true` iff index `i` is a backward branch (branch with `delta ≤ 0`). -/
def isBackwardBranchAt (words : List (BitVec 32)) (i : Nat) : Bool :=
  match words[i]? with
  | some w =>
    match decode w with
    | some inst =>
      match branchDelta inst with
      | some d => d ≤ 0
      | none => false
    | none => false
  | none => false

/-- If `inst` is a tenant slice register-offset load/store on `x26`, returns its offset register `rm`. -/
def tenantMemOffReg : ArmInst → Option Reg
  | .ldrReg64 _ rn rm => if rn == SLICE_BASE_REG then some rm else none
  | .strReg64 _ rn rm => if rn == SLICE_BASE_REG then some rm else none
  | _ => none

/-- `true` iff every non-`x26` memory instruction uses `SP` exclusively (stack frame only). -/
def isStackOnlyMem : ArmInst → Bool
  | .ldrImm64 _ rn _    => rn == SP_REG
  | .strImm64 _ rn _    => rn == SP_REG
  | .ldrbImm _ rn _     => rn == SP_REG
  | .strbImm _ rn _     => rn == SP_REG
  | .stpPre64 _ _ rn _  => rn == SP_REG
  | .ldpPost64 _ _ rn _ => rn == SP_REG
  | .stpOff64 _ _ rn _  => rn == SP_REG
  | .ldpOff64 _ _ rn _  => rn == SP_REG
  | .ldrReg64 _ rn _    => rn == SLICE_BASE_REG
  | .strReg64 _ rn _    => rn == SLICE_BASE_REG
  | _                   => true

private def masksOffset (rm : Reg) : ArmInst → Bool
  | .andReg rd a b => rd == rm && (a == SLICE_MASK_REG || b == SLICE_MASK_REG)
  | _ => false

/-- The previous instruction must AND into the offset register with x25 on either side. -/
def isMaskGuardedAt (words : List (BitVec 32)) (i : Nat) (rm : Reg) : Bool :=
  if 1 ≤ i then
    match words[i - 1]? with
    | some w =>
      match decode w with
      | some inst => masksOffset rm inst
      | none => false
    | none => false
  else false

/-- `true` iff index `i` is preceded by the exact 4-word Spectre v1 SLH bounds clamp on `rm`. -/
def isSlhGuardedAt (words : List (BitVec 32)) (i : Nat) (rm : Reg) : Bool :=
  if 4 ≤ i then
    match words[i - 4]?, words[i - 3]?, words[i - 2]?, words[i - 1]? with
    | some w0, some w1, some w2, some w3 =>
      match decode w0, decode w1, decode w2, decode w3 with
      | some (.subsReg rd rn rl),
        some (.bCond .hs _),
        some (.csel cd cn cm .lo),
        some .csdb =>
        rd == XZR && rn == rm && rl == SLICE_LEN_REG &&
        cd == rm && cn == rm && cm == XZR
      | _, _, _, _ => false
    | _, _, _, _ => false
  else false

/-- `true` iff index `i` is either not a tenant slice op, or is mask-guarded / SLH-guarded. -/
def isVerifiedTenantMemAt (words : List (BitVec 32)) (i : Nat) : Bool :=
  match words[i]? with
  | some w =>
    match decode w with
    | some inst =>
      match tenantMemOffReg inst with
      | none => true
      | some rm =>
        rm != XZR && !isReservedReg rm &&
        (isMaskGuardedAt words i rm || isSlhGuardedAt words i rm)
    | none => false
  | none => false

/-- `true` iff `inst` at index `i` is either stack/slice memory OR a verified `x23` hostcall load. -/
def isAllowedMemAt (words : List (BitVec 32)) (i : Nat) (inst : ArmInst) : Bool :=
  isStackOnlyMem inst || (isHostcallLoadInst inst && isHostcallTrampolineStart words i)

/-- Maximum caller-provided stack space available below the entry SP. -/
def MAX_SFI_FRAME_BYTES : Nat := 65536

private def outOfFuelWord : BitVec 32 := encBrk 0xFE12#16

/-- Static depth on entry to each word, plus a sentinel after the final word.
Each RET cuts fallthrough, so the next block starts at the full body depth. -/
structure FrameLayout where
  prologueEnd : Nat
  bytes : Nat
  depths : Array Nat

private def scanDepth (bytes d : Nat) (w : BitVec 32) : Nat :=
  match decode w with
  | some (.ret _) => bytes
  | some inst => frameNext d inst
  | none => d

def frameLayout (words : List (BitVec 32)) : FrameLayout :=
  let (last, bytes) := words.zipIdx.foldl (fun acc (w, i) =>
    let alloc := (decode w).elim 0 (frameNext 0)
    if alloc > 0 then (i + 1, acc.2 + alloc) else acc) (0, 0)
  ⟨last, bytes, (words.scanl (scanDepth bytes) 0).toArray⟩

def FrameLayout.depth (f : FrameLayout) (i : Nat) : Nat := f.depths[i]?.getD 0

def depthAt (words : List (BitVec 32)) (i : Nat) : Nat := (frameLayout words).depth i

/-- After the first release and through RET, depth is strictly below the body depth. -/
def FrameLayout.inEpilogue (f : FrameLayout) (i : Nat) : Bool :=
  f.prologueEnd ≤ i && f.depth i < f.bytes

private def frameTrap (code : Array (BitVec 32)) (j : Nat) : Bool :=
  match code[j]?.bind decode with
  | some (.brk _) => true
  | _ => false

private def frameEdge (f : FrameLayout) (code : Array (BitVec 32)) (metered : Bool)
    (i : Nat) (inst : ArmInst) (next : Nat) : Bool :=
  match branchDelta inst with
  | none =>
    match inst with
    | .ret _ => f.prologueEnd ≤ i && next == 0
    | .blr _ | .brk _ => f.prologueEnd ≤ i && f.depth i == f.bytes
    | _ => true
  | some delta =>
    let j := ((i : Int) + delta).toNat
    f.prologueEnd ≤ j && !f.inEpilogue j &&
      (if i < f.prologueEnd then
        0 < i && (code[i - 1]?.bind decode).any isFuelDecInst &&
        (match inst with
         | .bCond .le _ => !metered
         | .bCond .lo _ => metered && code[j]? == some outOfFuelWord
         | _ => false) && frameTrap code j
       else f.depth i == f.bytes && f.depth j == next)

private def checkFrameAt (f : FrameLayout) (code : Array (BitVec 32)) (metered : Bool)
    (i : Nat) : Bool :=
  match code[i]?.bind decode with
  | none => false
  | some inst =>
    let d := f.depth i
    let next := frameNext d inst
    frameOpOK d inst && d ≤ f.bytes && next ≤ f.bytes &&
      (if i < f.prologueEnd then d ≤ next else next ≤ d) &&
      frameEdge f code metered i inst next

private def checkFrames (words : List (BitVec 32)) (f : FrameLayout) (metered : Bool) : Bool :=
  f.bytes ≤ MAX_SFI_FRAME_BYTES && f.depth words.length == f.bytes &&
    (List.range words.length).all (checkFrameAt f words.toArray metered)

/--
`true` iff index `j` is an interior instruction of an epilogue or multi-word security/fuel/hostcall guard
that NO branch is permitted to jump directly into (preventing guard-bypass jumps!).
-/
def isGuardInterior (words : List (BitVec 32)) (j : Nat) (f := frameLayout words) : Bool :=
  (f.inEpilogue j || (1 ≤ j && isFuelCheckStart words (j - 1))) ||
  isBackwardBranchAt words j ||
  isVerifiedHostcallBlrAt words j ||
  (match words[j]? with
   | some w => match decode w with
     | some inst => (tenantMemOffReg inst).isSome
     | none => false
   | none => false) ||
  (match words[j + 1]? with
   | some w => match decode w with
     | some inst => match tenantMemOffReg inst with | some rm => isSlhGuardedAt words (j + 1) rm | none => false
     | none => false
   | none => false) ||
  (match words[j + 2]? with
   | some w => match decode w with
     | some inst => match tenantMemOffReg inst with | some rm => isSlhGuardedAt words (j + 2) rm | none => false
     | none => false
   | none => false) ||
  (match words[j + 3]? with
   | some w => match decode w with
     | some inst => match tenantMemOffReg inst with | some rm => isSlhGuardedAt words (j + 3) rm | none => false
     | none => false
   | none => false)

/-- Check all per-instruction invariants at word index `i`. -/
def checkInstAt (words : List (BitVec 32)) (i : Nat) (f := frameLayout words) : Bool :=
  match words[i]? with
  | none => false
  | some w =>
    if isSvcWord w || isMrsWord w then false
    else
      match decode w with
      | none => false
      | some inst =>
        if isForbiddenInstAt words i inst then false
        else if !isAllowedMemAt words i inst then false
        else if (writtenGprs inst).any isPinnedAbiReg && !isVerifiedHostcallBlrAt words i then false
        else if (writtenGprs inst).any (· == FUEL_REG) && !isFuelCheckStart words i then false
        else if !isVerifiedTenantMemAt words i then false
        else
          match branchDelta inst with
          | none => true
          | some delta =>
            let tgt : Int := (i : Int) + delta
            if !(0 ≤ tgt && tgt < (words.length : Int)) then false
            else if isGuardInterior words tgt.toNat f then false
            else if delta ≤ 0 then
              2 ≤ i && isFuelCheckStart words (i - 2)
            else true

/-- Total structural check over indices `0 .. k-1`. -/
def checkAllIndices (words : List (BitVec 32)) (n : Nat) (f := frameLayout words) : Bool :=
  match n with
  | 0 => true
  | k + 1 => checkInstAt words k f && checkAllIndices words k f

/-- Scan with one instruction of lookbehind. No unextended offset is UXTW. -/
private def checkOffsetPolicy (requireMask : Bool) (prev : Option ArmInst) :
    List (BitVec 32) → Bool
  | [] => true
  | w :: ws =>
    match decode w with
    | none => false
    | some inst =>
      (match tenantMemOffReg inst with
       | none => true
       | some rm => requireMask && prev.any (masksOffset rm)) &&
      checkOffsetPolicy requireMask (some inst) ws

/-- Additional hardening checks required by `VerifyPolicy`. -/
def checkEntryPolicy (words : List (BitVec 32)) (policy : VerifyPolicy) : Bool :=
  match policy with
  | .basic => true
  | .uxtw4GiB => checkOffsetPolicy false none words
  | .andMaskPht => checkOffsetPolicy true none words
  | .slh =>
    match words[0]? with
    | some w0 => decode w0 == some .btiC
    | none => false
  | .strict =>
    match words[0]?, words[1]? with
    | some w0, some w1 => decode w0 == some .btiC && decode w1 == some (.msrSsbs false)
    | _, _ => false

/--
**VeriWasm-Style Raw AArch64 Binary Verifier (`verifyAarch64Blob`)**:
A small, total, executable checker inspecting raw 32-bit AArch64 machine words (`List (BitVec 32)`).
Returns `true` only when every instruction, branch target, backward loop edge, and non-`SP`
memory access satisfies Blaze's bare-metal serverless isolation and termination invariants.
-/
def verifyAarch64Blob (words : List (BitVec 32)) (policy : VerifyPolicy) : Bool :=
  let f := frameLayout words
  0 < words.length &&
  4 * words.length < 2 ^ 64 &&
  (checkEntryPolicy words policy && checkFrames words f false) &&
  checkAllIndices words words.length f

theorem depthAt_zero (words : List (BitVec 32)) : depthAt words 0 = 0 := by
  simp [depthAt, FrameLayout.depth, frameLayout]

private theorem depthAt_succ (words : List (BitVec 32)) (i : Nat) (hi : i < words.length)
    (inst : ArmInst) (hd : decode words[i] = some inst) (hr : ∀ r, inst ≠ .ret r) :
    depthAt words (i+1) = frameNext (depthAt words i) inst := by
  simp only [depthAt, FrameLayout.depth, frameLayout, List.getElem?_toArray,
    List.getElem?_scanl, Nat.le_of_lt hi, Nat.succ_le_of_lt hi, ↓reduceIte,
    Option.getD_some, List.take_succ_eq_append_getElem hi, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  unfold scanDepth
  rw [hd]
  split <;> rename_i he
  · exact absurd (Option.some.inj he) (hr _)
  · rw [Option.some.inj he]
  · cases he

private theorem frameTrap_spec (words : List (BitVec 32)) (j : Nat)
    (h : frameTrap words.toArray j = true) :
    ∃ w imm, words[j]? = some w ∧ decode w = some (.brk imm) := by
  simp only [frameTrap, List.getElem?_toArray] at h
  split at h
  · rename_i imm he
    obtain ⟨w, hw, hd⟩ := Option.bind_eq_some_iff.mp he
    exact ⟨w, imm, hw, hd⟩
  · cases h

/-- Each fallthrough has the depth computed by the ISA. The only taken edge
whose depth may differ from its target's static depth enters a terminal BRK. -/
theorem frameFacts (words : List (BitVec 32)) (policy : VerifyPolicy)
    (hv : verifyAarch64Blob words policy = true) (i : Nat) (hi : i < words.length)
    (inst : ArmInst) (hd : decode words[i] = some inst) :
    frameOpOK (depthAt words i) inst = true ∧
    depthAt words i ≤ MAX_SFI_FRAME_BYTES ∧
    frameNext (depthAt words i) inst ≤ MAX_SFI_FRAME_BYTES ∧
    ((∀ r, inst ≠ .ret r) → depthAt words (i+1) = frameNext (depthAt words i) inst) ∧
    (∀ delta, branchDelta inst = some delta →
      let j := ((i : Int) + delta).toNat
      depthAt words j = frameNext (depthAt words i) inst ∨
      ∃ w imm, words[j]? = some w ∧ decode w = some (.brk imm)) := by
  simp only [verifyAarch64Blob, Bool.and_eq_true] at hv
  have hf := hv.1.2.2
  simp only [checkFrames, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  have h := hf.2 i (List.mem_range.mpr hi)
  simp only [checkFrameAt, List.getElem?_toArray, List.getElem?_eq_getElem hi,
    Option.bind_some, hd, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hok, hd₀⟩, hd₁⟩, _⟩, hedge⟩ := h
  refine ⟨hok, Nat.le_trans hd₀ hf.1.1, Nat.le_trans hd₁ hf.1.1, depthAt_succ words i hi inst hd, ?_⟩
  intro delta hdelta
  simp only [frameEdge, hdelta, Bool.and_eq_true] at hedge
  have htarget := hedge.2
  split at htarget <;> simp only [Bool.and_eq_true, beq_iff_eq] at htarget
  · exact Or.inr (frameTrap_spec words _ htarget.2)
  · exact Or.inl htarget.2

/-! ### Opt-in unsigned instruction metering -/

private def boundsTrapWord : BitVec 32 := encBrk 0xFF02#16

private def meteredPrefix : VerifyPolicy → List (BitVec 32)
  | .basic | .uxtw4GiB | .andMaskPht => []
  | .slh => [encBtiC, encSb]
  | .strict => [encBtiC, encMsrSsbs false, encSb]

private def meteredBranchTarget (words : List (BitVec 32)) (i : Nat)
    (delta : Int) : Option Nat :=
  let tgt := (i : Int) + delta
  if 0 ≤ tgt && tgt < (words.length : Int) then some tgt.toNat else none

private def meteredInstAt (words : List (BitVec 32)) (i : Nat) : Option ArmInst :=
  (words[i]?).bind decode

private def meteredFuelBranchAt (words : List (BitVec 32)) (i : Nat) : Bool :=
  match meteredInstAt words i with
  | some (.bCond .lo imm) =>
    (meteredBranchTarget words i imm.toInt).bind (fun tgt => words[tgt]?) == some outOfFuelWord
  | _ => false

private def meteredFuelWeightAt (words : List (BitVec 32)) (i : Nat) : Option Nat :=
  match meteredInstAt words i with
  | some (.subsImm rd rn weight false) =>
    if rd == FUEL_REG && rn == FUEL_REG && 0 < weight.toNat && meteredFuelBranchAt words (i + 1)
    then some weight.toNat else none
  | _ => none

/-- Treat the existing SLH compare, bounds branch, clamp, barrier and access as one region. -/
private def meteredBoundsBranchAt (words : List (BitVec 32)) (i : Nat) : Bool :=
  match meteredInstAt words i, meteredInstAt words (i + 3) with
  | some (.bCond .hs imm), some mem =>
    match tenantMemOffReg mem with
    | some rm =>
      isSlhGuardedAt words (i + 3) rm &&
      (meteredBranchTarget words i imm.toInt).bind (fun tgt => words[tgt]?) == some boundsTrapWord
    | none => false
  | _, _ => false

private def meteredChargeEntry (words : List (BitVec 32)) (pfx i : Nat) : Bool :=
  i == 0 ||
    (pfx < i && (meteredFuelWeightAt words i).isSome &&
      (i < 2 || (meteredFuelWeightAt words (i - 2)).isNone))

private def checkMeteredInstAt (words : List (BitVec 32)) (pfx i : Nat) : Bool :=
  match words[i]? with
  | none => false
  | some w =>
    if isSvcWord w || isMrsWord w then false
    else match decode w with
    | none => false
    | some inst =>
      !isForbiddenInstAt words i inst &&
      isAllowedMemAt words i inst &&
      (!((writtenGprs inst).any isPinnedAbiReg) || isVerifiedHostcallBlrAt words i) &&
      (!((writtenGprs inst).any (· == FUEL_REG)) || (meteredFuelWeightAt words i).isSome) &&
      isVerifiedTenantMemAt words i &&
      (match branchDelta inst with
       | none =>
         match inst with
         | .blr _ => (meteredFuelWeightAt words (i + 1)).isSome
         | _ => true
       | some delta =>
         if (1 ≤ i && (meteredFuelWeightAt words (i - 1)).isSome) ||
            meteredBoundsBranchAt words i
         then true
         else match meteredBranchTarget words i delta with
         | none => false
         | some tgt =>
           meteredChargeEntry words pfx tgt &&
             (match inst with
              | .b _ => true
              | _ => (meteredFuelWeightAt words (i + 1)).isSome))

private inductive MeteredRegion where
  | idle
  | charge (cost pfx : Nat)
  | payload (cost seen : Nat)

private def meterNextCharge (pfx weight : Nat) : MeteredRegion → Option MeteredRegion
  | .idle => some (.charge weight pfx)
  | .charge cost seen => some (.charge (cost + weight) seen)
  | .payload cost seen => if seen == cost then some (.charge weight 0) else none

private def meteredRegionEndsAt (words : List (BitVec 32)) (i : Nat) (inst : ArmInst) : Bool :=
  match inst with
  | .ret _ | .brk _ | .blr _ => true
  | _ => (branchDelta inst).isSome && !meteredBoundsBranchAt words i

private def meterNextPayload (terminal : Bool) (w : BitVec 32) :
    MeteredRegion → Option MeteredRegion
  | .idle => if w == outOfFuelWord || w == boundsTrapWord then some .idle else none
  | .charge cost seen | .payload cost seen =>
    if w == outOfFuelWord then none
    else if terminal then
      if seen + 1 == cost then some .idle else none
    else if seen < cost then some (.payload cost (seen + 1)) else none

private def checkMeteredRegions (words : List (BitVec 32)) (pfx : Nat) :
    Nat → MeteredRegion → List (BitVec 32) → Bool
  | _, .idle, [] => true
  | _, _, [] => false
  | i, region, w :: rest =>
    match meteredFuelWeightAt words i with
    | some weight =>
      match rest, meterNextCharge (if i == pfx then pfx else 0) weight region with
      | _ :: tail, some next => checkMeteredRegions words pfx (i + 2) next tail
      | _, _ => false
    | none =>
      match decode w with
      | none => false
      | some inst =>
        match meterNextPayload (meteredRegionEndsAt words i inst) w region with
        | some next => checkMeteredRegions words pfx (i + 1) next rest
        | none => false

/--
Executable specification of the opt-in metering rules over the Lean ISA subset.
Each region prepays its final instruction count with one or more adjacent unsigned
decrement and trap pairs. The first charge includes the hardening prefix. Only the
complete entry, first decrement of a charge, and verified terminal trap edges are
legal branch destinations. A hostcall ends a region, and its architectural return
address starts a new charge. The existing soundness theorem concerns
`verifyAarch64Blob`.
-/
def verifyMeteredAarch64Blob (words : List (BitVec 32)) (policy : VerifyPolicy) : Bool :=
  let pfx := meteredPrefix policy
  checkEntryPolicy words policy && checkFrames words (frameLayout words) true &&
  4 * words.length < 2 ^ 64 &&
  words.take pfx.length == pfx &&
  (meteredFuelWeightAt words pfx.length).isSome &&
  (List.range words.length).all (checkMeteredInstAt words pfx.length) &&
  checkMeteredRegions words pfx.length pfx.length .idle (words.drop pfx.length)

private def meteredLoop (cost : BitVec 12) : List (BitVec 32) :=
  [encSubsImm FUEL_REG FUEL_REG cost false, encBCond .lo 2#19,
   encB (BitVec.ofInt 26 (-2)), outOfFuelWord]

example : verifyMeteredAarch64Blob (meteredLoop 1#12) .basic = true := by decide

example : verifyMeteredAarch64Blob (meteredLoop 2#12) .basic = false := by decide

example : verifyMeteredAarch64Blob [encB 0#26] .basic = false := by decide

example : verifyMeteredAarch64Blob
    [encSubsImm FUEL_REG FUEL_REG 1#12 false, encBCond .lo 2#19,
     encSubsImm FUEL_REG FUEL_REG 0#12 false, outOfFuelWord] .basic = false := by decide

example : verifyMeteredAarch64Blob
    [encBtiC, encMsrSsbs false, encSb, encSubsImm FUEL_REG FUEL_REG 4#12 false,
     encBCond .lo 2#19, encRet, outOfFuelWord] .strict = true := by decide

example : verifyMeteredAarch64Blob
    [encSubsImm FUEL_REG FUEL_REG 2#12 false, encBCond .lo 6#19,
     encLdrImm64 HOSTCALL_SCRATCH_REG HOSTCALL_TABLE_REG 0#12, encBlr HOSTCALL_SCRATCH_REG,
     encSubsImm FUEL_REG FUEL_REG 1#12 false, encBCond .lo 2#19, encRet,
     outOfFuelWord] .basic = true := by decide

/-! ### Forbidden-Instruction Rejection & Entry Hardening Proofs -/

private theorem checkAllIndices_spec (words : List (BitVec 32)) (k : Nat)
    (h : checkAllIndices words k = true) :
    ∀ i, i < k → checkInstAt words i = true := by
  induction k with
  | zero => intro i hi; omega
  | succ m ih =>
    simp only [checkAllIndices, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = m
    · subst heq; exact h.1
    · exact ih h.2 i (by omega)

theorem verifyAarch64Blob_instAt (words : List (BitVec 32)) (policy : VerifyPolicy)
    (hv : verifyAarch64Blob words policy = true) (i : Nat) (hi : i < words.length) :
    checkInstAt words i = true := by
  simp only [verifyAarch64Blob, Bool.and_eq_true] at hv
  exact checkAllIndices_spec words words.length hv.2 i hi

/-- `verifyAarch64Blob` rejects any blob containing an Armv8-A `SVC #imm16` syscall word. -/
theorem verifyAarch64Blob_rejects_svc (words : List (BitVec 32)) (policy : VerifyPolicy)
    (i : Nat) (hi : i < words.length) (hsvc : isSvcWord words[i] = true) :
    verifyAarch64Blob words policy = false := by
  by_cases hv : verifyAarch64Blob words policy = true
  · have hc := verifyAarch64Blob_instAt words policy hv i hi
    simp only [checkInstAt, List.getElem?_eq_getElem hi, hsvc, Bool.true_or, ↓reduceIte] at hc
    cases hc
  · cases h : verifyAarch64Blob words policy with
    | false => rfl
    | true => exact absurd h hv

/-- `verifyAarch64Blob` rejects any blob containing an `MRS Xt, <sysreg>` (e.g. `CNTVCT_EL0` timer). -/
theorem verifyAarch64Blob_rejects_mrs (words : List (BitVec 32)) (policy : VerifyPolicy)
    (i : Nat) (hi : i < words.length) (hmrs : isMrsWord words[i] = true) :
    verifyAarch64Blob words policy = false := by
  by_cases hv : verifyAarch64Blob words policy = true
  · have hc := verifyAarch64Blob_instAt words policy hv i hi
    simp only [checkInstAt, List.getElem?_eq_getElem hi, hmrs, Bool.or_true, ↓reduceIte] at hc
    cases hc
  · cases h : verifyAarch64Blob words policy with
    | false => rfl
    | true => exact absurd h hv

/-- `verifyAarch64Blob` rejects any blob containing an unguarded indirect transfer (`BR`, `BL`, non-`LR` `RET`, or unguarded `BLR`). -/
theorem verifyAarch64Blob_rejects_unguarded_indirect (words : List (BitVec 32)) (policy : VerifyPolicy)
    (i : Nat) (hi : i < words.length) (inst : ArmInst)
    (hdec : decode words[i] = some inst) (hforb : isForbiddenInstAt words i inst = true) :
    verifyAarch64Blob words policy = false := by
  by_cases hv : verifyAarch64Blob words policy = true
  · have hc := verifyAarch64Blob_instAt words policy hv i hi
    simp only [checkInstAt, List.getElem?_eq_getElem hi] at hc
    by_cases hsm : isSvcWord words[i] || isMrsWord words[i]
    · simp [hsm] at hc
    · simp [hsm, hdec, hforb] at hc
  · cases h : verifyAarch64Blob words policy with
    | false => rfl
    | true => exact absurd h hv

/-- Under `.slh` or `.strict`, any verified blob starts with `BTI c` (`0xD503_245F`) (and `MSR SSBS, #0` under `.strict`). -/
theorem verifyAarch64Blob_entry_hardening (words : List (BitVec 32)) (policy : VerifyPolicy)
    (hv : verifyAarch64Blob words policy = true) :
    (policy = .slh → ∃ w0, words[0]? = some w0 ∧ decode w0 = some .btiC) ∧
    (policy = .strict → ∃ w0 w1, words[0]? = some w0 ∧ words[1]? = some w1 ∧
      decode w0 = some .btiC ∧ decode w1 = some (.msrSsbs false)) := by
  simp only [verifyAarch64Blob, Bool.and_eq_true] at hv
  have hep := hv.1.2.1
  constructor
  · intro hp; subst hp
    simp only [checkEntryPolicy] at hep
    cases h0 : words[0]? with
    | none => simp [h0] at hep
    | some w0 =>
      simp only [h0, beq_iff_eq] at hep
      exact ⟨w0, rfl, hep⟩
  · intro hp; subst hp
    simp only [checkEntryPolicy] at hep
    cases h0 : words[0]? with
    | none => simp [h0] at hep
    | some w0 =>
      cases h1 : words[1]? with
      | none => simp [h0, h1] at hep
      | some w1 =>
        simp only [h0, h1, Bool.and_eq_true, beq_iff_eq] at hep
        exact ⟨w0, w1, rfl, rfl, hep.1, hep.2⟩

/-! ### Exact `loadCode` Indexing & PC-Offset Arithmetic -/

private theorem bitvec_add_left_cancel {n : Nat} {a b c : BitVec n} (h : a + b = a + c) : b = c := by
  have h1 : (a + b) - a = (a + c) - a := congrArg (fun x => x - a) h
  rw [BitVec.add_comm a b, BitVec.add_comm a c] at h1
  simpa using h1

private theorem loadCode_go_at (pc : BitVec 64) (ws : List (BitVec 32))
    (hfit : 4 * ws.length < 2 ^ 64) (i : Nat) (hi : i < ws.length) :
    loadCode.go pc ws (pc + BitVec.ofNat 64 (4 * i)) = some ws[i] := by
  induction ws generalizing pc i with
  | nil => simp at hi
  | cons w rest ih =>
    cases i with
    | zero =>
      simp only [loadCode.go, Nat.mul_zero, BitVec.add_zero,
        beq_self_eq_true, ↓reduceIte, List.getElem_cons_zero]
    | succ j =>
      simp only [List.length_cons] at hi hfit
      have hne : (pc + BitVec.ofNat 64 (4 * (j + 1)) == pc) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have hsub : BitVec.ofNat 64 (4 * (j + 1)) = 0#64 :=
          bitvec_add_left_cancel (heq.trans (BitVec.add_zero pc).symm)
        have hnat := congrArg BitVec.toNat hsub
        simp only [BitVec.toNat_ofNat] at hnat
        rw [Nat.mod_eq_of_lt (by omega)] at hnat
        omega
      have hpc : pc + BitVec.ofNat 64 (4 * (j + 1)) = (pc + 4#64) + BitVec.ofNat 64 (4 * j) := by
        rw [BitVec.add_assoc]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
        omega
      simp only [loadCode.go, hne, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_succ]
      rw [hpc]
      exact ih (pc + 4#64) (by omega) j (by omega)

theorem loadCode_at_idx (basePc : BitVec 64) (words : List (BitVec 32))
    (hfit : 4 * words.length < 2 ^ 64) (i : Nat) (hi : i < words.length) :
    loadCode basePc words (basePc + BitVec.ofNat 64 (4 * i)) = some words[i] :=
  loadCode_go_at basePc words hfit i hi

private theorem loadCode_go_idx_of_some (pc : BitVec 64) (ws : List (BitVec 32)) (q : BitVec 64)
    (w : BitVec 32) (h : loadCode.go pc ws q = some w) :
    ∃ i, i < ws.length ∧ q = pc + BitVec.ofNat 64 (4 * i) ∧ ws[i]? = some w := by
  induction ws generalizing pc with
  | nil => simp [loadCode.go] at h
  | cons hd tl ih =>
    simp only [loadCode.go] at h
    by_cases hq : q == pc
    · simp only [hq, ↓reduceIte, Option.some.injEq] at h
      have hq' : q = pc := beq_iff_eq.mp hq
      exact ⟨0, Nat.zero_lt_succ _, by simpa using hq', by simp [h]⟩
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨j, hj, hq', hw⟩ := ih (pc + 4#64) h
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_, by simpa using hw⟩
      rw [hq', BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega

private theorem pc_step_next (basePc : BitVec 64) (i : Nat) :
    basePc + BitVec.ofNat 64 (4 * i) + 4#64 = basePc + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem pc_branch_off_gen {w : Nat} (hw1 : 1 ≤ w) (hw2 : w ≤ 32) (basePc : BitVec 64) (i : Nat)
    (imm : BitVec w) (htgt_nn : 0 ≤ (i : Int) + imm.toInt) :
    basePc + BitVec.ofNat 64 (4 * i) + (imm.signExtend 64 <<< 2) =
      basePc + BitVec.ofNat 64 (4 * ((i : Int) + imm.toInt).toNat) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toInt_eq
  have hlt := BitVec.toInt_lt (x := imm)
  have hge := BitVec.le_toInt (x := imm)
  have hpow : (2 : Int) ^ (w - 1) ≤ (2 : Int) ^ 31 := by
    have : w - 1 ≤ 31 := by omega
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) this
  have hpow_pos : (0 : Int) < (2 : Int) ^ (w - 1) := by
    have : 1 ≤ 2 ^ (w - 1) := Nat.one_le_pow (w - 1) 2 (by omega)
    omega
  have h2w : ((2 ^ w : Nat) : Int) = 2 * (2 : Int) ^ (w - 1) := by
    have : 2 ^ w = 2 * 2 ^ (w - 1) := by
      conv => lhs; rw [show w = (w - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    exact_mod_cast this
  have hse : (imm.signExtend 64).toInt = imm.toInt := by
    rw [BitVec.toInt_signExtend, Nat.min_eq_right (by omega), Int.bmod_def]
    have hmod : imm.toInt % ((2 ^ w : Nat) : Int) =
        if 0 ≤ imm.toInt then imm.toInt else imm.toInt + ((2 ^ w : Nat) : Int) := by
      split
      · exact Int.emod_eq_of_lt (by omega) (by omega)
      · have hrew : imm.toInt = (imm.toInt + ((2 ^ w : Nat) : Int)) + (-1) * ((2 ^ w : Nat) : Int) := by omega
        have h1 : 0 ≤ imm.toInt + ((2 ^ w : Nat) : Int) := by omega
        have h2 : imm.toInt + ((2 ^ w : Nat) : Int) < ((2 ^ w : Nat) : Int) := by omega
        conv => lhs; rw [hrew]
        rw [Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt h1 h2
    rw [hmod]
    split <;> split <;> omega
  have hshl : (imm.signExtend 64 <<< 2).toInt = 4 * imm.toInt := by
    have hmul : imm.signExtend 64 <<< 2 = imm.signExtend 64 * 4#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq]
      rfl
    rw [hmul, BitVec.toInt_mul, hse]
    have h4i : (4#64 : BitVec 64).toInt = 4 := rfl
    rw [h4i, Int.bmod_def]
    have hmod : (imm.toInt * 4) % ((2 ^ 64 : Nat) : Int) =
        if 0 ≤ imm.toInt then imm.toInt * 4 else imm.toInt * 4 + ((2 ^ 64 : Nat) : Int) := by
      split
      · exact Int.emod_eq_of_lt (by omega) (by omega)
      · have hrew : imm.toInt * 4 = (imm.toInt * 4 + ((2 ^ 64 : Nat) : Int)) + (-1) * ((2 ^ 64 : Nat) : Int) := by omega
        have h1 : 0 ≤ imm.toInt * 4 + ((2 ^ 64 : Nat) : Int) := by omega
        have h2 : imm.toInt * 4 + ((2 ^ 64 : Nat) : Int) < ((2 ^ 64 : Nat) : Int) := by omega
        conv => lhs; rw [hrew]
        rw [Int.add_mul_emod_self_right]
        exact Int.emod_eq_of_lt h1 h2
    rw [hmod]
    split <;> split <;> omega
  have htoNat : (((i : Int) + imm.toInt).toNat : Int) = (i : Int) + imm.toInt := by omega
  rw [BitVec.toInt_add, hshl]
  have h1 : (BitVec.ofNat 64 (4 * i)).toInt = ((4 * i : Nat) : Int).bmod (2 ^ 64) :=
    BitVec.toInt_ofNat (n := 64) (x := 4 * i)
  have h2 : (BitVec.ofNat 64 (4 * ((i : Int) + imm.toInt).toNat)).toInt =
      ((4 * ((i : Int) + imm.toInt).toNat : Nat) : Int).bmod (2 ^ 64) :=
    BitVec.toInt_ofNat (n := 64) (x := 4 * ((i : Int) + imm.toInt).toNat)
  rw [h1, h2]
  have heq_mod : ((((4 * i : Nat) : Int).bmod (2 ^ 64) + 4 * imm.toInt) % ((2 ^ 64 : Nat) : Int)) =
      (((4 * ((i : Int) + imm.toInt).toNat : Nat) : Int) % ((2 ^ 64 : Nat) : Int)) := by
    rw [Int.add_emod, Int.bmod_emod, ← Int.add_emod]
    congr 1; omega
  conv => lhs; rw [Int.bmod_def]
  rw [heq_mod, ← Int.bmod_def]

private theorem pc_branch_off19 (basePc : BitVec 64) (i : Nat) (imm19 : BitVec 19)
    (htgt_nn : 0 ≤ (i : Int) + imm19.toInt) :
    basePc + BitVec.ofNat 64 (4 * i) + branchOff19 imm19 =
      basePc + BitVec.ofNat 64 (4 * ((i : Int) + imm19.toInt).toNat) :=
  pc_branch_off_gen (by omega) (by omega) basePc i imm19 htgt_nn

private theorem pc_branch_off26 (basePc : BitVec 64) (i : Nat) (imm26 : BitVec 26)
    (htgt_nn : 0 ≤ (i : Int) + imm26.toInt) :
    basePc + BitVec.ofNat 64 (4 * i) + branchOff26 imm26 =
      basePc + BitVec.ofNat 64 (4 * ((i : Int) + imm26.toInt).toNat) :=
  pc_branch_off_gen (by omega) (by omega) basePc i imm26 htgt_nn

/-! ### Exact `execInst` Preservation Lemmas -/

private theorem readGpr_writeGprSp_other (s : ArmState) (rd r : Reg) (v : BitVec 64)
    (hne : rd ≠ r) (hr : r ≠ XZR) :
    readGpr (writeGprSp s rd v) r = readGpr s r := by
  unfold readGpr writeGprSp
  by_cases hsp : rd = SP_REG
  · simp [hsp, hr]
  · simp [hsp, hr, hne.symm]

private theorem execInst_preserves_unwritten_gpr (inst : ArmInst) (s s' : ArmState) (r : Reg)
    (hr : r ≠ XZR) (hnot : r ∉ writtenGprs inst) (hexec : execInst inst s = some s') :
    readGpr s' r = readGpr s r := by
  unfold execInst at hexec
  split at hexec
  · cases inst <;> simp at hexec
    subst hexec; rfl
  · cases inst with
    | addImm rd rn i12 lsl =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGprSp_other s rd r _ (Ne.symm hnot) hr
    | addsImm rd rn i12 lsl =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | subImm rd rn i12 lsl =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGprSp_other s rd r _ (Ne.symm hnot) hr
    | subsImm rd rn i12 lsl =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | movz rd i16 hw =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | movk rd i16 hw =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | addReg rd rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | addsReg rd rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | subReg rd rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | subsReg rd rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | andReg rd rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | orrReg rd rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | eorReg rd rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | lslv rd rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | lsrv rd rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | asrv rd rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | madd rd rn rm ra =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | udiv rd rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | sdiv rd rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | csel rd rn rm c =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rd r _ hnot
    | ldrImm64 rt rn i12 =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rt r _ hnot
    | strImm64 rt rn i12 =>
      simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | ldrReg64 rt rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rt r _ hnot
    | strReg64 rt rn rm =>
      simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | ldrbImm rt rn i12 =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s rt r _ hnot
    | strbImm rt rn i12 =>
      simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | stpPre64 rt rt2 rn i7 =>
      simp only [Option.some.injEq] at hexec; subst hexec
      by_cases hsp : rn = SP_REG
      · change readGpr (writeGprSp s rn _) r = readGpr s r
        simp [writeGprSp, hsp, readGpr]
      · simp only [writtenGprs, beq_false_of_ne hsp, Bool.false_eq_true, ↓reduceIte,
          List.mem_singleton] at hnot
        exact readGpr_writeGprSp_other s rn r _ (Ne.symm hnot) hr
    | ldpPost64 rt rt2 rn i7 =>
      simp only [Option.some.injEq] at hexec; subst hexec
      by_cases hsp : rn = SP_REG
      · simp only [writtenGprs, hsp, beq_self_eq_true, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false, not_or] at hnot
        change readGpr (writeGprSp (writeGpr (writeGpr s rt _) rt2 _) rn _) r = readGpr s r
        rw [readGpr_writeGprSp_other _ rn r _ (fun h => hr (h.symm.trans hsp)) hr,
            readGpr_writeGpr_other _ rt2 r _ hnot.2,
            readGpr_writeGpr_other _ rt r _ hnot.1]
      · simp only [writtenGprs, beq_false_of_ne hsp, Bool.false_eq_true, ↓reduceIte,
          List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
        change readGpr (writeGprSp (writeGpr (writeGpr s rt _) rt2 _) rn _) r = readGpr s r
        rw [readGpr_writeGprSp_other _ rn r _ (Ne.symm hnot.2.2) hr,
            readGpr_writeGpr_other _ rt2 r _ hnot.2.1,
            readGpr_writeGpr_other _ rt r _ hnot.1]
    | stpOff64 rt rt2 rn i7 =>
      simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | ldpOff64 rt rt2 rn i7 =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot
      change readGpr (writeGpr (writeGpr s rt _) rt2 _) r = readGpr s r
      rw [readGpr_writeGpr_other _ rt2 r _ hnot.2, readGpr_writeGpr_other _ rt r _ hnot.1]
    | b i26 => simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | bl i26 =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s LR_REG r _ hnot
    | bCond c i19 => simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | cbz rt i19 => simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | cbnz rt i19 => simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | br rn => simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | blr rn =>
      simp only [Option.some.injEq] at hexec; subst hexec
      simp only [writtenGprs, List.mem_singleton] at hnot
      exact readGpr_writeGpr_other s LR_REG r _ hnot
    | ret rn => simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | nop => simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | csdb => simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | sb => simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | btiC => simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | msrSsbs v => simp only [Option.some.injEq] at hexec; subst hexec; rfl
    | brk i16 => simp only [Option.some.injEq] at hexec; subst hexec; rfl

private theorem writeGpr_code_eq (s : ArmState) (r : Reg) (v : BitVec 64) : (writeGpr s r v).code = s.code := by
  unfold writeGpr; split <;> rfl
private theorem writeGprSp_code_eq (s : ArmState) (r : Reg) (v : BitVec 64) : (writeGprSp s r v).code = s.code := by
  unfold writeGprSp; split <;> rfl

private theorem execInst_preserves_code (inst : ArmInst) (s s' : ArmState)
    (hexec : execInst inst s = some s') : s'.code = s.code := by
  unfold execInst at hexec
  split at hexec
  · cases inst <;> simp at hexec; subst hexec; rfl
  · cases inst <;> simp only [Option.some.injEq] at hexec <;> subst hexec <;>
      simp only [writeGpr_code_eq, writeGprSp_code_eq]

private theorem writeGpr_bti_eq (s : ArmState) (r : Reg) (v : BitVec 64) : (writeGpr s r v).btiActive = s.btiActive := by
  unfold writeGpr; split <;> rfl
private theorem writeGprSp_bti_eq (s : ArmState) (r : Reg) (v : BitVec 64) : (writeGprSp s r v).btiActive = s.btiActive := by
  unfold writeGprSp; split <;> rfl

private theorem writeGpr_trap_eq (s : ArmState) (r : Reg) (v : BitVec 64) : (writeGpr s r v).trapped = s.trapped := by
  unfold writeGpr; split <;> rfl
private theorem writeGprSp_trap_eq (s : ArmState) (r : Reg) (v : BitVec 64) : (writeGprSp s r v).trapped = s.trapped := by
  unfold writeGprSp; split <;> rfl

/-! ### Adversarial Speculative Semantics for Binary Verification (`VeriSpecState`) -/

/-- Read-only hostcall jump table mapped at `x23` (`HOSTCALL_TABLE_REG`), indexed by 12-bit slot. -/
abbrev HostcallTable := BitVec 12 → BitVec 64

/--
Adversarial speculative execution state for Zero-TCB binary verification:
Tracks architectural state, speculation and CSDB synchronization. The traces record
each scalar memory address (two per pair), fetched word and hostcall target in order.
-/
structure VeriSpecState where
  arch          : ArmState
  speculating   : Bool
  csdbSynced    : Bool
  memTrace      : List (BitVec 64)
  execWords     : List (BitVec 32)
  hostcallTrace : List (BitVec 64)

/--
Single adversarial speculative step on `VeriSpecState` with read-only hostcall table `hostcalls`:
- On `B.cond`: when `mispredict && taken`, the adversary forces fallthrough (`pc + 4`).
- On `CSDB`: sets `csdbSynced := true`.
- `stepVeriSpec` records the memory footprint uniformly from the pre-step state.
- On hostcall table load `ldr x16, [x23, #imm12]`: reads `hostcalls imm12` from the hardware
  read-only hostcall table page mapped at `x23` into `x16`.
- On `BLR rn`: records target PC `readGpr st.arch rn` in `hostcallTrace` and executes `BLR`
  (setting `btiActive := true` and `LR := pc + 4`).
- On EVERY decoded instruction: appends the raw fetched `word : BitVec 32` to `execWords`.
-/
private def stepCore (hostcalls : HostcallTable) (mispredict : Bool) (st : VeriSpecState) :
    Option VeriSpecState :=
  match st.arch.trapped with
  | some _ => none
  | none =>
    match st.arch.code st.arch.pc with
    | none => none
    | some word =>
      match decode word with
      | none => none
      | some inst =>
        if st.arch.btiActive then
          match inst with
          | .btiC =>
            some { st with
              arch := { st.arch with pc := st.arch.pc + 4#64, btiActive := false },
              execWords := st.execWords ++ [word] }
          | _ => none
        else
          match inst with
          | .bCond cond imm19 =>
            let taken := cond.eval st.arch.nzcv
            if mispredict && taken then
              some { st with
                arch := { st.arch with pc := st.arch.pc + 4#64 },
                speculating := true,
                csdbSynced := false,
                execWords := st.execWords ++ [word] }
            else
              let tgt := if taken then st.arch.pc + branchOff19 imm19 else st.arch.pc + 4#64
              some { st with
                arch := { st.arch with pc := tgt },
                execWords := st.execWords ++ [word] }
          | .csdb =>
            some { st with
              arch := { st.arch with pc := st.arch.pc + 4#64 },
              csdbSynced := true,
              execWords := st.execWords ++ [word] }
          | .ldrReg64 rt rn rm =>
            let addr := readGprSp st.arch rn + readGpr st.arch rm
            let arch' := { writeGpr st.arch rt (load64 st.arch.mem addr) with pc := st.arch.pc + 4#64 }
            some { st with
              arch := arch',
              execWords := st.execWords ++ [word] }
          | .strReg64 rt rn rm =>
            let addr := readGprSp st.arch rn + readGpr st.arch rm
            let arch' := { st.arch with mem := store64 st.arch.mem addr (readGpr st.arch rt),
                                        pc := st.arch.pc + 4#64 }
            some { st with
              arch := arch',
              execWords := st.execWords ++ [word] }
          | .ldrImm64 rt rn imm12 =>
            let val :=
              if rt == HOSTCALL_SCRATCH_REG && rn == HOSTCALL_TABLE_REG then
                hostcalls imm12
              else
                load64 st.arch.mem (readGprSp st.arch rn + (imm12.zeroExtend 64 <<< 3))
            let arch' := { writeGpr st.arch rt val with pc := st.arch.pc + 4#64 }
            some { st with arch := arch', execWords := st.execWords ++ [word] }
          | .blr rn =>
            let tgt := readGpr st.arch rn
            let arch' := { writeGpr st.arch LR_REG (st.arch.pc + 4#64) with
                           pc := tgt, btiActive := true }
            some { st with
              arch := arch',
              execWords := st.execWords ++ [word],
              hostcallTrace := st.hostcallTrace ++ [tgt] }
          | other =>
            match execInst other st.arch with
            | none => none
            | some arch' =>
              some { st with arch := arch', execWords := st.execWords ++ [word] }

private theorem stepCore_frame (hostcalls : HostcallTable) (m : Bool) (st st' : VeriSpecState)
    (w : BitVec 32) (inst : ArmInst) (hd : decode w = some inst)
    (hf : st.arch.code st.arch.pc = some w) (top d : Nat)
    (hs : st.arch.sp.toNat + d = top) (ht : top < 2 ^ 64)
    (hok : frameOpOK d inst = true) (hn : frameNext d inst ≤ top)
    (he : stepCore hostcalls m st = some st') : st'.arch.sp.toNat + frameNext d inst = top := by
  simp only [stepCore, hf, hd] at he
  split at he
  · contradiction
  split at he
  · split at he
    · cases he
      exact hs
    · contradiction
  split at he
  · split at he <;> cases he <;> exact hs
  · cases he
    exact hs
  · cases he
    simp only [frameNext, frame_writeGpr, hs]
  · cases he
    exact hs
  · cases he
    simp only [frameNext, frame_writeGpr, hs]
  · cases he
    simp only [frameNext, frame_writeGpr, hs]
  · split at he
    · contradiction
    · rename_i arch' hexec
      cases he
      exact execInst_frame st.arch arch' inst top d hs ht hok hn hexec

/-- Record both addresses of pair transfers, including writeback forms, before
the architectural step changes either the base or the destination registers. -/
def stepVeriSpec (hostcalls : HostcallTable) (mispredict : Bool) (st : VeriSpecState) :
    Option VeriSpecState := do
  let w ← st.arch.code st.arch.pc
  let inst ← decode w
  let next ← stepCore hostcalls mispredict st
  return { next with memTrace := st.memTrace ++ memAccessAddrs st.arch inst }

/-- Run an adversarial speculative schedule `mispredicts : List Bool`. -/
def stepsVeriSpec (hostcalls : HostcallTable) : List Bool → VeriSpecState → Option VeriSpecState
  | [], st => some st
  | m :: ms, st =>
    match stepVeriSpec hostcalls m st with
    | none => none
    | some st' => stepsVeriSpec hostcalls ms st'

/-! ### Helper Bitvector Bounds for Slice Containment -/

private theorem mask_and_lt_pow2 (off : BitVec 64) (k : Nat) (hk : k < 64) :
    (off &&& (((1#64 : BitVec 64) <<< k) - 1#64)).toNat < 2 ^ k := by
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hlt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have hshl : ((1#64 : BitVec 64) <<< k).toNat = 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, h1, Nat.one_mul, Nat.mod_eq_of_lt hlt]
  have hmask : (((1#64 : BitVec 64) <<< k) - 1#64).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, hshl, h1]; omega
  rw [BitVec.toNat_and, hmask]
  have heq : off.toNat % 2 ^ k = off.toNat &&& (2 ^ k - 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_comm]
  rw [← heq]
  exact Nat.mod_lt off.toNat (by omega)

private theorem base_add_off_in_slice (base off : BitVec 64) (k : Nat)
    (hbound : base.toNat + 2 ^ k ≤ 2 ^ 64) (hoff : off.toNat < 2 ^ k) :
    base.toNat ≤ (base + off).toNat ∧ (base + off).toNat < base.toNat + 2 ^ k := by
  have hsum : base.toNat + off.toNat < 2 ^ 64 := by omega
  have hadd : (base + off).toNat = base.toNat + off.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum]
  rw [hadd]
  exact ⟨Nat.le_add_right _ _, by omega⟩

/-! ### Inductive Speculative Safety Invariant for `verifyAarch64Blob` -/

/-- `words[i]` decodes to a tenant slice load/store with offset register `rm`. -/
def tenantMemAt (words : List (BitVec 32)) (i : Nat) (rm : Reg) : Prop :=
  match words[i]? with
  | none => False
  | some w =>
    match decode w with
    | none => False
    | some inst => tenantMemOffReg inst = some rm

/-- `words[i]` is a verified `x23` hostcall `blr x16` whose preceding word loads slot `imm12`. -/
def hostcallBlrSlotAt (words : List (BitVec 32)) (i : Nat) (imm12 : BitVec 12) : Prop :=
  1 ≤ i ∧ isVerifiedHostcallBlrAt words i = true ∧
  ∃ w0, words[i - 1]? = some w0 ∧
    decode w0 = some (.ldrImm64 HOSTCALL_SCRATCH_REG HOSTCALL_TABLE_REG imm12)

/-- Guard-entry invariant at word index `i` of a verified blob. -/
def GuardInv (words : List (BitVec 32)) (hostcalls : HostcallTable) (len : BitVec 64) (k : Nat)
    (i : Nat) (st : VeriSpecState) : Prop :=
  (∀ rm, tenantMemAt words i rm →
    isMaskGuardedAt words i rm = true → (readGpr st.arch rm).toNat < 2 ^ k) ∧
  (∀ rm, tenantMemAt words i rm →
    isSlhGuardedAt words i rm = true → (readGpr st.arch rm).toNat < len.toNat ∧ st.csdbSynced = true) ∧
  (∀ rm, tenantMemAt words (i + 1) rm →
    isSlhGuardedAt words (i + 1) rm = true → (readGpr st.arch rm).toNat < len.toNat) ∧
  (∀ rm, tenantMemAt words (i + 2) rm →
    isSlhGuardedAt words (i + 2) rm = true →
    Cond.eval .lo st.arch.nzcv = decide ((readGpr st.arch rm).toNat < len.toNat)) ∧
  (∀ rm, tenantMemAt words (i + 3) rm →
    isSlhGuardedAt words (i + 3) rm = true →
    Cond.eval .lo st.arch.nzcv = decide ((readGpr st.arch rm).toNat < len.toNat)) ∧
  (∀ imm12, hostcallBlrSlotAt words i imm12 →
    readGpr st.arch HOSTCALL_SCRATCH_REG = hostcalls imm12)

/-- Possible addresses of an issued memory operation, in bytes. -/
def VerifiedAddr (base hostcallBase : BitVec 64) (k top : Nat) (a : BitVec 64) : Prop :=
  (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + 2 ^ k) ∨
  (top - MAX_SFI_FRAME_BYTES ≤ a.toNat ∧ a.toNat < top) ∨
  (hostcallBase.toNat ≤ a.toNat ∧ a.toNat < hostcallBase.toNat + 8 * HOSTCALL_TABLE_SLOTS)

/-- Full inductive speculative isolation invariant over `VeriSpecState`. -/
def VeriSpecInv (words : List (BitVec 32)) (hostcalls : HostcallTable)
    (basePc hostRetPc hostcallBase base mask len : BitVec 64) (k : Nat)
    (st : VeriSpecState) : Prop :=
  st.arch.code = loadCode basePc words ∧
  readGpr st.arch HOSTCALL_TABLE_REG = hostcallBase ∧
  readGpr st.arch SLICE_BASE_REG = base ∧
  readGpr st.arch SLICE_MASK_REG = mask ∧
  readGpr st.arch SLICE_LEN_REG = len ∧
  (readGpr st.arch LR_REG = hostRetPc ∨ st.arch.code st.arch.pc = none) ∧
  (∀ w, w ∈ st.execWords →
    isSvcWord w = false ∧ isMrsWord w = false ∧
    ∃ inst, decode w = some inst ∧
      (isForbiddenInst inst = false ∨ inst = .blr HOSTCALL_SCRATCH_REG)) ∧
  (∀ tgt, tgt ∈ st.hostcallTrace → ∃ slot : BitVec 12, slot.toNat < HOSTCALL_TABLE_SLOTS ∧ tgt = hostcalls slot) ∧
  (∀ i, i < words.length → st.arch.pc = basePc + BitVec.ofNat 64 (4 * i) →
    GuardInv words hostcalls len k i st)

/-- Any target index `j` with `isGuardInterior words j = false` vacuously satisfies `GuardInv`. -/
private theorem guardInv_of_not_interior (words : List (BitVec 32)) (hostcalls : HostcallTable)
    (len : BitVec 64) (k : Nat)
    (j : Nat) (st : VeriSpecState) (hnot : isGuardInterior words j = false) :
    GuardInv words hostcalls len k j st := by
  simp only [isGuardInterior, Bool.or_eq_false_iff] at hnot
  rcases hnot with ⟨⟨⟨⟨⟨⟨_, _⟩, hhc⟩, hm0⟩, hs1⟩, hs2⟩, hs3⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rm hrm _
    unfold tenantMemAt at hrm
    cases hw : words[j]? with
    | none => simp [hw] at hrm
    | some w =>
      cases hd : decode w with
      | none => simp [hw, hd] at hrm
      | some inst =>
        simp only [hw, hd] at hrm hm0
        simp [hrm] at hm0
  · intro rm hrm _
    unfold tenantMemAt at hrm
    cases hw : words[j]? with
    | none => simp [hw] at hrm
    | some w =>
      cases hd : decode w with
      | none => simp [hw, hd] at hrm
      | some inst =>
        simp only [hw, hd] at hrm hm0
        simp [hrm] at hm0
  · intro rm hrm hslh
    unfold tenantMemAt at hrm
    cases hw : words[j + 1]? with
    | none => simp [hw] at hrm
    | some w =>
      cases hd : decode w with
      | none => simp [hw, hd] at hrm
      | some inst =>
        simp only [hw, hd] at hrm hs1
        simp [hrm, hslh] at hs1
  · intro rm hrm hslh
    unfold tenantMemAt at hrm
    cases hw : words[j + 2]? with
    | none => simp [hw] at hrm
    | some w =>
      cases hd : decode w with
      | none => simp [hw, hd] at hrm
      | some inst =>
        simp only [hw, hd] at hrm hs2
        simp [hrm, hslh] at hs2
  · intro rm hrm hslh
    unfold tenantMemAt at hrm
    cases hw : words[j + 3]? with
    | none => simp [hw] at hrm
    | some w =>
      cases hd : decode w with
      | none => simp [hw, hd] at hrm
      | some inst =>
        simp only [hw, hd] at hrm hs3
        simp [hrm, hslh] at hs3
  · intro imm12 hslot
    unfold hostcallBlrSlotAt at hslot
    rw [hhc] at hslot
    cases hslot.2.1

private theorem pc_idx_unique (basePc : BitVec 64) (n i j : Nat)
    (hfit : 4 * n < 2 ^ 64) (hi : i < n) (hj : j < n)
    (heq : basePc + BitVec.ofNat 64 (4 * i) = basePc + BitVec.ofNat 64 (4 * j)) :
    i = j := by
  have hsub : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * j) := bitvec_add_left_cancel heq
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

private theorem isSlhGuardedAt_elim (words : List (BitVec 32)) (j : Nat) (rm : Reg)
    (h : isSlhGuardedAt words j rm = true) :
    4 ≤ j ∧
    ∃ w0 w1 w2 w3 trapOff,
      words[j - 4]? = some w0 ∧ decode w0 = some (.subsReg XZR rm SLICE_LEN_REG) ∧
      words[j - 3]? = some w1 ∧ decode w1 = some (.bCond .hs trapOff) ∧
      words[j - 2]? = some w2 ∧ decode w2 = some (.csel rm rm XZR .lo) ∧
      words[j - 1]? = some w3 ∧ decode w3 = some .csdb := by
  unfold isSlhGuardedAt at h
  split at h
  · rename_i h4
    cases hw0 : words[j - 4]? with
    | none => simp [hw0] at h
    | some w0 =>
      cases hw1 : words[j - 3]? with
      | none => simp [hw0, hw1] at h
      | some w1 =>
        cases hw2 : words[j - 2]? with
        | none => simp [hw0, hw1, hw2] at h
        | some w2 =>
          cases hw3 : words[j - 1]? with
          | none => simp [hw0, hw1, hw2, hw3] at h
          | some w3 =>
            simp only [hw0, hw1, hw2, hw3] at h
            cases hd0 : decode w0 with
            | none => simp [hd0] at h
            | some i0 =>
              cases hd1 : decode w1 with
              | none => simp [hd0, hd1] at h
              | some i1 =>
                cases hd2 : decode w2 with
                | none => simp [hd0, hd1, hd2] at h
                | some i2 =>
                  cases hd3 : decode w3 with
                  | none => simp [hd0, hd1, hd2, hd3] at h
                  | some i3 =>
                    simp only [hd0, hd1, hd2, hd3] at h
                    cases i0 with
                    | subsReg rd rn rl =>
                      cases i1 with
                      | bCond c1 t1 =>
                        cases c1 with
                        | hs =>
                          cases i2 with
                          | csel cd cn cm c2 =>
                            cases c2 with
                            | lo =>
                              cases i3 with
                              | csdb =>
                                simp only [Bool.and_eq_true, beq_iff_eq] at h
                                rcases h with ⟨⟨⟨⟨⟨hrd, hrn⟩, hrl⟩, hcd⟩, hcn⟩, hcm⟩
                                subst hrd; subst hrn; subst hrl; subst hcd; subst hcn; subst hcm
                                exact ⟨h4, w0, w1, w2, w3, t1, rfl, hd0, rfl, hd1, rfl, hd2, rfl, hd3⟩
                              | _ => simp at h
                            | _ => simp at h
                          | _ => simp at h
                        | _ => simp at h
                      | _ => simp at h
                    | _ => simp at h
  · cases h

private theorem isVerifiedHostcallBlrAt_elim (words : List (BitVec 32)) (i : Nat)
    (h : isVerifiedHostcallBlrAt words i = true) :
    1 ≤ i ∧
    ∃ w0 w1 imm12,
      words[i - 1]? = some w0 ∧
      decode w0 = some (.ldrImm64 HOSTCALL_SCRATCH_REG HOSTCALL_TABLE_REG imm12) ∧
      words[i]? = some w1 ∧
      decode w1 = some (.blr HOSTCALL_SCRATCH_REG) ∧
      imm12.toNat < HOSTCALL_TABLE_SLOTS := by
  simp only [isVerifiedHostcallBlrAt, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hge1, hstart⟩
  unfold isHostcallTrampolineStart at hstart
  have hsub : i - 1 + 1 = i := by omega
  rw [hsub] at hstart
  cases hw0 : words[i - 1]? with
  | none => simp [hw0] at hstart
  | some w0 =>
    cases hw1 : words[i]? with
    | none => simp [hw0, hw1] at hstart
    | some w1 =>
      simp only [hw0, hw1] at hstart
      cases hd0 : decode w0 with
      | none => simp [hd0] at hstart
      | some i0 =>
        cases hd1 : decode w1 with
        | none => simp [hd0, hd1] at hstart
        | some i1 =>
          simp only [hd0, hd1] at hstart
          cases i1 with
          | blr rcall =>
            cases i0 with
            | ldrImm64 rt rn imm12 =>
              simp only [isHostcallLoadInst, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hstart
              rcases hstart with ⟨⟨⟨hrt, hrn⟩, hslot⟩, hrc⟩
              subst hrt; subst hrn; subst hrc
              exact ⟨hge1, w0, w1, imm12, rfl, hd0, rfl, hd1, hslot⟩
            | _ => simp [isHostcallLoadInst] at hstart
          | _ => simp at hstart

/-- Helper: extract every clause of `checkInstAt words i = true`. -/
private theorem checkInstAt_elim (words : List (BitVec 32)) (i : Nat) (hi : i < words.length)
    (hc : checkInstAt words i = true) :
    let w := words[i]
    isSvcWord w = false ∧ isMrsWord w = false ∧
    ∃ inst, decode w = some inst ∧
      isForbiddenInstAt words i inst = false ∧
      isAllowedMemAt words i inst = true ∧
      ((writtenGprs inst).any isPinnedAbiReg = true → isVerifiedHostcallBlrAt words i = true) ∧
      ((writtenGprs inst).any (· == FUEL_REG) = true → isFuelCheckStart words i = true) ∧
      isVerifiedTenantMemAt words i = true ∧
      (∀ d, branchDelta inst = some d →
        let tgt : Int := (i : Int) + d
        0 ≤ tgt ∧ tgt < (words.length : Int) ∧
        isGuardInterior words tgt.toNat = false ∧
        (d ≤ 0 → 2 ≤ i ∧ isFuelCheckStart words (i - 2) = true)) := by
  simp only [checkInstAt, List.getElem?_eq_getElem hi] at hc
  split at hc
  · cases hc
  · rename_i hsm
    have hsm_f : (isSvcWord words[i] || isMrsWord words[i]) = false := Bool.eq_false_iff.mpr hsm
    simp only [Bool.or_eq_false_iff] at hsm_f
    cases hd : decode words[i] with
    | none => simp [hd] at hc
    | some inst =>
      simp only [hd] at hc
      split at hc
      · cases hc
      · rename_i hforb
        have hforb_f : isForbiddenInstAt words i inst = false := Bool.eq_false_iff.mpr hforb
        split at hc
        · cases hc
        · rename_i hstk
          have hstk_t : isAllowedMemAt words i inst = true := by
            cases h : isAllowedMemAt words i inst <;> simp_all
          split at hc
          · cases hc
          · rename_i hpin
            have hpin_imp : (writtenGprs inst).any isPinnedAbiReg = true → isVerifiedHostcallBlrAt words i = true := by
              intro hw
              cases hhc : isVerifiedHostcallBlrAt words i with
              | true => rfl
              | false => simp [hw, hhc] at hpin
            split at hc
            · cases hc
            · rename_i hfuel
              have hfuel_imp : (writtenGprs inst).any (· == FUEL_REG) = true → isFuelCheckStart words i = true := by
                intro hw
                cases hf : isFuelCheckStart words i with
                | true => rfl
                | false => simp [hw, hf] at hfuel
              split at hc
              · cases hc
              · rename_i htm
                have htm_t : isVerifiedTenantMemAt words i = true := by
                  cases h : isVerifiedTenantMemAt words i <;> simp_all
                refine ⟨hsm_f.1, hsm_f.2, inst, hd, hforb_f, hstk_t, hpin_imp, hfuel_imp, htm_t, ?_⟩
                intro d hbd
                simp only [hbd] at hc
                split at hc
                · cases hc
                · rename_i hrng
                  have hrng_t : (0 ≤ (i : Int) + d && (i : Int) + d < (words.length : Int)) = true := by
                    cases h : (0 ≤ (i : Int) + d && (i : Int) + d < (words.length : Int)) <;> simp_all
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng_t
                  split at hc
                  · cases hc
                  · rename_i hgi
                    have hgi_f : isGuardInterior words ((i : Int) + d).toNat = false := Bool.eq_false_iff.mpr hgi
                    refine ⟨hrng_t.1, hrng_t.2, hgi_f, ?_⟩
                    intro hback
                    simp only [hback, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
                    exact hc

private theorem not_mem_of_any_false {α : Type} (p : α → Bool) (xs : List α)
    (hany : xs.any p = false) (x : α) (hpx : p x = true) : x ∉ xs := by
  intro hmem
  have := List.any_eq_true.mpr ⟨x, hmem, hpx⟩
  rw [hany] at this
  cases this

private theorem pinned_regs_ne_xzr :
    HOSTCALL_TABLE_REG ≠ XZR ∧ SLICE_BASE_REG ≠ XZR ∧ SLICE_MASK_REG ≠ XZR ∧
    SLICE_LEN_REG ≠ XZR ∧ LR_REG ≠ XZR ∧ FUEL_REG ≠ XZR ∧ HOSTCALL_SCRATCH_REG ≠ XZR := by
  decide

private theorem isPinnedAbiReg_true :
    isPinnedAbiReg HOSTCALL_TABLE_REG = true ∧
    isPinnedAbiReg SLICE_BASE_REG = true ∧
    isPinnedAbiReg SLICE_MASK_REG = true ∧
    isPinnedAbiReg SLICE_LEN_REG = true ∧
    isPinnedAbiReg LR_REG = true := by
  decide

/-- Even when regions overlap, a verified table load addresses an entire in-bounds slot. -/
theorem verifyAarch64Blob_hostcall_load (words : List (BitVec 32)) (policy : VerifyPolicy)
    (hv : verifyAarch64Blob words policy = true) (i : Nat) (hi : i < words.length)
    (rt : Reg) (slot : BitVec 12)
    (hd : decode words[i] = some (.ldrImm64 rt HOSTCALL_TABLE_REG slot))
    (hostcallBase : BitVec 64)
    (hhcBound : hostcallBase.toNat + 8 * HOSTCALL_TABLE_SLOTS ≤ 2 ^ 64) :
    slot.toNat < HOSTCALL_TABLE_SLOTS ∧
    let addr := hostcallBase + (slot.zeroExtend 64 <<< 3)
    hostcallBase.toNat ≤ addr.toNat ∧ addr.toNat + 8 ≤ hostcallBase.toNat + 8 * HOSTCALL_TABLE_SLOTS := by
  obtain ⟨-, -, inst, hi', -, hm, -⟩ :=
    checkInstAt_elim words i hi (verifyAarch64Blob_instAt words policy hv i hi)
  have heq := Option.some.inj (hi'.symm.trans hd)
  subst inst
  have hne : (HOSTCALL_TABLE_REG == SP_REG) = false := rfl
  simp only [isAllowedMemAt, isStackOnlyMem, isHostcallLoadInst, hne,
    Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hm
  have hslot := hm.1.2
  have hoff : (slot.zeroExtend 64 <<< 3).toNat + 8 ≤ 8 * HOSTCALL_TABLE_SLOTS := by
    simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (show slot.toNat < 2 ^ 64 by omega)]
    have := Nat.mod_le (slot.toNat * 2 ^ 3) (2 ^ 64)
    omega
  refine ⟨hslot, ?_⟩
  dsimp only
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Classify each scalar transfer using its pre-instruction register values. -/
private theorem verified_access (words : List (BitVec 32)) (policy : VerifyPolicy)
    (hostcalls : HostcallTable) (base hostcallBase len : BitVec 64) (k top : Nat)
    (hbound : base.toNat + 2 ^ k ≤ 2 ^ 64) (hlen : len.toNat ≤ 2 ^ k)
    (hhcBound : hostcallBase.toNat + 8 * HOSTCALL_TABLE_SLOTS ≤ 2 ^ 64)
    (hv : verifyAarch64Blob words policy = true) (st : VeriSpecState)
    (i : Nat) (hi : i < words.length) (inst : ArmInst) (hd : decode words[i] = some inst)
    (hhc : readGpr st.arch HOSTCALL_TABLE_REG = hostcallBase)
    (hb : readGpr st.arch SLICE_BASE_REG = base) (hg : GuardInv words hostcalls len k i st)
    (hs : st.arch.sp.toNat + depthAt words i = top) (ht : top < 2 ^ 64)
    (ht0 : MAX_SFI_FRAME_BYTES ≤ top) (a : BitVec 64) (ha : a ∈ memAccessAddrs st.arch inst) :
    VerifiedAddr base hostcallBase k top a := by
  by_cases hstack : stackBased inst = true
  · obtain ⟨hok, hd0, hd1, _⟩ := frameFacts words policy hv i hi inst hd
    have hmem := memAccessAddrs_frame st.arch inst top (depthAt words i) hs ht hok
      (Nat.le_trans hd1 ht0) hstack a ha
    exact Or.inr (Or.inl ⟨by omega, hmem.2⟩)
  obtain ⟨-, -, inst', hd', -, hm, -, -, htm, -⟩ :=
    checkInstAt_elim words i hi (verifyAarch64Blob_instAt words policy hv i hi)
  have heq := Option.some.inj (hd'.symm.trans hd)
  subst inst'
  have hcases :
      (∃ rm, tenantMemOffReg inst = some rm ∧ a = base + readGpr st.arch rm) ∨
      (hostcallBase.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ hostcallBase.toNat + 8 * HOSTCALL_TABLE_SLOTS) := by
    cases inst <;> simp only [stackBased] at hstack <;> try contradiction
    all_goals
      simp only [isAllowedMemAt, isStackOnlyMem, isHostcallLoadInst, Bool.false_and,
        Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
      try exact absurd hm hstack
    case ldrImm64 rt rn slot =>
      obtain ⟨⟨⟨_, hrn⟩, _⟩, _⟩ := hm.resolve_left hstack
      have := beq_iff_eq.mp hrn
      subst rn
      have hsp : readGprSp st.arch HOSTCALL_TABLE_REG = hostcallBase := hhc
      simp only [memAccessAddrs, List.mem_singleton, hsp] at ha
      rw [ha]
      exact Or.inr (verifyAarch64Blob_hostcall_load words policy hv i hi rt slot hd hostcallBase hhcBound).2
    case ldrReg64 rt rn rm | strReg64 rt rn rm =>
      have := beq_iff_eq.mp hm
      subst rn
      have hsp : readGprSp st.arch SLICE_BASE_REG = base := hb
      exact Or.inl ⟨rm, by simp [tenantMemOffReg], by simpa [memAccessAddrs, hsp] using ha⟩
  rcases hcases with ⟨rm, hoff, rfl⟩ | hhost
  · have hmatch : tenantMemAt words i rm := by
      simp only [tenantMemAt, List.getElem?_eq_getElem hi, hd, hoff]
    simp only [isVerifiedTenantMemAt, List.getElem?_eq_getElem hi, hd, hoff,
      Bool.and_eq_true, Bool.or_eq_true] at htm
    apply Or.inl
    apply base_add_off_in_slice _ _ _ hbound
    rcases htm.2 with hmask | hslh
    · exact hg.1 rm hmatch hmask
    · exact Nat.lt_of_lt_of_le (hg.2.1 rm hmatch hslh).1 hlen
  · exact Or.inr (Or.inr ⟨hhost.1, by omega⟩)

/-- Non-`LR` pinned registers (`x23, x24, x25, x26`) are NEVER written by ANY verified instruction,
    including verified `x23` hostcall `blr x16` trampolines. -/
private theorem pinned_non_lr_not_written (words : List (BitVec 32)) (i : Nat) (hi : i < words.length)
    (inst : ArmInst) (hdec : decode words[i] = some inst)
    (hpin : (writtenGprs inst).any isPinnedAbiReg = true → isVerifiedHostcallBlrAt words i = true)
    (r : Reg) (hpr : isPinnedAbiReg r = true) (hneLr : r ≠ LR_REG) :
    r ∉ writtenGprs inst := by
  intro hmem
  have hany : (writtenGprs inst).any isPinnedAbiReg = true :=
    List.any_eq_true.mpr ⟨r, hmem, hpr⟩
  have hhc := hpin hany
  obtain ⟨_, _, w1, _, _, _, hw1, hd1, _⟩ := isVerifiedHostcallBlrAt_elim words i hhc
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hw1
  rw [← hw1, hdec, Option.some.injEq] at hd1
  subst hd1
  simp only [writtenGprs, List.mem_singleton] at hmem
  exact hneLr hmem

/-- A trap has no outgoing edge, even when reached before the frame is complete. -/
private theorem stepCore_brk (hostcalls : HostcallTable) (m : Bool) (st st' : VeriSpecState)
    (w : BitVec 32) (imm : BitVec 16) (hd : decode w = some (.brk imm))
    (hf : st.arch.code st.arch.pc = some w) (he : stepCore hostcalls m st = some st') :
    st'.arch.trapped ≠ none := by
  cases ht : st.arch.trapped <;> cases hb : st.arch.btiActive <;>
    simp [stepCore, hf, hd, ht, hb, execInst] at he
  subst st'
  simp

/-- A successful speculative step either traps, falls through, takes a checked direct
edge or exits via the pinned host return address or a verified hostcall. -/
private theorem stepCore_pc (words : List (BitVec 32)) (policy : VerifyPolicy)
    (hostcalls : HostcallTable) (basePc hostRetPc : BitVec 64)
    (hv : verifyAarch64Blob words policy = true) (m : Bool) (st st' : VeriSpecState)
    (i : Nat) (hi : i < words.length) (inst : ArmInst) (hd : decode words[i] = some inst)
    (hf : st.arch.code st.arch.pc = some words[i])
    (hp : st.arch.pc = basePc + BitVec.ofNat 64 (4 * i))
    (hlr : readGpr st.arch LR_REG = hostRetPc)
    (he : stepCore hostcalls m st = some st') :
    st'.arch.trapped ≠ none ∨
    (st'.arch.pc = basePc + BitVec.ofNat 64 (4 * (i + 1)) ∧ ∀ r, inst ≠ .ret r) ∨
    (∃ delta, branchDelta inst = some delta ∧
      st'.arch.pc = basePc + BitVec.ofNat 64 (4 * ((i : Int) + delta).toNat)) ∨
    st'.arch.pc = hostRetPc ∨
    (inst = .blr HOSTCALL_SCRATCH_REG ∧ st'.arch.pc = readGpr st.arch HOSTCALL_SCRATCH_REG) := by
  obtain ⟨_, _, actual, ha, hforb, _, _, _, _, hbr⟩ :=
    checkInstAt_elim words i hi (verifyAarch64Blob_instAt words policy hv i hi)
  rw [hd, Option.some.injEq] at ha
  subst actual
  have hnext : st.arch.pc + 4#64 = basePc + BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [hp, pc_step_next]
  cases ht : st.arch.trapped with
  | some _ => simp [stepCore, ht] at he
  | none =>
    simp only [stepCore, ht, hf, hd] at he
    cases hb : st.arch.btiActive with
    | true =>
      cases inst <;> simp [hb] at he
      subst st'
      exact .inr (.inl ⟨hnext, by simp⟩)
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at he
      cases inst with
      | bl _ | br _ => simp [isForbiddenInstAt] at hforb
      | blr rn =>
        simp only [isForbiddenInstAt, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hforb
        simp only [Option.some.injEq] at he
        subst st'
        rw [hforb.1]
        exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
      | ret rn =>
        simp only [isForbiddenInstAt, bne_eq_false_iff_eq] at hforb
        simp only [execInst, hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he
        subst st'
        exact .inr (.inr (.inr (.inl (by simp [hforb, hlr]))))
      | brk _ =>
        simp only [execInst, hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he
        subst st'
        exact Or.inl (by simp)
      | b imm =>
        simp only [execInst, hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he
        subst st'
        exact .inr (.inr (.inl ⟨imm.toInt, rfl,
          by dsimp only; rw [hp, pc_branch_off26 basePc i imm (hbr _ rfl).1]⟩))
      | bCond c imm =>
        dsimp only at he
        split at he <;> simp only [Option.some.injEq] at he <;> subst st'
        · exact .inr (.inl ⟨hnext, by simp⟩)
        · by_cases taken : c.eval st.arch.nzcv = true
          · exact .inr (.inr (.inl ⟨imm.toInt, rfl,
              by simp only [taken, ↓reduceIte, hp, pc_branch_off19 basePc i imm (hbr _ rfl).1]⟩))
          · exact .inr (.inl ⟨by simpa only [taken, Bool.false_eq_true, ↓reduceIte] using hnext,
              by simp⟩)
      | cbz rt imm | cbnz rt imm =>
        simp only [execInst, hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he
        subst st'
        dsimp only
        split
        · exact .inr (.inr (.inl ⟨imm.toInt, rfl,
            by rw [hp, pc_branch_off19 basePc i imm (hbr _ rfl).1]⟩))
        · exact .inr (.inl ⟨hnext, by simp⟩)
      | _ =>
        simp only [execInst, hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at he
        subst st'
        exact .inr (.inl ⟨hnext, by simp⟩)

/-- Single-step preservation of `VeriSpecInv` under ANY adversarial `mispredict : Bool`. -/
private theorem stepCore_preserves_inv
    (words : List (BitVec 32)) (policy : VerifyPolicy) (hostcalls : HostcallTable)
    (basePc hostRetPc hostcallBase base mask len : BitVec 64) (k : Nat)
    (hk : k < 64)
    (hmask : mask = ((1#64 : BitVec 64) <<< k) - 1#64)
    (hlen_pos : 0 < len.toNat)
    (hretOut : ∀ j, j < words.length → hostRetPc ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hhostcallOut : ∀ (slot : BitVec 12) (j : Nat), j < words.length →
      hostcalls slot ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hv : verifyAarch64Blob words policy = true)
    (m : Bool) (st st' : VeriSpecState)
    (hinv : VeriSpecInv words hostcalls basePc hostRetPc hostcallBase base mask len k st)
    (hstep : stepCore hostcalls m st = some st') :
    VeriSpecInv words hostcalls basePc hostRetPc hostcallBase base mask len k st' := by
  have hfit : 4 * words.length < 2 ^ 64 := by
    simp only [verifyAarch64Blob, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.2
  rcases hinv with ⟨hcode, hhcBase, hbase, hmask_r, hlen_r, hlr_or, hexecW, hhcTrace, hguard⟩
  unfold stepCore at hstep
  cases htr : st.arch.trapped with
  | some _ => simp [htr] at hstep
  | none =>
    simp only [htr] at hstep
    cases hfetch : st.arch.code st.arch.pc with
    | none => simp [hfetch] at hstep
    | some w =>
      simp only [hfetch] at hstep
      have hlr_r : readGpr st.arch LR_REG = hostRetPc := by
        rcases hlr_or with hlr | hnone
        · exact hlr
        · rw [hfetch] at hnone; cases hnone
      have hfetch' : loadCode.go basePc words st.arch.pc = some w := by
        change loadCode basePc words st.arch.pc = some w
        rw [← hcode]; exact hfetch
      obtain ⟨i, hi, hpc_i, hwi⟩ := loadCode_go_idx_of_some basePc words st.arch.pc w hfetch'
      have hwi_eq : w = words[i] := by
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hwi
        exact hwi.symm
      subst hwi_eq
      have hci := verifyAarch64Blob_instAt words policy hv i hi
      obtain ⟨hnsvc, hnmrs, inst, hdec, hforb, hmemOk, hpin, _hfuelImp, htm, hbr⟩ :=
        checkInstAt_elim words i hi hci
      simp only [hdec] at hstep
      have hnotHcBase : HOSTCALL_TABLE_REG ∉ writtenGprs inst :=
        pinned_non_lr_not_written words i hi inst hdec hpin HOSTCALL_TABLE_REG isPinnedAbiReg_true.1 (by decide)
      have hnotBase : SLICE_BASE_REG ∉ writtenGprs inst :=
        pinned_non_lr_not_written words i hi inst hdec hpin SLICE_BASE_REG isPinnedAbiReg_true.2.1 (by decide)
      have hnotMask : SLICE_MASK_REG ∉ writtenGprs inst :=
        pinned_non_lr_not_written words i hi inst hdec hpin SLICE_MASK_REG isPinnedAbiReg_true.2.2.1 (by decide)
      have hnotLen : SLICE_LEN_REG ∉ writtenGprs inst :=
        pinned_non_lr_not_written words i hi inst hdec hpin SLICE_LEN_REG isPinnedAbiReg_true.2.2.2.1 (by decide)
      have hguard_i := hguard i hi hpc_i
      have hfall_guard : ∀ (stNext : VeriSpecState),
          stNext.arch.pc = basePc + BitVec.ofNat 64 (4 * (i + 1)) →
          (∀ rm, isMaskGuardedAt words (i + 1) rm = true →
            tenantMemAt words (i + 1) rm → (readGpr stNext.arch rm).toNat < 2 ^ k) →
          (∀ rm, isSlhGuardedAt words (i + 1) rm = true →
            tenantMemAt words (i + 1) rm → (readGpr stNext.arch rm).toNat < len.toNat ∧ stNext.csdbSynced = true) →
          (∀ rm, isSlhGuardedAt words (i + 2) rm = true →
            tenantMemAt words (i + 2) rm → (readGpr stNext.arch rm).toNat < len.toNat) →
          (∀ rm, isSlhGuardedAt words (i + 3) rm = true →
            tenantMemAt words (i + 3) rm →
            Cond.eval .lo stNext.arch.nzcv = decide ((readGpr stNext.arch rm).toNat < len.toNat)) →
          (∀ rm, isSlhGuardedAt words (i + 4) rm = true →
            tenantMemAt words (i + 4) rm →
            Cond.eval .lo stNext.arch.nzcv = decide ((readGpr stNext.arch rm).toNat < len.toNat)) →
          (∀ imm12, hostcallBlrSlotAt words (i + 1) imm12 →
            readGpr stNext.arch HOSTCALL_SCRATCH_REG = hostcalls imm12) →
          ∀ j, j < words.length → stNext.arch.pc = basePc + BitVec.ofNat 64 (4 * j) →
            GuardInv words hostcalls len k j stNext := by
        intro stNext hpcNext h1 h2 h3 h4 h5 h6 j hj hpcj
        have hjeq : j = i + 1 := by
          have : i + 1 < words.length ∨ i + 1 = words.length := by omega
          rcases this with hlt | heq_len
          · exact (pc_idx_unique basePc words.length (i + 1) j hfit hlt hj (hpcNext.symm.trans hpcj)).symm
          · exfalso
            have hsub : BitVec.ofNat 64 (4 * (i + 1)) = BitVec.ofNat 64 (4 * j) :=
              bitvec_add_left_cancel (hpcNext.symm.trans hpcj)
            have hnat := congrArg BitVec.toNat hsub
            simp only [BitVec.toNat_ofNat] at hnat
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
            omega
        subst hjeq
        exact ⟨fun rm hr hm => h1 rm hm hr, fun rm hr hs => h2 rm hs hr,
               fun rm hr hs => h3 rm hs hr, fun rm hr hs => h4 rm hs hr,
               fun rm hr hs => h5 rm hs hr, h6⟩
      have hinst_allowed : isForbiddenInst inst = false ∨ inst = .blr HOSTCALL_SCRATCH_REG := by
        cases inst with
        | br _ => simp [isForbiddenInstAt] at hforb
        | bl _ => simp [isForbiddenInstAt] at hforb
        | blr rn =>
          simp only [isForbiddenInstAt, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hforb
          exact Or.inr (congrArg ArmInst.blr hforb.1)
        | ret rn =>
          simp only [isForbiddenInstAt] at hforb
          exact Or.inl hforb
        | _ => exact Or.inl rfl
      have hexecW_push : ∀ w', w' ∈ st.execWords ++ [words[i]] →
          isSvcWord w' = false ∧ isMrsWord w' = false ∧
          ∃ inst', decode w' = some inst' ∧
            (isForbiddenInst inst' = false ∨ inst' = .blr HOSTCALL_SCRATCH_REG) := by
        intro w' hw'
        simp only [List.mem_append, List.mem_singleton] at hw'
        rcases hw' with old | rfl
        · exact hexecW w' old
        · exact ⟨hnsvc, hnmrs, inst, hdec, hinst_allowed⟩
      have hmask_at_i : ∀ rm, isMaskGuardedAt words (i + 1) rm = true →
          ∃ a b, inst = .andReg rm a b ∧ (a = SLICE_MASK_REG ∨ b = SLICE_MASK_REG) := by
        intro rm hm
        simp only [isMaskGuardedAt, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel,
          List.getElem?_eq_getElem hi, hdec] at hm
        cases inst with
        | andReg rd rn rmask =>
          simp only [masksOffset, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
          exact ⟨rn, rmask, by rw [hm.1], hm.2⟩
        | _ => simp [masksOffset] at hm
      have hslh1_at_i : ∀ rm, isSlhGuardedAt words (i + 1) rm = true → inst = .csdb := by
        intro rm hs
        obtain ⟨_, _, _, _, w3, _, _, _, _, _, _, _, hw3, hd3⟩ := isSlhGuardedAt_elim words (i + 1) rm hs
        have hsub : i + 1 - 1 = i := by omega
        rw [hsub, List.getElem?_eq_getElem hi, Option.some.injEq] at hw3
        rw [← hw3, hdec, Option.some.injEq] at hd3
        exact hd3
      have hslh2_at_i : ∀ rm, isSlhGuardedAt words (i + 2) rm = true → inst = .csel rm rm XZR .lo := by
        intro rm hs
        obtain ⟨_, _, _, w2, _, _, _, _, _, _, hw2, hd2, _, _⟩ := isSlhGuardedAt_elim words (i + 2) rm hs
        have hsub : i + 2 - 2 = i := by omega
        rw [hsub, List.getElem?_eq_getElem hi, Option.some.injEq] at hw2
        rw [← hw2, hdec, Option.some.injEq] at hd2
        exact hd2
      have hslh3_at_i : ∀ rm, isSlhGuardedAt words (i + 3) rm = true → ∃ t, inst = .bCond .hs t := by
        intro rm hs
        obtain ⟨_, _, w1, _, _, t, _, _, hw1, hd1, _, _, _, _⟩ := isSlhGuardedAt_elim words (i + 3) rm hs
        have hsub : i + 3 - 3 = i := by omega
        rw [hsub, List.getElem?_eq_getElem hi, Option.some.injEq] at hw1
        rw [← hw1, hdec, Option.some.injEq] at hd1
        exact ⟨t, hd1⟩
      have hslh4_at_i : ∀ rm, isSlhGuardedAt words (i + 4) rm = true → inst = .subsReg XZR rm SLICE_LEN_REG := by
        intro rm hs
        obtain ⟨_, w0, _, _, _, _, hw0, hd0, _, _, _, _, _, _⟩ := isSlhGuardedAt_elim words (i + 4) rm hs
        have hsub : i + 4 - 4 = i := by omega
        rw [hsub, List.getElem?_eq_getElem hi, Option.some.injEq] at hw0
        rw [← hw0, hdec, Option.some.injEq] at hd0
        exact hd0
      have hhcSlot_at_i : ∀ imm12, hostcallBlrSlotAt words (i + 1) imm12 →
          inst = .ldrImm64 HOSTCALL_SCRATCH_REG HOSTCALL_TABLE_REG imm12 := by
        intro imm12 hslot
        rcases hslot with ⟨_, _, w0, hw0, hd0⟩
        have hsub : i + 1 - 1 = i := by omega
        rw [hsub, List.getElem?_eq_getElem hi, Option.some.injEq] at hw0
        rw [← hw0, hdec, Option.some.injEq] at hd0
        exact hd0
      split at hstep
      · cases inst with
        | btiC =>
          simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨hcode, hhcBase, hbase, hmask_r, hlen_r, Or.inl hlr_r, hexecW_push, hhcTrace, ?_⟩
          apply hfall_guard _ (by rw [hpc_i, pc_step_next])
          · intro rm hm _; obtain ⟨_, _, h, _⟩ := hmask_at_i rm hm; cases h
          · intro rm hs _; cases hslh1_at_i rm hs
          · intro rm hs _; cases hslh2_at_i rm hs
          · intro rm hs _; obtain ⟨_, h⟩ := hslh3_at_i rm hs; cases h
          · intro rm hs _; cases hslh4_at_i rm hs
          · intro imm12 hslot; cases hhcSlot_at_i imm12 hslot
        | _ => simp at hstep
      · rename_i hbtiF
        have hbf : st.arch.btiActive = false := Bool.eq_false_iff.mpr hbtiF
        split at hstep
        next cond imm19 =>
          have hbd := hbr imm19.toInt rfl
          split at hstep
          · simp only [Option.some.injEq] at hstep; subst hstep
            refine ⟨hcode, hhcBase, hbase, hmask_r, hlen_r, Or.inl hlr_r, hexecW_push, hhcTrace, ?_⟩
            apply hfall_guard _ (by rw [hpc_i, pc_step_next])
            · intro rm hm _; obtain ⟨_, _, h, _⟩ := hmask_at_i rm hm; cases h
            · intro rm hs _; cases hslh1_at_i rm hs
            · intro rm hs _; cases hslh2_at_i rm hs
            · intro rm hs hrm; exact hguard_i.2.2.2.2.1 rm hrm hs
            · intro rm hs _; cases hslh4_at_i rm hs
            · intro imm12 hslot; cases hhcSlot_at_i imm12 hslot
          · simp only [Option.some.injEq] at hstep; subst hstep
            refine ⟨hcode, hhcBase, hbase, hmask_r, hlen_r, Or.inl hlr_r, hexecW_push, hhcTrace, ?_⟩
            by_cases htk : cond.eval st.arch.nzcv = true
            · simp only [htk, ↓reduceIte]
              intro j hj hpcj
              have hpc_tgt : st.arch.pc + branchOff19 imm19 =
                  basePc + BitVec.ofNat 64 (4 * ((i : Int) + imm19.toInt).toNat) := by
                rw [hpc_i]; exact pc_branch_off19 basePc i imm19 hbd.1
              have hjeq : j = ((i : Int) + imm19.toInt).toNat :=
                (pc_idx_unique basePc words.length _ j hfit (by omega) hj (hpc_tgt.symm.trans hpcj)).symm
              subst hjeq
              exact guardInv_of_not_interior words hostcalls len k _ _ hbd.2.2.1
            · have htkf : cond.eval st.arch.nzcv = false := Bool.eq_false_iff.mpr htk
              apply hfall_guard _ (by simp only [htkf, Bool.false_eq_true, ↓reduceIte]; rw [hpc_i, pc_step_next])
              · intro rm hm _; obtain ⟨_, _, h, _⟩ := hmask_at_i rm hm; cases h
              · intro rm hs _; cases hslh1_at_i rm hs
              · intro rm hs _; cases hslh2_at_i rm hs
              · intro rm hs hrm; exact hguard_i.2.2.2.2.1 rm hrm hs
              · intro rm hs _; cases hslh4_at_i rm hs
              · intro imm12 hslot; cases hhcSlot_at_i imm12 hslot
        next =>
          simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨hcode, hhcBase, hbase, hmask_r, hlen_r, Or.inl hlr_r, hexecW_push, hhcTrace, ?_⟩
          apply hfall_guard _ (by rw [hpc_i, pc_step_next])
          · intro rm hm _; obtain ⟨_, _, h, _⟩ := hmask_at_i rm hm; cases h
          · intro rm hs hrm; exact ⟨hguard_i.2.2.1 rm hrm hs, rfl⟩
          · intro rm hs _; cases hslh2_at_i rm hs
          · intro rm hs _; obtain ⟨_, h⟩ := hslh3_at_i rm hs; cases h
          · intro rm hs _; cases hslh4_at_i rm hs
          · intro imm12 hslot; cases hhcSlot_at_i imm12 hslot
        next rt rn rm =>
          simp only [Option.some.injEq] at hstep; subst hstep
          have hnotLr : LR_REG ∉ writtenGprs (.ldrReg64 rt SLICE_BASE_REG rm) := by
            intro hmem
            have hany : (writtenGprs (.ldrReg64 rt SLICE_BASE_REG rm)).any isPinnedAbiReg = true :=
              List.any_eq_true.mpr ⟨LR_REG, hmem, isPinnedAbiReg_true.2.2.2.2⟩
            obtain ⟨_, _, w1, _, _, _, hw1, hd1, _⟩ := isVerifiedHostcallBlrAt_elim words i (hpin hany)
            rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hw1
            rw [← hw1, hdec, Option.some.injEq] at hd1; cases hd1
          simp only [writtenGprs, List.mem_singleton] at hnotHcBase hnotBase hnotMask hnotLen hnotLr
          refine ⟨by simp [writeGpr_code_eq, hcode],
            by change readGpr (writeGpr st.arch rt _) HOSTCALL_TABLE_REG = hostcallBase
               rw [readGpr_writeGpr_other _ _ _ _ hnotHcBase, hhcBase],
            by change readGpr (writeGpr st.arch rt _) SLICE_BASE_REG = base
               rw [readGpr_writeGpr_other _ _ _ _ hnotBase, hbase],
            by change readGpr (writeGpr st.arch rt _) SLICE_MASK_REG = mask
               rw [readGpr_writeGpr_other _ _ _ _ hnotMask, hmask_r],
            by change readGpr (writeGpr st.arch rt _) SLICE_LEN_REG = len
               rw [readGpr_writeGpr_other _ _ _ _ hnotLen, hlen_r],
            Or.inl (by change readGpr (writeGpr st.arch rt _) LR_REG = hostRetPc
                       rw [readGpr_writeGpr_other _ _ _ _ hnotLr, hlr_r]),
            hexecW_push, hhcTrace, ?_⟩
          · apply hfall_guard _ (by rw [hpc_i, pc_step_next])
            · intro rm' hm _; obtain ⟨_, _, h, _⟩ := hmask_at_i rm' hm; cases h
            · intro rm' hs _; cases hslh1_at_i rm' hs
            · intro rm' hs _; cases hslh2_at_i rm' hs
            · intro rm' hs _; obtain ⟨_, h⟩ := hslh3_at_i rm' hs; cases h
            · intro rm' hs _; cases hslh4_at_i rm' hs
            · intro imm12 hslot; cases hhcSlot_at_i imm12 hslot
        next rt rn rm =>
          simp only [Option.some.injEq] at hstep; subst hstep
          refine ⟨hcode, hhcBase, hbase, hmask_r, hlen_r, Or.inl hlr_r, hexecW_push, hhcTrace, ?_⟩
          · apply hfall_guard _ (by rw [hpc_i, pc_step_next])
            · intro rm' hm _; obtain ⟨_, _, h, _⟩ := hmask_at_i rm' hm; cases h
            · intro rm' hs _; cases hslh1_at_i rm' hs
            · intro rm' hs _; cases hslh2_at_i rm' hs
            · intro rm' hs _; obtain ⟨_, h⟩ := hslh3_at_i rm' hs; cases h
            · intro rm' hs _; cases hslh4_at_i rm' hs
            · intro imm12 hslot; cases hhcSlot_at_i imm12 hslot
        next rt rn imm12 =>
          simp only [Option.some.injEq] at hstep; subst hstep
          have hnotLr : LR_REG ∉ writtenGprs (.ldrImm64 rt rn imm12) := by
            intro hmem
            have hany : (writtenGprs (.ldrImm64 rt rn imm12)).any isPinnedAbiReg = true :=
              List.any_eq_true.mpr ⟨LR_REG, hmem, isPinnedAbiReg_true.2.2.2.2⟩
            obtain ⟨_, _, w1, _, _, _, hw1, hd1, _⟩ := isVerifiedHostcallBlrAt_elim words i (hpin hany)
            rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hw1
            rw [← hw1, hdec, Option.some.injEq] at hd1; cases hd1
          simp only [writtenGprs, List.mem_singleton] at hnotHcBase hnotBase hnotMask hnotLen hnotLr
          refine ⟨by simp [writeGpr_code_eq, hcode],
            by change readGpr (writeGpr st.arch rt _) HOSTCALL_TABLE_REG = hostcallBase
               rw [readGpr_writeGpr_other _ _ _ _ hnotHcBase, hhcBase],
            by change readGpr (writeGpr st.arch rt _) SLICE_BASE_REG = base
               rw [readGpr_writeGpr_other _ _ _ _ hnotBase, hbase],
            by change readGpr (writeGpr st.arch rt _) SLICE_MASK_REG = mask
               rw [readGpr_writeGpr_other _ _ _ _ hnotMask, hmask_r],
            by change readGpr (writeGpr st.arch rt _) SLICE_LEN_REG = len
               rw [readGpr_writeGpr_other _ _ _ _ hnotLen, hlen_r],
            Or.inl (by change readGpr (writeGpr st.arch rt _) LR_REG = hostRetPc
                       rw [readGpr_writeGpr_other _ _ _ _ hnotLr, hlr_r]),
            hexecW_push, hhcTrace, ?_⟩
          apply hfall_guard _ (by rw [hpc_i, pc_step_next])
          · intro rm' hm _; obtain ⟨_, _, h, _⟩ := hmask_at_i rm' hm; cases h
          · intro rm' hs _; cases hslh1_at_i rm' hs
          · intro rm' hs _; cases hslh2_at_i rm' hs
          · intro rm' hs _; obtain ⟨_, h⟩ := hslh3_at_i rm' hs; cases h
          · intro rm' hs _; cases hslh4_at_i rm' hs
          · intro imm12' hslot
            have heq_ldr := hhcSlot_at_i imm12' hslot
            injection heq_ldr with hrt hrn himm
            subst rt; subst rn; subst imm12'
            dsimp only
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
            exact readGpr_writeGpr_same st.arch HOSTCALL_SCRATCH_REG (hostcalls imm12) pinned_regs_ne_xzr.2.2.2.2.2.2
        next rn =>
          simp only [Option.some.injEq] at hstep; subst hstep
          simp only [isForbiddenInstAt, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hforb
          rcases hforb with ⟨hrn_eq, hhc_at_i⟩
          subst hrn_eq
          obtain ⟨hge1, w0, _, imm12, hw0, hd0, _, _, hboundSlot⟩ := isVerifiedHostcallBlrAt_elim words i hhc_at_i
          have hslot : hostcallBlrSlotAt words i imm12 := ⟨hge1, hhc_at_i, w0, hw0, hd0⟩
          have htgt_eq : readGpr st.arch HOSTCALL_SCRATCH_REG = hostcalls imm12 :=
            hguard_i.2.2.2.2.2 imm12 hslot
          have hcode_none : (writeGpr st.arch LR_REG (st.arch.pc + 4#64)).code (readGpr st.arch HOSTCALL_SCRATCH_REG) = none := by
            rw [writeGpr_code_eq, hcode, htgt_eq]
            cases hq : loadCode basePc words (hostcalls imm12) with
            | none => rfl
            | some wq =>
              obtain ⟨j, hj, hjeq, _⟩ := loadCode_go_idx_of_some basePc words _ wq hq
              exact absurd hjeq (hhostcallOut imm12 j hj)
          refine ⟨by simp [writeGpr_code_eq, hcode],
            by change readGpr (writeGpr st.arch LR_REG (st.arch.pc + 4#64)) HOSTCALL_TABLE_REG = hostcallBase
               rw [readGpr_writeGpr_other _ _ _ _ (by decide), hhcBase],
            by change readGpr (writeGpr st.arch LR_REG (st.arch.pc + 4#64)) SLICE_BASE_REG = base
               rw [readGpr_writeGpr_other _ _ _ _ (by decide), hbase],
            by change readGpr (writeGpr st.arch LR_REG (st.arch.pc + 4#64)) SLICE_MASK_REG = mask
               rw [readGpr_writeGpr_other _ _ _ _ (by decide), hmask_r],
            by change readGpr (writeGpr st.arch LR_REG (st.arch.pc + 4#64)) SLICE_LEN_REG = len
               rw [readGpr_writeGpr_other _ _ _ _ (by decide), hlen_r],
            Or.inr hcode_none,
            hexecW_push, ?_, ?_⟩
          · intro tgt htgt
            simp only [List.mem_append, List.mem_singleton] at htgt
            rcases htgt with old | rfl
            · exact hhcTrace tgt old
            · exact ⟨imm12, hboundSlot, htgt_eq⟩
          · intro j hj hpcj
            exact absurd (htgt_eq.symm.trans hpcj) (hhostcallOut imm12 j hj)
        next hne_bc hne_csdb hne_ldr hne_str hne_ldri hne_blr =>
          cases hexec : execInst inst st.arch with
          | none => simp [hexec] at hstep
          | some arch' =>
            simp only [hexec, Option.some.injEq] at hstep; subst hstep
            have hnotLr : LR_REG ∉ writtenGprs inst := by
              intro hmem
              have hany : (writtenGprs inst).any isPinnedAbiReg = true :=
                List.any_eq_true.mpr ⟨LR_REG, hmem, isPinnedAbiReg_true.2.2.2.2⟩
              obtain ⟨_, _, w1, _, _, _, hw1, hd1, _⟩ := isVerifiedHostcallBlrAt_elim words i (hpin hany)
              rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hw1
              rw [← hw1, hdec, Option.some.injEq] at hd1
              exact hne_blr HOSTCALL_SCRATCH_REG hd1
            have hcode' : arch'.code = loadCode basePc words := (execInst_preserves_code inst st.arch arch' hexec).trans hcode
            have hhcBase' : readGpr arch' HOSTCALL_TABLE_REG = hostcallBase :=
              (execInst_preserves_unwritten_gpr inst st.arch arch' HOSTCALL_TABLE_REG pinned_regs_ne_xzr.1 hnotHcBase hexec).trans hhcBase
            have hbase' : readGpr arch' SLICE_BASE_REG = base :=
              (execInst_preserves_unwritten_gpr inst st.arch arch' SLICE_BASE_REG pinned_regs_ne_xzr.2.1 hnotBase hexec).trans hbase
            have hmask' : readGpr arch' SLICE_MASK_REG = mask :=
              (execInst_preserves_unwritten_gpr inst st.arch arch' SLICE_MASK_REG pinned_regs_ne_xzr.2.2.1 hnotMask hexec).trans hmask_r
            have hlen' : readGpr arch' SLICE_LEN_REG = len :=
              (execInst_preserves_unwritten_gpr inst st.arch arch' SLICE_LEN_REG pinned_regs_ne_xzr.2.2.2.1 hnotLen hexec).trans hlen_r
            have hlr' : readGpr arch' LR_REG = hostRetPc :=
              (execInst_preserves_unwritten_gpr inst st.arch arch' LR_REG pinned_regs_ne_xzr.2.2.2.2.1 hnotLr hexec).trans hlr_r
            refine ⟨hcode', hhcBase', hbase', hmask', hlen', Or.inl hlr', hexecW_push, hhcTrace, ?_⟩
            cases inst with
            | bCond c i19 => exact absurd rfl (hne_bc c i19)
            | csdb => exact absurd rfl hne_csdb
            | ldrReg64 rt rn rm => exact absurd rfl (hne_ldr rt rn rm)
            | strReg64 rt rn rm => exact absurd rfl (hne_str rt rn rm)
            | ldrImm64 rt rn i12 => exact absurd rfl (hne_ldri rt rn i12)
            | blr rn => exact absurd rfl (hne_blr rn)
            | b imm26 =>
              have hbd := hbr imm26.toInt rfl
              simp only [execInst, hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
              subst hexec
              intro j hj hpcj
              have hpc_tgt : st.arch.pc + branchOff26 imm26 =
                  basePc + BitVec.ofNat 64 (4 * ((i : Int) + imm26.toInt).toNat) := by
                rw [hpc_i]; exact pc_branch_off26 basePc i imm26 hbd.1
              have hjeq : j = ((i : Int) + imm26.toInt).toNat :=
                (pc_idx_unique basePc words.length _ j hfit (by omega) hj (hpc_tgt.symm.trans hpcj)).symm
              subst hjeq
              exact guardInv_of_not_interior words hostcalls len k _ _ hbd.2.2.1
            | cbz rt imm19 =>
              have hbd := hbr imm19.toInt rfl
              simp only [execInst, hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
              subst hexec
              by_cases htk : (readGpr st.arch rt == 0#64) = true
              · intro j hj hpcj
                simp only [htk, ↓reduceIte] at hpcj
                have hpc_tgt : st.arch.pc + branchOff19 imm19 =
                    basePc + BitVec.ofNat 64 (4 * ((i : Int) + imm19.toInt).toNat) := by
                  rw [hpc_i]; exact pc_branch_off19 basePc i imm19 hbd.1
                have hjeq : j = ((i : Int) + imm19.toInt).toNat :=
                  (pc_idx_unique basePc words.length _ j hfit (by omega) hj (hpc_tgt.symm.trans hpcj)).symm
                subst hjeq
                exact guardInv_of_not_interior words hostcalls len k _ _ hbd.2.2.1
              · have htkf : (readGpr st.arch rt == 0#64) = false := Bool.eq_false_iff.mpr htk
                apply hfall_guard _ (by simp only [htkf, Bool.false_eq_true, ↓reduceIte]; rw [hpc_i, pc_step_next])
                · intro rm hm _; obtain ⟨_, _, h, _⟩ := hmask_at_i rm hm; cases h
                · intro rm hs _; cases hslh1_at_i rm hs
                · intro rm hs _; cases hslh2_at_i rm hs
                · intro rm hs _; obtain ⟨_, h⟩ := hslh3_at_i rm hs; cases h
                · intro rm hs _; cases hslh4_at_i rm hs
                · intro imm12 hslot; cases hhcSlot_at_i imm12 hslot
            | cbnz rt imm19 =>
              have hbd := hbr imm19.toInt rfl
              simp only [execInst, hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
              subst hexec
              by_cases htk : (readGpr st.arch rt != 0#64) = true
              · intro j hj hpcj
                simp only [htk, ↓reduceIte] at hpcj
                have hpc_tgt : st.arch.pc + branchOff19 imm19 =
                    basePc + BitVec.ofNat 64 (4 * ((i : Int) + imm19.toInt).toNat) := by
                  rw [hpc_i]; exact pc_branch_off19 basePc i imm19 hbd.1
                have hjeq : j = ((i : Int) + imm19.toInt).toNat :=
                  (pc_idx_unique basePc words.length _ j hfit (by omega) hj (hpc_tgt.symm.trans hpcj)).symm
                subst hjeq
                exact guardInv_of_not_interior words hostcalls len k _ _ hbd.2.2.1
              · have htkf : (readGpr st.arch rt != 0#64) = false := Bool.eq_false_iff.mpr htk
                apply hfall_guard _ (by simp only [htkf, Bool.false_eq_true, ↓reduceIte]; rw [hpc_i, pc_step_next])
                · intro rm hm _; obtain ⟨_, _, h, _⟩ := hmask_at_i rm hm; cases h
                · intro rm hs _; cases hslh1_at_i rm hs
                · intro rm hs _; cases hslh2_at_i rm hs
                · intro rm hs _; obtain ⟨_, h⟩ := hslh3_at_i rm hs; cases h
                · intro rm hs _; cases hslh4_at_i rm hs
                · intro imm12 hslot; cases hhcSlot_at_i imm12 hslot
            | bl _ => simp [isForbiddenInstAt] at hforb
            | br _ => simp [isForbiddenInstAt] at hforb
            | ret rn =>
              have hrn_lr : rn = LR_REG := by
                simp only [isForbiddenInstAt, bne_eq_false_iff_eq] at hforb; exact hforb
              subst hrn_lr
              simp only [execInst, hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
              subst hexec
              intro j hj hpcj
              exact absurd (hlr_r.symm.trans hpcj) (hretOut j hj)
            | brk imm16 =>
              simp only [execInst, hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
              subst hexec
              intro j hj hpcj
              have hjeq : j = i :=
                (pc_idx_unique basePc words.length i j hfit hi hj (hpc_i.symm.trans hpcj)).symm
              subst hjeq
              exact hguard_i
            | andReg rd rn rmask =>
              simp only [execInst, hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
              subst hexec
              apply hfall_guard _ (by rw [hpc_i, pc_step_next])
              · intro rm hm hrm
                obtain ⟨a, b, heq_and, hab⟩ := hmask_at_i rm hm
                injection heq_and with hrd ha hb
                subst rd; subst a; subst b
                have hrm_ne_xzr : rm ≠ XZR := by
                  unfold tenantMemAt at hrm
                  cases hw1 : words[i + 1]? with
                  | none => simp [hw1] at hrm
                  | some w1 =>
                    simp only [hw1] at hrm
                    have hi1 : i + 1 < words.length := (List.getElem?_eq_some_iff.mp hw1).1
                    have hw1_eq : w1 = words[i + 1] := by
                      rw [List.getElem?_eq_getElem hi1, Option.some.injEq] at hw1; exact hw1.symm
                    subst hw1_eq
                    obtain ⟨_, _, _, _, _, _, _, _, htm1, _⟩ :=
                      checkInstAt_elim words (i + 1) hi1 (verifyAarch64Blob_instAt words policy hv (i + 1) hi1)
                    simp only [isVerifiedTenantMemAt, List.getElem?_eq_getElem hi1] at htm1
                    cases hd1 : decode words[i + 1] with
                    | none => simp [hd1] at hrm
                    | some inst1 =>
                      simp only [hd1] at hrm htm1
                      simp only [hrm, Bool.and_eq_true, bne_iff_ne] at htm1
                      exact htm1.1.1
                change (readGpr (writeGpr st.arch rm (readGpr st.arch rn &&& readGpr st.arch rmask)) rm).toNat < 2 ^ k
                rw [readGpr_writeGpr_same _ _ _ hrm_ne_xzr]
                rcases hab with ha | hb
                · rw [ha, hmask_r, hmask, BitVec.and_comm]
                  exact mask_and_lt_pow2 (readGpr st.arch rmask) k hk
                · rw [hb, hmask_r, hmask]
                  exact mask_and_lt_pow2 (readGpr st.arch rn) k hk
              · intro rm hs _; cases hslh1_at_i rm hs
              · intro rm hs _; cases hslh2_at_i rm hs
              · intro rm hs _; obtain ⟨_, h⟩ := hslh3_at_i rm hs; cases h
              · intro rm hs _; cases hslh4_at_i rm hs
              · intro imm12 hslot; cases hhcSlot_at_i imm12 hslot
            | subsReg rd rn rl =>
              simp only [execInst, hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
              subst hexec
              apply hfall_guard _ (by rw [hpc_i, pc_step_next])
              · intro rm hm _; obtain ⟨_, _, h, _⟩ := hmask_at_i rm hm; cases h
              · intro rm hs _; cases hslh1_at_i rm hs
              · intro rm hs _; cases hslh2_at_i rm hs
              · intro rm hs _; obtain ⟨_, h⟩ := hslh3_at_i rm hs; cases h
              · intro rm hs _
                have heq_sub := hslh4_at_i rm hs
                injection heq_sub with hrd hrn hrl
                subst rd; subst rn; subst rl
                simp only [writeGpr_xzr, hlen_r]
                have hiff := cmp_lt_unsigned_iff_lo (readGpr st.arch rm) len
                cases hc : Cond.eval .lo (addWithCarry (readGpr st.arch rm) (~~~len) true).2 with
                | true =>
                  have hlt := hiff.mp hc
                  change true = decide ((readGpr st.arch rm).toNat < len.toNat)
                  simp [hlt]
                | false =>
                  have hge : ¬ ((readGpr st.arch rm).toNat < len.toNat) := by
                    intro hlt; have := hiff.mpr hlt; rw [hc] at this; cases this
                  change false = decide ((readGpr st.arch rm).toNat < len.toNat)
                  simp [hge]
              · intro imm12 hslot; cases hhcSlot_at_i imm12 hslot
            | csel rd rn rm c =>
              simp only [execInst, hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
              subst hexec
              apply hfall_guard _ (by rw [hpc_i, pc_step_next])
              · intro rm' hm _; obtain ⟨_, _, h, _⟩ := hmask_at_i rm' hm; cases h
              · intro rm' hs _; cases hslh1_at_i rm' hs
              · intro rm' hs hrm'
                have heq_cs := hslh2_at_i rm' hs
                injection heq_cs with hrd hrn hrm2 hc2
                subst rd; subst rn; subst rm; subst c
                have hrm_ne_xzr : rm' ≠ XZR := by
                  unfold tenantMemAt at hrm'
                  cases hw2 : words[i + 2]? with
                  | none => simp [hw2] at hrm'
                  | some w2 =>
                    simp only [hw2] at hrm'
                    have hi2 : i + 2 < words.length := (List.getElem?_eq_some_iff.mp hw2).1
                    have hw2_eq : w2 = words[i + 2] := by
                      rw [List.getElem?_eq_getElem hi2, Option.some.injEq] at hw2; exact hw2.symm
                    subst hw2_eq
                    obtain ⟨_, _, _, _, _, _, _, _, htm2, _⟩ :=
                      checkInstAt_elim words (i + 2) hi2 (verifyAarch64Blob_instAt words policy hv (i + 2) hi2)
                    simp only [isVerifiedTenantMemAt, List.getElem?_eq_getElem hi2] at htm2
                    cases hd2 : decode words[i + 2] with
                    | none => simp [hd2] at hrm'
                    | some inst2 =>
                      simp only [hd2] at hrm' htm2
                      simp only [hrm', Bool.and_eq_true, bne_iff_ne] at htm2
                      exact htm2.1.1
                have hlo_eq := hguard_i.2.2.2.1 rm' hrm' hs
                change (readGpr (writeGpr st.arch rm'
                  (if Cond.eval .lo st.arch.nzcv then readGpr st.arch rm' else readGpr st.arch XZR)) rm').toNat < len.toNat
                rw [readGpr_writeGpr_same _ _ _ hrm_ne_xzr, readGpr_xzr, hlo_eq]
                by_cases hlt : (readGpr st.arch rm').toNat < len.toNat
                · simp [hlt]
                · simp [hlt, hlen_pos]
              · intro rm' hs _; obtain ⟨_, h⟩ := hslh3_at_i rm' hs; cases h
              · intro rm' hs _; cases hslh4_at_i rm' hs
              · intro imm12 hslot; cases hhcSlot_at_i imm12 hslot
            | _ =>
              simp only [execInst, hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
              subst hexec
              apply hfall_guard _ (by rw [hpc_i, pc_step_next])
              · intro rm hm _; obtain ⟨_, _, h, _⟩ := hmask_at_i rm hm; cases h
              · intro rm hs _; cases hslh1_at_i rm hs
              · intro rm hs _; cases hslh2_at_i rm hs
              · intro rm hs _; obtain ⟨_, h⟩ := hslh3_at_i rm hs; cases h
              · intro rm hs _; cases hslh4_at_i rm hs
              · intro imm12 hslot; cases hhcSlot_at_i imm12 hslot

/-- A fuel trap may be reached at any prologue depth. Only BRK can
execute at that PC, and its successor is trapped. -/
private def FrameInv (words : List (BitVec 32)) (basePc base hostcallBase : BitVec 64)
    (k top : Nat) (st : VeriSpecState) : Prop :=
  (top - MAX_SFI_FRAME_BYTES ≤ st.arch.sp.toNat ∧ st.arch.sp.toNat ≤ top) ∧
  (∀ a, a ∈ st.memTrace → VerifiedAddr base hostcallBase k top a) ∧
  (st.arch.trapped = none → ∀ i, i < words.length →
    st.arch.pc = basePc + BitVec.ofNat 64 (4*i) →
    st.arch.sp.toNat + depthAt words i = top ∨
      ∃ w imm, words[i]? = some w ∧ decode w = some (.brk imm))

private theorem step_frame_inv
    (words : List (BitVec 32)) (policy : VerifyPolicy) (hostcalls : HostcallTable)
    (basePc hostRetPc hostcallBase base mask len : BitVec 64) (k top : Nat)
    (ht : top < 2 ^ 64) (ht0 : MAX_SFI_FRAME_BYTES ≤ top)
    (hhcBound : hostcallBase.toNat + 8 * HOSTCALL_TABLE_SLOTS ≤ 2 ^ 64)
    (hbound : base.toNat + 2 ^ k ≤ 2 ^ 64) (hlen : len.toNat ≤ 2 ^ k)
    (hretOut : ∀ j, j < words.length → hostRetPc ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hhostcallOut : ∀ (slot : BitVec 12) (j : Nat), j < words.length →
      hostcalls slot ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hv : verifyAarch64Blob words policy = true)
    (m : Bool) (st next : VeriSpecState)
    (hinv : VeriSpecInv words hostcalls basePc hostRetPc hostcallBase base mask len k st)
    (hframe : FrameInv words basePc base hostcallBase k top st)
    (w : BitVec 32) (inst : ArmInst)
    (hf : st.arch.code st.arch.pc = some w) (hd : decode w = some inst)
    (he : stepCore hostcalls m st = some next) :
    FrameInv words basePc base hostcallBase k top
      { next with memTrace := st.memTrace ++ memAccessAddrs st.arch inst } := by
  have hfit : 4 * words.length < 2 ^ 64 := by
    simp only [verifyAarch64Blob, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.2
  rcases hinv with ⟨hcode, hhc, hb, _, _, hlr, _, _, hg⟩
  have htr : st.arch.trapped = none := by
    cases ht' : st.arch.trapped with
    | none => rfl
    | some _ => simp [stepCore, ht'] at he
  have hf' := hf
  rw [hcode] at hf'
  obtain ⟨i, hi, hp, hw⟩ := loadCode_go_idx_of_some basePc words st.arch.pc w hf'
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hw
  subst w
  rcases hframe with ⟨hsp, hmem, hc⟩
  rcases hc htr i hi hp with hs | ⟨w, imm, hw, hd'⟩
  · obtain ⟨hok, _, hn, hfall, hedge⟩ := frameFacts words policy hv i hi inst hd
    have hnext := stepCore_frame hostcalls m st next _ inst hd hf top _ hs ht hok (Nat.le_trans hn ht0) he
    refine ⟨by change top - MAX_SFI_FRAME_BYTES ≤ next.arch.sp.toNat ∧ next.arch.sp.toNat ≤ top; omega,
      ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h | h
      · exact hmem a h
      · exact verified_access words policy hostcalls base hostcallBase len k top hbound hlen
          hhcBound hv st i hi inst hd hhc hb (hg i hi hp) hs ht ht0 a h
    · intro hnt j hj hjpc
      change next.arch.pc = _ at hjpc
      have hl := hlr.resolve_right (by rw [hf]; simp)
      obtain ⟨_, _, inst', hd', hforb, _, _, _, _, hbr⟩ :=
        checkInstAt_elim words i hi (verifyAarch64Blob_instAt words policy hv i hi)
      rw [hd, Option.some.injEq] at hd'
      subst inst'
      rcases stepCore_pc words policy hostcalls basePc hostRetPc hv m st next i hi inst hd hf hp hl he
        with htrap | ⟨hpc, hnr⟩ | ⟨delta, hdelta, hpc⟩ | hret | ⟨hblr, hpc⟩
      · exact absurd hnt htrap
      · have heq := congrArg BitVec.toNat (bitvec_add_left_cancel (hpc.symm.trans hjpc))
        simp only [BitVec.toNat_ofNat] at heq
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
        have hj' : j = i + 1 := by omega
        left
        rw [hj', hfall hnr]
        exact hnext
      · have hbnd := hbr delta hdelta
        have hj' := pc_idx_unique basePc words.length _ j hfit (by omega) hj (hpc.symm.trans hjpc)
        subst j
        rcases hedge delta hdelta with hdepth | htrap
        · left; rw [hdepth]; exact hnext
        · exact Or.inr htrap
      · exact absurd (hret.symm.trans hjpc) (hretOut j hj)
      · subst inst
        simp only [isForbiddenInstAt, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hforb
        obtain ⟨hge, w0, _, slot, hw0, hd0, _, _, _⟩ :=
          isVerifiedHostcallBlrAt_elim words i hforb.2
        have htgt := (hg i hi hp).2.2.2.2.2 slot ⟨hge, hforb.2, w0, hw0, hd0⟩
        exact absurd (htgt.symm.trans (hpc.symm.trans hjpc)) (hhostcallOut slot j hj)
  · rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hw
    subst w
    rw [hd, Option.some.injEq] at hd'
    subst inst
    have heq := stepCore_frame hostcalls m st next _ _ hd hf st.arch.sp.toNat 0
      rfl st.arch.sp.isLt rfl (Nat.zero_le _) he
    change next.arch.sp.toNat = st.arch.sp.toNat at heq
    refine ⟨?_, ?_, fun h => absurd h (stepCore_brk hostcalls m st next _ imm hd hf he)⟩
    · change top - MAX_SFI_FRAME_BYTES ≤ next.arch.sp.toNat ∧ next.arch.sp.toNat ≤ top
      rwa [heq]
    · simpa only [memAccessAddrs, List.append_nil] using hmem

/--
Zero-TCB Speculative & Architectural Isolation (`verifyAarch64Blob_speculative_slice_isolation`):
For ANY raw `words : List (BitVec 32)` accepted by `verifyAarch64Blob words policy = true`
(no matter how `words` were generated!), executing ANY adversarial branch-misprediction schedule
`mispredicts : List Bool` from entry `basePc` guarantees:
1. ZERO `SVC` syscalls, ZERO `MRS` raw timers, ZERO unknown opcodes, ZERO unguarded indirect transfers.
2. EVERY architectural & speculative tenant memory access (`LDR`/`STR` reg-offset) stays strictly inside `[x26, x26 + 2^k)`.
3. EVERY invoked `BLR` target in `hostcallTrace` comes strictly from the pinned read-only `x23` hostcall table (`hostcalls slot`).
4. Pinned ABI registers (`x23` hostcall table, `x26` base, `x25` mask, `x24` len) are preserved identically,
   and `x30` (`LR`) equals `hostRetPc` throughout execution in tenant code.
-/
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
    (readGpr stEnd.arch LR_REG = hostRetPc ∨ stEnd.arch.code stEnd.arch.pc = none) := by
  have hfit : 4 * words.length < 2 ^ 64 := by
    simp only [verifyAarch64Blob, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.2
  have hpos : 0 < words.length := by
    simp only [verifyAarch64Blob, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.1
  -- Entry `i = 0` cannot be a tenant slice access (`isMaskGuardedAt 0 = false`, `isSlhGuardedAt 0 = false`),
  -- nor the interior of a 4-word SLH guard, nor a hostcall `blr x16` (since `!(1 ≤ 0)`).
  have hguard0 : ∀ i, i < words.length → st0.arch.pc = basePc + BitVec.ofNat 64 (4 * i) →
      GuardInv words hostcalls len k i st0 := by
    intro i hi hpci
    have hi0 : i = 0 := by
      have h0eq : basePc + BitVec.ofNat 64 (4 * 0) = basePc := by simp
      exact (pc_idx_unique basePc words.length 0 i hfit hpos hi (h0eq.trans (hpc0.symm.trans hpci))).symm
    subst hi0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro rm _ hm; simp [isMaskGuardedAt] at hm
    · intro rm _ hs; simp [isSlhGuardedAt] at hs
    · intro rm _ hs; simp [isSlhGuardedAt] at hs
    · intro rm _ hs; simp [isSlhGuardedAt] at hs
    · intro rm _ hs; simp [isSlhGuardedAt] at hs
    · intro imm12 hslot; unfold hostcallBlrSlotAt at hslot; omega
  have hinv0 : VeriSpecInv words hostcalls basePc hostRetPc hostcallBase base mask len k st0 :=
    ⟨hcode0, hhcBase0, hbase0, hmask0, hlen0, Or.inl hlr0,
     fun _ h => by simp [hexec0] at h,
     fun _ h => by simp [hhcTrace0] at h,
     hguard0⟩
  have hf0 : FrameInv words basePc base hostcallBase k st0.arch.sp.toNat st0 := by
    refine ⟨⟨Nat.sub_le _ _, Nat.le_refl _⟩, fun _ h => by simp [htrace0] at h, ?_⟩
    intro _ i hi hpci
    have h0eq : basePc + BitVec.ofNat 64 (4 * 0) = basePc := by simp
    have hi0 := pc_idx_unique basePc words.length 0 i hfit hpos hi (h0eq.trans (hpc0.symm.trans hpci))
    subst i
    left; rw [depthAt_zero, Nat.add_zero]
  let Inv := fun st => VeriSpecInv words hostcalls basePc hostRetPc hostcallBase base mask len k st ∧
    FrameInv words basePc base hostcallBase k st0.arch.sp.toNat st
  suffices ∀ (ms : List Bool) (st st' : VeriSpecState), Inv st →
      stepsVeriSpec hostcalls ms st = some st' → Inv st' by
    obtain ⟨⟨_, hc, hb, hm, hl, hr, hw, hcalls, _⟩, hsp, hmem, _⟩ :=
      this mispredicts st0 stEnd ⟨hinv0, hf0⟩ hrun
    exact ⟨hw, hmem, hsp, hcalls, hc, hb, hm, hl, hr⟩
  intro ms
  induction ms with
  | nil =>
    intro st st' hinv hr
    simp only [stepsVeriSpec, Option.some.injEq] at hr
    exact hr ▸ hinv
  | cons m rest ih =>
    intro st st' hinv hr
    simp only [stepsVeriSpec] at hr
    cases hst : stepVeriSpec hostcalls m st with
    | none => simp [hst] at hr
    | some st1 =>
      simp only [hst] at hr
      apply ih st1 st' _ hr
      cases hf : st.arch.code st.arch.pc with
      | none => simp [stepVeriSpec, hf] at hst
      | some w =>
        cases hd : decode w with
        | none => simp [stepVeriSpec, hf, hd] at hst
        | some inst =>
          cases he : stepCore hostcalls m st with
          | none => simp [stepVeriSpec, hf, he] at hst
          | some next =>
            simp [stepVeriSpec, hf, hd, he] at hst
            subst st1
            exact ⟨stepCore_preserves_inv words policy hostcalls basePc hostRetPc hostcallBase base mask len k
              hk hmask hlen_pos hretOut hhostcallOut hv m st next hinv.1 he,
              step_frame_inv words policy hostcalls basePc hostRetPc hostcallBase base mask len k
                st0.arch.sp.toNat st0.arch.sp.isLt hsp0 hhcBound hbound hlen_le hretOut hhostcallOut
                hv m st next hinv.1 hinv.2 w inst hf hd he⟩

/-! ### Zero-TCB Universal Termination Proof (`verifyAarch64Blob_terminates`) -/

/--
Architectural single step with hardware read-only hostcall table `hostcalls` mapped at `x23`.
Identical to `stepArch` for every instruction except `ldr x16, [x23, #imm12]`, which loads from
the `PROT_READ` hostcall jump table `hostcalls imm12`.
-/
def stepVeriArch (hostcalls : HostcallTable) (s : ArmState) : Option ArmState :=
  match s.trapped with
  | some _ => none
  | none =>
    match s.code s.pc with
    | none => none
    | some word =>
      match decode word with
      | none => none
      | some inst =>
        if s.btiActive then
          execInst inst s
        else
          match inst with
          | .ldrImm64 rt rn imm12 =>
            if rt == HOSTCALL_SCRATCH_REG && rn == HOSTCALL_TABLE_REG then
              some { writeGpr s HOSTCALL_SCRATCH_REG (hostcalls imm12) with pc := s.pc + 4#64 }
            else
              execInst inst s
          | _ => execInst inst s

/-- Run `n` architectural steps under hardware read-only hostcall table `hostcalls`. -/
def stepsVeriArch (hostcalls : HostcallTable) : Nat → ArmState → Option ArmState
  | 0, s => some s
  | n + 1, s =>
    match stepVeriArch hostcalls s with
    | none => none
    | some s' => stepsVeriArch hostcalls n s'

private theorem stepsVeriArch_succ (hostcalls : HostcallTable) (n : Nat) (s : ArmState) :
    stepsVeriArch hostcalls (n + 1) s = (stepVeriArch hostcalls s).bind (stepsVeriArch hostcalls n) := by
  cases h : stepVeriArch hostcalls s <;> simp [stepsVeriArch, h]

/-- `true` iff `i` is the `B.le trap` word immediately following a `SUBS x27, x27, #w`. -/
def isFuelBranch (words : List (BitVec 32)) (i : Nat) : Bool :=
  1 ≤ i && isFuelCheckStart words (i - 1)

/-- Potential bonus carried through the 3-word backedge fuel guard `[SUBS; B.le trap; backedge]`. -/
def termBonus (words : List (BitVec 32)) (i : Nat) : Nat :=
  if isFuelBranch words i then words.length + 1
  else if isBackwardBranchAt words i then words.length
  else 0

/-- Single-`Nat` strictly decreasing termination potential `Ψ(fuel, i)`. -/
def termPotential (words : List (BitVec 32)) (fuel : Nat) (i : Nat) : Nat :=
  fuel * (words.length + 2) + (words.length - i) + termBonus words i

private theorem aluImm64_false_toInt' (w : BitVec 12) :
    (aluImm64 w false).toInt = (w.toNat : Int) := by
  have hlt : w.toNat < 2 ^ 12 := w.isLt
  have hnat : (aluImm64 w false).toNat = w.toNat := by
    simp only [aluImm64, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_cond, hnat]
  have hhalf : 2 * w.toNat < 2 ^ 64 := by omega
  simp [hhalf]

private theorem isFuelTrapBranchAt_elim (words : List (BitVec 32)) (i : Nat)
    (h : isFuelTrapBranchAt words i = true) :
    ∃ (hi : i < words.length) (imm19 : BitVec 19) (trapImm : BitVec 16)
      (hnn : 0 ≤ (i : Int) + imm19.toInt) (hlt : (i : Int) + imm19.toInt < (words.length : Int)),
      decode words[i] = some (.bCond .le imm19) ∧
      decode (words[((i : Int) + imm19.toInt).toNat]'(by omega)) = some (.brk trapImm) := by
  have hi : i < words.length := by
    cases hw : words[i]? with
    | none => simp [isFuelTrapBranchAt, hw] at h
    | some _ => exact (List.getElem?_eq_some_iff.mp hw).1
  simp only [isFuelTrapBranchAt, List.getElem?_eq_getElem hi] at h
  cases hd : decode words[i] with
  | none => simp [hd] at h
  | some inst =>
    cases inst with
    | bCond c imm19 =>
      cases c with
      | le =>
        simp only [hd] at h
        split at h
        · rename_i hrng
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrng
          have htgt : ((i : Int) + imm19.toInt).toNat < words.length := by omega
          simp only [List.getElem?_eq_getElem htgt] at h
          cases hdt : decode words[((i : Int) + imm19.toInt).toNat] with
          | none => simp [hdt] at h
          | some tinst =>
            cases tinst with
            | brk trapImm =>
              exact ⟨hi, imm19, trapImm, hrng.1, hrng.2, hd, hdt⟩
            | _ => simp [hdt] at h
        · cases h
      | _ => simp [hd] at h
    | _ => simp [hd] at h

/-- Stepping from a `B.le trap` with `LE = true` and `btiActive = false` halts in 2 steps via `BRK`! -/
private theorem fuel_trap_branch_halts (words : List (BitVec 32)) (hostcalls : HostcallTable)
    (basePc : BitVec 64)
    (hfit : 4 * words.length < 2 ^ 64)
    (s : ArmState) (i : Nat)
    (hcode : s.code = loadCode basePc words)
    (htrap : s.trapped = none) (hbti : s.btiActive = false)
    (hpc : s.pc = basePc + BitVec.ofNat 64 (4 * i))
    (hftb : isFuelTrapBranchAt words i = true)
    (hle : Cond.eval .le s.nzcv = true) :
    ∃ sEnd, stepsVeriArch hostcalls 2 s = some sEnd ∧ stepVeriArch hostcalls sEnd = none := by
  obtain ⟨hi, imm19, trapImm, hnn, hlt, hdec, hdecT⟩ := isFuelTrapBranchAt_elim words i hftb
  have hfetch1 : s.code s.pc = some words[i] := by rw [hcode, hpc]; exact loadCode_at_idx basePc words hfit i hi
  let tgt := ((i : Int) + imm19.toInt).toNat
  have htgt_lt : tgt < words.length := by omega
  let s1 : ArmState := { s with pc := basePc + BitVec.ofNat 64 (4 * tgt) }
  have hstep1 : stepVeriArch hostcalls s = some s1 := by
    have hpcT : s.pc + branchOff19 imm19 = basePc + BitVec.ofNat 64 (4 * tgt) := by
      rw [hpc]; exact pc_branch_off19 basePc i imm19 hnn
    simp only [stepVeriArch, htrap, hfetch1, hdec, execInst, hbti, Bool.false_eq_true, ↓reduceIte,
      hle, hpcT, s1]
  let s2 : ArmState := { s1 with trapped := some trapImm }
  have hfetch2 : s1.code s1.pc = some words[tgt] := by
    change s.code (basePc + BitVec.ofNat 64 (4 * tgt)) = some words[tgt]
    rw [hcode]; exact loadCode_at_idx basePc words hfit tgt htgt_lt
  have ht1 : s1.trapped = none := htrap
  have hb1 : s1.btiActive = false := hbti
  have hdecT' : decode words[tgt] = some (.brk trapImm) := hdecT
  have hstep2 : stepVeriArch hostcalls s1 = some s2 := by
    simp only [stepVeriArch, ht1, hfetch2, hdecT', execInst, hb1, Bool.false_eq_true, ↓reduceIte, s2]
  refine ⟨s2, ?_, ?_⟩
  · simp only [stepsVeriArch, hstep1, hstep2]
  · simp [stepVeriArch, s2]

/-- Helper: if `words[i]` is NOT `SUBS x27, x27, #w`, then `i + 1` is NOT `isFuelBranch`. -/
private theorem not_fuelBranch_succ_of_not_start (words : List (BitVec 32)) (i : Nat)
    (h : isFuelCheckStart words i = false) : isFuelBranch words (i + 1) = false := by
  simp [isFuelBranch, h]

/-- Helper: if `i` is NOT `isFuelBranch`, then `i + 1` cannot be a verified backward branch. -/
private theorem not_backBranch_succ_of_not_fuelBranch (words : List (BitVec 32)) (policy : VerifyPolicy)
    (hv : verifyAarch64Blob words policy = true) (i : Nat)
    (h : isFuelBranch words i = false) : isBackwardBranchAt words (i + 1) = false := by
  by_cases hi1 : i + 1 < words.length
  · cases hbb : isBackwardBranchAt words (i + 1) with
    | false => rfl
    | true =>
      exfalso
      have hc := verifyAarch64Blob_instAt words policy hv (i + 1) hi1
      obtain ⟨_, _, inst, hdec, _, _, _, _, _, hbr⟩ := checkInstAt_elim words (i + 1) hi1 hc
      simp only [isBackwardBranchAt, List.getElem?_eq_getElem hi1, hdec] at hbb
      cases hbd : branchDelta inst with
      | none => simp [hbd] at hbb
      | some d =>
        simp only [hbd, decide_eq_true_eq] at hbb
        have ⟨hge2, hstart⟩ := (hbr d hbd).2.2.2 hbb
        have hsub : i + 1 - 2 = i - 1 := by omega
        have hge1 : 1 ≤ i := by omega
        rw [hsub] at hstart
        simp [isFuelBranch, hge1, hstart] at h
  · have hnone : words[i + 1]? = none := List.getElem?_eq_none (by omega)
    simp [isBackwardBranchAt, hnone]

/-- Helper: if `isGuardInterior words tgt = false`, then `termBonus words tgt = 0`. -/
private theorem termBonus_zero_of_not_interior (words : List (BitVec 32)) (tgt : Nat)
    (h : isGuardInterior words tgt = false) : termBonus words tgt = 0 := by
  simp only [isGuardInterior, Bool.or_eq_false_iff] at h
  have hfb : isFuelBranch words tgt = false := h.1.1.1.1.1.1.2
  have hbb : isBackwardBranchAt words tgt = false := h.1.1.1.1.1.2
  simp [termBonus, hfb, hbb]

/-- Core bounded termination induction on `budget : Nat` (`termPotential words F i ≤ budget`). -/
private theorem verified_terminates_aux (words : List (BitVec 32)) (policy : VerifyPolicy)
    (hostcalls : HostcallTable)
    (basePc hostRetPc : BitVec 64)
    (hretOut : ∀ j, j < words.length → hostRetPc ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hhostcallOut : ∀ (slot : BitVec 12) (j : Nat), j < words.length →
      hostcalls slot ≠ basePc + BitVec.ofNat 64 (4 * j))
    (hv : verifyAarch64Blob words policy = true) :
    ∀ (budget : Nat) (s : ArmState) (i : Nat),
      i < words.length →
      s.code = loadCode basePc words →
      readGpr s LR_REG = hostRetPc →
      s.pc = basePc + BitVec.ofNat 64 (4 * i) →
      0 ≤ (readGpr s FUEL_REG).toInt →
      (isVerifiedHostcallBlrAt words i = true → ∃ slot : BitVec 12, readGpr s HOSTCALL_SCRATCH_REG = hostcalls slot) →
      termPotential words (readGpr s FUEL_REG).toInt.toNat i ≤ budget →
      ∃ steps sEnd,
        steps ≤ budget + 2 ∧
        stepsVeriArch hostcalls steps s = some sEnd ∧
        stepVeriArch hostcalls sEnd = none := by
  have hfit : 4 * words.length < 2 ^ 64 := by
    simp only [verifyAarch64Blob, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.2
  intro budget
  induction budget with
  | zero =>
    intro s i hi _ _ _ _ _ hpot
    -- `termPotential ≥ words.length - i ≥ 1`, impossible for `budget = 0`!
    unfold termPotential at hpot; omega
  | succ b ih =>
    intro s i hi hcode hlr hpc hnn hhcReady hpot
    -- If already trapped or halted, 0 steps!
    cases htr : s.trapped with
    | some _ => exact ⟨0, s, Nat.zero_le _, rfl, by simp [stepVeriArch, htr]⟩
    | none =>
      have hfetch : s.code s.pc = some words[i] := by
        rw [hcode, hpc]; exact loadCode_at_idx basePc words hfit i hi
      have hci := verifyAarch64Blob_instAt words policy hv i hi
      obtain ⟨_, _, inst, hdec, hforb, hmemOk, hpin, hfuelImp, _, hbr⟩ := checkInstAt_elim words i hi hci
      have hnotHcBlrSucc : ∀ (hnotLdr : ∀ imm12, inst ≠ .ldrImm64 HOSTCALL_SCRATCH_REG HOSTCALL_TABLE_REG imm12),
          isVerifiedHostcallBlrAt words (i + 1) = false := by
        intro hnotLdr
        cases hhc1 : isVerifiedHostcallBlrAt words (i + 1) with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨_, w0, _, imm12, hw0, hd0, _, _⟩ := isVerifiedHostcallBlrAt_elim words (i + 1) hhc1
          have hsub : i + 1 - 1 = i := by omega
          rw [hsub, List.getElem?_eq_getElem hi, Option.some.injEq] at hw0
          rw [← hw0, hdec, Option.some.injEq] at hd0
          exact hnotLdr imm12 hd0
      -- Check `btiActive`
      cases hbti : s.btiActive with
      | true =>
        cases inst with
        | btiC =>
          let s1 : ArmState := { s with pc := basePc + BitVec.ofNat 64 (4 * (i + 1)), btiActive := false }
          have hstep1 : stepVeriArch hostcalls s = some s1 := by
            have hpc1 : s.pc + 4#64 = basePc + BitVec.ofNat 64 (4 * (i + 1)) := by rw [hpc, pc_step_next]
            simp only [stepVeriArch, htr, hfetch, hdec, execInst, hbti, ↓reduceIte, hpc1, s1]
          by_cases hi1 : i + 1 < words.length
          · have hnotStart : isFuelCheckStart words i = false := by
              simp [isFuelCheckStart, List.getElem?_eq_getElem hi, hdec, isFuelDecInst]
            have hfb1 : isFuelBranch words (i + 1) = false := not_fuelBranch_succ_of_not_start words i hnotStart
            have hbb1 : isBackwardBranchAt words (i + 1) = false := by
              by_cases hfbi : isFuelBranch words i = true
              · exfalso
                simp only [isFuelBranch, Bool.and_eq_true, decide_eq_true_eq] at hfbi
                simp only [isFuelCheckStart] at hfbi
                cases hw0 : words[i - 1]? with
                | none => simp [hw0] at hfbi
                | some w0 =>
                  simp only [hw0] at hfbi
                  cases hd0 : decode w0 with
                  | none => simp [hd0] at hfbi
                  | some _ =>
                    simp only [hd0, Bool.and_eq_true] at hfbi
                    have hsub : i - 1 + 1 = i := by omega
                    rw [hsub] at hfbi
                    obtain ⟨_, _, _, _, _, hdec', _⟩ := isFuelTrapBranchAt_elim words i hfbi.2.2
                    rw [hdec] at hdec'; cases hdec'
              · exact not_backBranch_succ_of_not_fuelBranch words policy hv i (Bool.eq_false_iff.mpr hfbi)
            have hbon1 : termBonus words (i + 1) = 0 := by simp [termBonus, hfb1, hbb1]
            have hdrop : termPotential words (readGpr s1 FUEL_REG).toInt.toNat (i + 1) ≤ b := by
              have hr : readGpr s1 FUEL_REG = readGpr s FUEL_REG := rfl
              rw [hr]; unfold termPotential at hpot ⊢; rw [hbon1]; omega
            have hhc1 : isVerifiedHostcallBlrAt words (i + 1) = true →
                ∃ slot : BitVec 12, readGpr s1 HOSTCALL_SCRATCH_REG = hostcalls slot := by
              intro h; rw [hnotHcBlrSucc (fun _ heq => by cases heq)] at h; cases h
            obtain ⟨steps, sEnd, hsteps, hrun, hhalt⟩ := ih s1 (i + 1) hi1 hcode hlr rfl hnn hhc1 hdrop
            exact ⟨steps + 1, sEnd, by omega, by rw [stepsVeriArch_succ, hstep1]; exact hrun, hhalt⟩
          · refine ⟨1, s1, by omega, by rw [stepsVeriArch_succ, hstep1]; rfl, ?_⟩
            unfold stepVeriArch
            have ht1 : s1.trapped = none := htr
            have hnone : s1.code s1.pc = none := by
              change s.code (basePc + BitVec.ofNat 64 (4 * (i + 1))) = none
              rw [hcode]
              cases hq : loadCode basePc words (basePc + BitVec.ofNat 64 (4 * (i + 1))) with
              | none => rfl
              | some w =>
                obtain ⟨j, hj, hjeq, _⟩ := loadCode_go_idx_of_some basePc words _ w hq
                exfalso
                have hsub : BitVec.ofNat 64 (4 * (i + 1)) = BitVec.ofNat 64 (4 * j) := bitvec_add_left_cancel hjeq
                have hnat := congrArg BitVec.toNat hsub
                simp only [BitVec.toNat_ofNat] at hnat
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
                omega
            simp only [ht1, hnone]
        | _ =>
          exact ⟨0, s, Nat.zero_le _, rfl, by simp [stepVeriArch, htr, hfetch, hdec, execInst, hbti]⟩
      | false =>
        -- Helper for generic fallthrough/branch step
        have finish_at : ∀ (s1 : ArmState) (i1 : Nat),
            stepVeriArch hostcalls s = some s1 →
            s1.code = loadCode basePc words →
            readGpr s1 LR_REG = hostRetPc →
            s1.pc = basePc + BitVec.ofNat 64 (4 * i1) →
            0 ≤ (readGpr s1 FUEL_REG).toInt →
            (isVerifiedHostcallBlrAt words i1 = true → ∃ slot : BitVec 12, readGpr s1 HOSTCALL_SCRATCH_REG = hostcalls slot) →
            (i1 < words.length → termPotential words (readGpr s1 FUEL_REG).toInt.toNat i1 ≤ b) →
            i1 ≤ words.length →
            ∃ steps sEnd, steps ≤ b + 1 + 2 ∧ stepsVeriArch hostcalls steps s = some sEnd ∧ stepVeriArch hostcalls sEnd = none := by
          intro s1 i1 hst1 hc1 hlr1 hpc1 hnn1 hhc1 hpot1 hle1
          by_cases hi1 : i1 < words.length
          · obtain ⟨steps, sEnd, hsteps, hrun, hhalt⟩ := ih s1 i1 hi1 hc1 hlr1 hpc1 hnn1 hhc1 (hpot1 hi1)
            exact ⟨steps + 1, sEnd, by omega, by rw [stepsVeriArch_succ, hst1]; exact hrun, hhalt⟩
          · refine ⟨1, s1, by omega, by rw [stepsVeriArch_succ, hst1]; rfl, ?_⟩
            unfold stepVeriArch
            cases htr1 : s1.trapped with
            | some _ => rfl
            | none =>
              have hnone : s1.code s1.pc = none := by
                rw [hc1, hpc1]
                cases hq : loadCode basePc words (basePc + BitVec.ofNat 64 (4 * i1)) with
                | none => rfl
                | some w =>
                  obtain ⟨j, hj, hjeq, _⟩ := loadCode_go_idx_of_some basePc words _ w hq
                  exfalso
                  have hsub : BitVec.ofNat 64 (4 * i1) = BitVec.ofNat 64 (4 * j) := bitvec_add_left_cancel hjeq
                  have hnat := congrArg BitVec.toNat hsub
                  simp only [BitVec.toNat_ofNat] at hnat
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
                  omega
              simp [hnone]
        -- Case 1: Is `i` a fuel check start (`SUBS x27, x27, #weight`)?
        by_cases hstart : isFuelCheckStart words i = true
        · have hstart' := hstart
          simp only [isFuelCheckStart, List.getElem?_eq_getElem hi, hdec, Bool.and_eq_true] at hstart'
          rcases hstart' with ⟨hfdec, hftb1⟩
          cases inst with
          | subsImm rd rn weight lsl =>
            cases lsl with
            | true => simp [isFuelDecInst] at hfdec
            | false =>
              simp only [isFuelDecInst, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfdec
              rcases hfdec with ⟨⟨hrd, hrn⟩, hw1⟩
              subst hrd; subst hrn
              let fuel := readGpr s FUEL_REG
              let w64 := aluImm64 weight false
              have hw_int : w64.toInt = (weight.toNat : Int) := aluImm64_false_toInt' weight
              have hsp27 : readGprSp s FUEL_REG = fuel := by
                change (if FUEL_REG == SP_REG then s.sp else s.regs FUEL_REG) =
                       (if FUEL_REG == XZR then 0#64 else s.regs FUEL_REG)
                rfl
              let res := (addWithCarry fuel (~~~w64) true).1
              let flags := (addWithCarry fuel (~~~w64) true).2
              let s1 : ArmState := { writeGpr s FUEL_REG res with
                pc := basePc + BitVec.ofNat 64 (4 * (i + 1)), nzcv := flags }
              have hstep1 : stepVeriArch hostcalls s = some s1 := by
                have hpc1 : s.pc + 4#64 = basePc + BitVec.ofNat 64 (4 * (i + 1)) := by rw [hpc, pc_step_next]
                simp only [stepVeriArch, htr, hfetch, hdec, execInst, hbti, Bool.false_eq_true,
                  ↓reduceIte, hsp27, hpc1, s1, res, flags, w64, fuel]
              have hs1_code : s1.code = loadCode basePc words := by simp [s1, writeGpr_code_eq, hcode]
              have hs1_trap : s1.trapped = none := by simp [s1, writeGpr_trap_eq, htr]
              have hs1_bti : s1.btiActive = false := by simp [s1, writeGpr_bti_eq, hbti]
              have hs1_lr : readGpr s1 LR_REG = hostRetPc := by
                change readGpr (writeGpr s FUEL_REG res) LR_REG = hostRetPc
                rw [readGpr_writeGpr_other _ _ _ _ (by decide), hlr]
              by_cases hlow : fuel.toInt ≤ (weight.toNat : Int)
              · -- Fuel exhausted → `LE = true` → next 2 steps hit `BRK` and halt!
                have hle_true : Cond.eval .le s1.nzcv = true := by
                  change Cond.eval .le flags = true
                  rw [cmp_le_signed_iff_le fuel w64, hw_int]
                  exact hlow
                obtain ⟨sEnd, hrun2, hhalt2⟩ :=
                  fuel_trap_branch_halts words hostcalls basePc hfit s1 (i + 1) hs1_code hs1_trap hs1_bti rfl hftb1 hle_true
                refine ⟨3, sEnd, ?_, ?_, hhalt2⟩
                · unfold termPotential at hpot; omega
                · rw [stepsVeriArch_succ, hstep1]; exact hrun2
              · -- Fuel strictly decreases by `weight.toNat ≥ 1`!
                have hres_eq : res = fuel - w64 := addWithCarry_sub_val fuel w64
                have hfuel1 : readGpr s1 FUEL_REG = fuel - w64 := by
                  rw [← hres_eq]
                  change readGpr (writeGpr s FUEL_REG res) FUEL_REG = res
                  exact readGpr_writeGpr_same _ _ _ pinned_regs_ne_xzr.2.2.2.2.2.1
                have hfuel_lt : fuel.toInt < 2 ^ 63 := by simpa using (BitVec.toInt_lt (x := fuel))
                have hw_lt : weight.toNat < 2 ^ 12 := weight.isLt
                have hsub_int : (fuel - w64).toInt = fuel.toInt - (weight.toNat : Int) := by
                  have hd : (fuel - w64).toInt = (fuel.toInt - w64.toInt).bmod (2 ^ 64) := BitVec.toInt_sub
                  rw [hd, hw_int, Int.bmod_def]
                  have hmod : (fuel.toInt - (weight.toNat : Int)) % ((2 ^ 64 : Nat) : Int) =
                      fuel.toInt - (weight.toNat : Int) :=
                    Int.emod_eq_of_lt (by omega) (by omega)
                  rw [hmod]; split <;> omega
                have hnn1 : 0 ≤ (readGpr s1 FUEL_REG).toInt := by rw [hfuel1, hsub_int]; omega
                have hbon1 : termBonus words (i + 1) ≤ words.length + 1 := by
                  unfold termBonus; split <;> try omega
                  split <;> omega
                have hdrop : termPotential words (readGpr s1 FUEL_REG).toInt.toNat (i + 1) ≤ b := by
                  rw [hfuel1, hsub_int]
                  unfold termPotential at hpot ⊢
                  have hF1 : (fuel.toInt - (weight.toNat : Int)).toNat + 1 ≤ fuel.toInt.toNat := by omega
                  have hmul : (fuel.toInt - (weight.toNat : Int)).toNat * (words.length + 2) + (words.length + 2) ≤
                      fuel.toInt.toNat * (words.length + 2) := by
                    have := Nat.mul_le_mul_right (words.length + 2) hF1
                    simpa [Nat.add_mul, Nat.one_mul] using this
                  change _ ≤ b
                  have hpot' : fuel.toInt.toNat * (words.length + 2) + (words.length - i) + termBonus words i ≤ b + 1 := hpot
                  omega
                have hhc1 : isVerifiedHostcallBlrAt words (i + 1) = true →
                    ∃ slot : BitVec 12, readGpr s1 HOSTCALL_SCRATCH_REG = hostcalls slot := by
                  intro h; rw [hnotHcBlrSucc (fun _ heq => by cases heq)] at h; cases h
                exact finish_at s1 (i + 1) hstep1 hs1_code hs1_lr rfl hnn1 hhc1 (fun _ => hdrop) (by omega)
          | _ => simp [isFuelDecInst] at hfdec
        · -- Case 2: NOT a fuel check start (`FUEL_REG` is NOT written by `inst`!)
          have hstartF : isFuelCheckStart words i = false := Bool.eq_false_iff.mpr hstart
          have hnotFuel : FUEL_REG ∉ writtenGprs inst := by
            intro hmem
            have hany : (writtenGprs inst).any (· == FUEL_REG) = true :=
              List.any_eq_true.mpr ⟨FUEL_REG, hmem, beq_self_eq_true _⟩
            exact hstart (hfuelImp hany)
          -- Case 2a: Verified hostcall `blr x16` — jumps outside `words` to `hostcalls slot` and halts in 1 step!
          by_cases hblr : ∃ rn, inst = .blr rn
          · rcases hblr with ⟨rn, hinst_eq⟩
            subst hinst_eq
            simp only [isForbiddenInstAt, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at hforb
            rcases hforb with ⟨hrn_eq, hhc_at_i⟩
            subst hrn_eq
            obtain ⟨slot, hslot_eq⟩ := hhcReady hhc_at_i
            let s1 : ArmState := { writeGpr s LR_REG (s.pc + 4#64) with
              pc := readGpr s HOSTCALL_SCRATCH_REG, btiActive := true }
            have hstep1 : stepVeriArch hostcalls s = some s1 := by
              simp only [stepVeriArch, htr, hfetch, hdec, execInst, hbti, Bool.false_eq_true, ↓reduceIte, s1]
            refine ⟨1, s1, by omega, by rw [stepsVeriArch_succ, hstep1]; rfl, ?_⟩
            unfold stepVeriArch
            have ht1 : s1.trapped = none := by simp [s1, writeGpr_trap_eq, htr]
            have hnone : s1.code s1.pc = none := by
              change (writeGpr s LR_REG (s.pc + 4#64)).code (readGpr s HOSTCALL_SCRATCH_REG) = none
              rw [writeGpr_code_eq, hcode, hslot_eq]
              cases hq : loadCode basePc words (hostcalls slot) with
              | none => rfl
              | some w =>
                obtain ⟨j, hj, hjeq, _⟩ := loadCode_go_idx_of_some basePc words _ w hq
                exact absurd hjeq (hhostcallOut slot j hj)
            simp [ht1, hnone]
          · have hnotLr : LR_REG ∉ writtenGprs inst := by
              intro hmem
              have hany : (writtenGprs inst).any isPinnedAbiReg = true :=
                List.any_eq_true.mpr ⟨LR_REG, hmem, isPinnedAbiReg_true.2.2.2.2⟩
              obtain ⟨_, _, w1, _, _, _, hw1, hd1, _⟩ := isVerifiedHostcallBlrAt_elim words i (hpin hany)
              rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hw1
              rw [← hw1, hdec, Option.some.injEq] at hd1
              exact hblr ⟨HOSTCALL_SCRATCH_REG, hd1⟩
            -- Case 2b: Hostcall table load `ldr x16, [x23, #imm12]`
            by_cases hhcLoad : isHostcallLoadInst inst = true
            · cases inst with
              | ldrImm64 rt rn imm12 =>
                simp only [isHostcallLoadInst, Bool.and_eq_true, beq_iff_eq] at hhcLoad
                rcases hhcLoad with ⟨⟨hrt, hrn⟩, _⟩
                subst hrt; subst hrn
                let s1 : ArmState := { writeGpr s HOSTCALL_SCRATCH_REG (hostcalls imm12) with
                  pc := basePc + BitVec.ofNat 64 (4 * (i + 1)) }
                have hstep1 : stepVeriArch hostcalls s = some s1 := by
                  have hpc1 : s.pc + 4#64 = basePc + BitVec.ofNat 64 (4 * (i + 1)) := by rw [hpc, pc_step_next]
                  simp only [stepVeriArch, htr, hfetch, hdec, hbti, Bool.false_eq_true, ↓reduceIte,
                    beq_self_eq_true, Bool.and_self, hpc1, s1]
                have hc1 : s1.code = loadCode basePc words := by simp [s1, writeGpr_code_eq, hcode]
                have hlr1 : readGpr s1 LR_REG = hostRetPc := by
                  change readGpr (writeGpr s HOSTCALL_SCRATCH_REG (hostcalls imm12)) LR_REG = hostRetPc
                  rw [readGpr_writeGpr_other _ _ _ _ (by decide), hlr]
                have hfuel1 : readGpr s1 FUEL_REG = readGpr s FUEL_REG := by
                  change readGpr (writeGpr s HOSTCALL_SCRATCH_REG (hostcalls imm12)) FUEL_REG = readGpr s FUEL_REG
                  exact readGpr_writeGpr_other _ _ _ _ (by decide)
                have hnn1 : 0 ≤ (readGpr s1 FUEL_REG).toInt := hfuel1 ▸ hnn
                have hfb1 : isFuelBranch words (i + 1) = false := not_fuelBranch_succ_of_not_start words i hstartF
                have hbon_drop : termBonus words (i + 1) ≤ termBonus words i := by
                  by_cases hfbi : isFuelBranch words i = true
                  · unfold termBonus; simp [hfbi, hfb1]; split <;> omega
                  · have hbb1 := not_backBranch_succ_of_not_fuelBranch words policy hv i (Bool.eq_false_iff.mpr hfbi)
                    simp [termBonus, hfb1, hbb1]
                have hdrop : termPotential words (readGpr s1 FUEL_REG).toInt.toNat (i + 1) ≤ b := by
                  rw [hfuel1]; unfold termPotential at hpot ⊢; omega
                have hhc1 : isVerifiedHostcallBlrAt words (i + 1) = true →
                    ∃ slot : BitVec 12, readGpr s1 HOSTCALL_SCRATCH_REG = hostcalls slot := by
                  intro _
                  refine ⟨imm12, ?_⟩
                  change readGpr (writeGpr s HOSTCALL_SCRATCH_REG (hostcalls imm12)) HOSTCALL_SCRATCH_REG = hostcalls imm12
                  exact readGpr_writeGpr_same _ _ _ pinned_regs_ne_xzr.2.2.2.2.2.2
                exact finish_at s1 (i + 1) hstep1 hc1 hlr1 rfl hnn1 hhc1 (fun _ => hdrop) (by omega)
              | _ => simp [isHostcallLoadInst] at hhcLoad
            · -- Case 2c: All other architectural instructions (delegates directly to `execInst`)
              have hnotHcLdrInst : ∀ imm12, inst ≠ .ldrImm64 HOSTCALL_SCRATCH_REG HOSTCALL_TABLE_REG imm12 := by
                intro imm12 heq; subst heq
                simp only [isAllowedMemAt, Bool.or_eq_true, Bool.and_eq_true] at hmemOk
                rcases hmemOk with hsp | ⟨hload, _⟩
                · simp [isStackOnlyMem, HOSTCALL_TABLE_REG, SP_REG] at hsp
                · exact hhcLoad hload
              have hstep_eq : stepVeriArch hostcalls s = execInst inst s := by
                unfold stepVeriArch
                simp only [htr, hfetch, hdec, hbti, Bool.false_eq_true, ↓reduceIte]
                cases inst with
                | ldrImm64 rt rn imm12 =>
                  have hcond : (rt == HOSTCALL_SCRATCH_REG && rn == HOSTCALL_TABLE_REG) = false := by
                    by_cases ht : rt = HOSTCALL_SCRATCH_REG
                    · by_cases hn : rn = HOSTCALL_TABLE_REG
                      · subst rt; subst rn; exact False.elim (hnotHcLdrInst imm12 rfl)
                      · simp [hn]
                    · simp [ht]
                  simp [hcond]
                | _ => rfl
              cases hexec : execInst inst s with
              | none =>
                exact ⟨0, s, Nat.zero_le _, rfl, by rw [hstep_eq, hexec]⟩
              | some s1 =>
                have hstep1 : stepVeriArch hostcalls s = some s1 := hstep_eq.trans hexec
                have hc1 : s1.code = loadCode basePc words := (execInst_preserves_code inst s s1 hexec).trans hcode
                have hlr1 : readGpr s1 LR_REG = hostRetPc :=
                  (execInst_preserves_unwritten_gpr inst s s1 LR_REG pinned_regs_ne_xzr.2.2.2.2.1 hnotLr hexec).trans hlr
                have hfuel1 : readGpr s1 FUEL_REG = readGpr s FUEL_REG :=
                  execInst_preserves_unwritten_gpr inst s s1 FUEL_REG pinned_regs_ne_xzr.2.2.2.2.2.1 hnotFuel hexec
                have hnn1 : 0 ≤ (readGpr s1 FUEL_REG).toInt := hfuel1 ▸ hnn
                -- Helper for a taken branch to `tgt` (guaranteed NOT guard interior!)
                have finish_branch : ∀ (d : Int), branchDelta inst = some d →
                    s1.pc = basePc + BitVec.ofNat 64 (4 * ((i : Int) + d).toNat) →
                    ∃ steps sEnd, steps ≤ b + 1 + 2 ∧ stepsVeriArch hostcalls steps s = some sEnd ∧ stepVeriArch hostcalls sEnd = none := by
                  intro d hbd hpcT
                  have hbrD := hbr d hbd
                  have hbonT : termBonus words ((i : Int) + d).toNat = 0 :=
                    termBonus_zero_of_not_interior words _ hbrD.2.2.1
                  have hhcT : isVerifiedHostcallBlrAt words ((i : Int) + d).toNat = true →
                      ∃ slot : BitVec 12, readGpr s1 HOSTCALL_SCRATCH_REG = hostcalls slot := by
                    intro hhc'
                    have hgi := hbrD.2.2.1
                    simp only [isGuardInterior, Bool.or_eq_false_iff] at hgi
                    rw [hgi.1.1.1.1.2] at hhc'; cases hhc'
                  have hdrop : termPotential words (readGpr s1 FUEL_REG).toInt.toNat ((i : Int) + d).toNat ≤ b := by
                    rw [hfuel1]
                    unfold termPotential at hpot ⊢
                    rw [hbonT]
                    by_cases hback : d ≤ 0
                    · have hbb_i : isBackwardBranchAt words i = true := by
                        simp [isBackwardBranchAt, List.getElem?_eq_getElem hi, hdec, hbd, hback]
                      have hbon_i : words.length ≤ termBonus words i := by
                        unfold termBonus; rw [hbb_i]; split <;> simp
                      omega
                    · omega
                  exact finish_at s1 ((i : Int) + d).toNat hstep1 hc1 hlr1 hpcT hnn1 hhcT (fun _ => hdrop) (by omega)
                -- Helper for a fallthrough step to `i + 1`
                have finish_fall : s1.pc = basePc + BitVec.ofNat 64 (4 * (i + 1)) →
                    ∃ steps sEnd, steps ≤ b + 1 + 2 ∧ stepsVeriArch hostcalls steps s = some sEnd ∧ stepVeriArch hostcalls sEnd = none := by
                  intro hpcF
                  have hfb1 : isFuelBranch words (i + 1) = false := not_fuelBranch_succ_of_not_start words i hstartF
                  have hbon_drop : termBonus words (i + 1) ≤ termBonus words i := by
                    by_cases hfbi : isFuelBranch words i = true
                    · unfold termBonus; simp [hfbi, hfb1]; split <;> omega
                    · have hbb1 := not_backBranch_succ_of_not_fuelBranch words policy hv i (Bool.eq_false_iff.mpr hfbi)
                      simp [termBonus, hfb1, hbb1]
                  have hdrop : termPotential words (readGpr s1 FUEL_REG).toInt.toNat (i + 1) ≤ b := by
                    rw [hfuel1]
                    unfold termPotential at hpot ⊢
                    omega
                  have hhc1 : isVerifiedHostcallBlrAt words (i + 1) = true →
                      ∃ slot : BitVec 12, readGpr s1 HOSTCALL_SCRATCH_REG = hostcalls slot := by
                    intro h; rw [hnotHcBlrSucc hnotHcLdrInst] at h; cases h
                  exact finish_at s1 (i + 1) hstep1 hc1 hlr1 hpcF hnn1 hhc1 (fun _ => hdrop) (by omega)
                -- Now dispatch `inst`!
                cases inst with
                | b imm26 =>
                  simp only [execInst, hbti, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
                  subst hexec
                  exact finish_branch imm26.toInt rfl (by rw [hpc]; exact pc_branch_off26 basePc i imm26 (hbr imm26.toInt rfl).1)
                | bCond c imm19 =>
                  simp only [execInst, hbti, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
                  subst hexec
                  by_cases htk : c.eval s.nzcv = true
                  · exact finish_branch imm19.toInt rfl
                      (by simp only [htk, ↓reduceIte]; rw [hpc]; exact pc_branch_off19 basePc i imm19 (hbr imm19.toInt rfl).1)
                  · exact finish_fall (by simp only [Bool.eq_false_iff.mpr htk, Bool.false_eq_true, ↓reduceIte]; rw [hpc, pc_step_next])
                | cbz rt imm19 =>
                  simp only [execInst, hbti, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
                  subst hexec
                  by_cases htk : (readGpr s rt == 0#64) = true
                  · exact finish_branch imm19.toInt rfl
                      (by simp only [htk, ↓reduceIte]; rw [hpc]; exact pc_branch_off19 basePc i imm19 (hbr imm19.toInt rfl).1)
                  · exact finish_fall (by simp only [Bool.eq_false_iff.mpr htk, Bool.false_eq_true, ↓reduceIte]; rw [hpc, pc_step_next])
                | cbnz rt imm19 =>
                  simp only [execInst, hbti, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
                  subst hexec
                  by_cases htk : (readGpr s rt != 0#64) = true
                  · exact finish_branch imm19.toInt rfl
                      (by simp only [htk, ↓reduceIte]; rw [hpc]; exact pc_branch_off19 basePc i imm19 (hbr imm19.toInt rfl).1)
                  · exact finish_fall (by simp only [Bool.eq_false_iff.mpr htk, Bool.false_eq_true, ↓reduceIte]; rw [hpc, pc_step_next])
                | bl _ => simp [isForbiddenInstAt] at hforb
                | br _ => simp [isForbiddenInstAt] at hforb
                | blr rn => exact absurd ⟨rn, rfl⟩ hblr
                | ret rn =>
                  have hrn_lr : rn = LR_REG := by
                    simp only [isForbiddenInstAt, bne_eq_false_iff_eq] at hforb; exact hforb
                  subst hrn_lr
                  simp only [execInst, hbti, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
                  subst hexec
                  refine ⟨1, { s with pc := readGpr s LR_REG }, by omega, by simp [stepsVeriArch, hstep1, hbti], ?_⟩
                  unfold stepVeriArch
                  have hnone : s.code (readGpr s LR_REG) = none := by
                    rw [hcode, hlr]
                    cases hq : loadCode basePc words hostRetPc with
                    | none => rfl
                    | some w =>
                      obtain ⟨j, hj, hjeq, _⟩ := loadCode_go_idx_of_some basePc words _ w hq
                      exact absurd hjeq (hretOut j hj)
                  simp [htr, hnone]
                | brk imm16 =>
                  simp only [execInst, hbti, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
                  subst hexec
                  exact ⟨1, { s with trapped := some imm16 }, by omega, by simp [stepsVeriArch, hstep1, hbti],
                    by simp [stepVeriArch]⟩
                | _ =>
                  simp only [execInst, hbti, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hexec
                  subst hexec
                  exact finish_fall (by rw [hpc, pc_step_next])

/--
Zero-TCB Guaranteed Termination (`verifyAarch64Blob_terminates`):
For ANY raw `words : List (BitVec 32)` accepted by `verifyAarch64Blob words policy = true`,
starting at entry `basePc` with non-negative signed fuel `F₀ = (readGpr s0 X27).toInt.toNat`,
host return address `LR = hostRetPc` outside `words`, and read-only hostcall table `hostcalls`
whose entries lie outside `words`, architectural execution MUST halt (via `RET` to host,
verified `x23` hostcall `BLR x16`, `BRK` trap, or exiting `words`) in at most
`F₀ * (words.length + 2) + words.length + 2` steps — ZERO infinite loops on bare AArch64!
-/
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
      stepVeriArch hostcalls sEnd = none := by
  have hpos : 0 < words.length := by
    simp only [verifyAarch64Blob, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.1
  have hfb0 : isFuelBranch words 0 = false := by simp [isFuelBranch]
  have hbb0 : isBackwardBranchAt words 0 = false := by
    cases hbb : isBackwardBranchAt words 0 with
    | false => rfl
    | true =>
      exfalso
      have hc := verifyAarch64Blob_instAt words policy hv 0 hpos
      obtain ⟨_, _, inst, hdec, _, _, _, _, _, hbr⟩ := checkInstAt_elim words 0 hpos hc
      simp only [isBackwardBranchAt, List.getElem?_eq_getElem hpos, hdec] at hbb
      cases hbd : branchDelta inst with
      | none => simp [hbd] at hbb
      | some d =>
        simp only [hbd, decide_eq_true_eq] at hbb
        have := (hbr d hbd).2.2.2 hbb
        omega
  have hbon0 : termBonus words 0 = 0 := by simp [termBonus, hfb0, hbb0]
  have hpot0 : termPotential words (readGpr s0 FUEL_REG).toInt.toNat 0 ≤
      (readGpr s0 FUEL_REG).toInt.toNat * (words.length + 2) + words.length := by
    unfold termPotential; rw [hbon0]; omega
  have hhc0 : isVerifiedHostcallBlrAt words 0 = true →
      ∃ slot : BitVec 12, readGpr s0 HOSTCALL_SCRATCH_REG = hostcalls slot := by
    intro h; simp [isVerifiedHostcallBlrAt] at h
  exact verified_terminates_aux words policy hostcalls basePc hostRetPc hretOut hhostcallOut hv
    ((readGpr s0 FUEL_REG).toInt.toNat * (words.length + 2) + words.length)
    s0 0 hpos hcode0 hlr0 (by simpa using hpc0) hfuel0 hhc0 hpot0

/-! ### Master Zero-TCB Soundness Theorem (`verifyAarch64Blob_sound`) -/

/--
**Master Zero-TCB Soundness Theorem (`verifyAarch64Blob_sound`)**:
If `verifyAarch64Blob words policy = true`, then **regardless of how `words` were compiled**
(zero trust in the 200K-line compiler!):
- **(a) Entry hardening:** Under `.slh`/`.strict`, word 0 is `BTI c`; under `.strict`, word 1 is `MSR SSBS, #0`.
- **(b) Zero forbidden instructions, verified `x23` hostcall dispatch & Spectre v1 speculative slice isolation:**
  Under ANY adversarial branch-misprediction schedule `mispredicts : List Bool`:
  - ZERO `SVC` syscalls, ZERO `MRS` raw timers (`CNTVCT_EL0`), ZERO unknown opcodes, ZERO `BR`/`BL`/non-`LR` `RET`,
    and every `BLR` is a verified `x23` hostcall trampoline (`ldr x16, [x23, #imm]; blr x16`) targeting
    strictly `hostcalls slot`,
  - Every traced address is within the tenant slice, the bounded stack or the hostcall table.
    SP stays within 64 KiB of entry SP and never rises above it.
  - Pinned registers (`x23, x26, x25, x24`) remain unmodified (and `x30` equals `hostRetPc` inside tenant code).
- **(c) Guaranteed Termination:** Architectural execution halts in at most
  `F₀ * (words.length + 2) + words.length + 2` steps — zero infinite loops on bare AArch64!
-/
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
      let addr := hostcallBase + (slot.zeroExtend 64 <<< 3)
      hostcallBase.toNat ≤ addr.toNat ∧ addr.toNat + 8 ≤ hostcallBase.toNat + 8 * HOSTCALL_TABLE_SLOTS) ∧
    -- (c) Guaranteed termination in bounded steps (zero infinite loops)
    (∃ steps sEnd,
      steps ≤ (readGpr s0 FUEL_REG).toInt.toNat * (words.length + 2) + words.length + 2 ∧
      stepsVeriArch hostcalls steps s0 = some sEnd ∧
      stepVeriArch hostcalls sEnd = none) :=
  ⟨verifyAarch64Blob_entry_hardening words policy hv,
   fun ms stEnd hrun =>
     verifyAarch64Blob_speculative_slice_isolation words policy hostcalls basePc hostRetPc hostcallBase
       base mask len k hk hmask hbound hlen_pos hlen_le hretOut hhostcallOut hv
       ⟨s0, false, false, [], [], []⟩ hcode0 hpc0 hhcBase0 hbase0 hmask0 hlen0 hlr0 hsp0 hhcBound rfl rfl rfl ms stEnd hrun,
   fun i hi rt slot hd =>
     verifyAarch64Blob_hostcall_load words policy hv i hi rt slot hd hostcallBase hhcBound,
   verifyAarch64Blob_terminates words policy hostcalls basePc hostRetPc hretOut hhostcallOut hv
     s0 hcode0 hpc0 hlr0 hfuel0⟩

/-! ### Concrete Positive Witnesses & Planted-Bug Negative Controls -/

/--
Complete 14-word strict-hardened tenant loop (real raw emitted `BitVec 32` AArch64 words!):
- `0`: `bti c`                        (`0xD503_245F`)
- `1`: `msr ssbs, #0`                 (`0xD503_403F`)
- `2`: `cmp x1, x24`                  (SLH bounds check against `SLICE_LEN_REG`)
- `3`: `b.hs +10`                     (trap at word 13 if `idx ≥ len`)
- `4`: `csel x1, x1, xzr, lo`         (Spectre v1 SLH clamp)
- `5`: `csdb`                         (`0xD503_229F`)
- `6`: `ldr x0, [x26, x1]`            (SLH-guarded tenant slice load)
- `7`: `and x2, x0, x25`              (power-of-two slice bitmask against `SLICE_MASK_REG`)
- `8`: `str x0, [x26, x2]`            (mask-guarded tenant slice store)
- `9`: `subs x27, x27, #1`            (loop backedge fuel decrement)
- `10`: `b.le +3`                     (trap at word 13 if fuel ≤ 1)
- `11`: `b.ne -9`                     (backward loop branch to word 2!)
- `12`: `ret`                         (return to host `x30`)
- `13`: `brk #0x0BAD`                 (fuel / OOB trap)
-/
def tenantVerifiedLoop : List (BitVec 32) :=
  [ encBtiC
  , encMsrSsbs false
  , encCmpReg 1#5 SLICE_LEN_REG
  , encBCond .hs 10#19
  , encCsel 1#5 1#5 XZR .lo
  , encCsdb
  , encLdrReg64 0#5 SLICE_BASE_REG 1#5
  , encAndReg 2#5 0#5 SLICE_MASK_REG
  , encStrReg64 0#5 SLICE_BASE_REG 2#5
  , encSubsImm FUEL_REG FUEL_REG 1#12 false
  , encBCond .le 3#19
  , encBCond .ne (BitVec.ofInt 19 (-9))
  , encRet
  , encBrk 0x0BAD#16 ]

/--
Complete 7-word strict-hardened tenant blob with a verified `x23` hostcall trampoline:
- `0`: `bti c`                        (`0xD503_245F`)
- `1`: `msr ssbs, #0`                 (`0xD503_403F`)
- `2`: `sb`                           (`0xD503_30FF`)
- `3`: `ldr x16, [x23, #8]`           (slot 1 of immutable hostcall table `x23`)
- `4`: `blr x16`                      (verified indirect hostcall trampoline!)
- `5`: `msr ssbs, #1`                 (`0xD503_413F`)
- `6`: `ret`                          (return to host `x30`)
-/
def tenantVerifiedHostcall : List (BitVec 32) :=
  [ encBtiC
  , encMsrSsbs false
  , encSb
  , encLdrImm64 HOSTCALL_SCRATCH_REG HOSTCALL_TABLE_REG 1#12
  , encBlr HOSTCALL_SCRATCH_REG
  , encMsrSsbs true
  , encRet ]

/-- Non-vacuity positive witness: `tenantVerifiedLoop` passes `verifyAarch64Blob _ .strict = true`. -/
theorem verifyAarch64Blob_witness_accepts :
    verifyAarch64Blob tenantVerifiedLoop .strict = true := by
  decide

/-- Positive witness: `tenantVerifiedHostcall` passes `verifyAarch64Blob _ .strict = true`. -/
theorem verifyAarch64Blob_hostcall_trampoline_accepts :
    verifyAarch64Blob tenantVerifiedHostcall .strict = true := by
  decide

/-- A 32-byte frame, with both pair writebacks and a spill to the last word. -/
theorem verifyAarch64Blob_framed_stack_accepts :
    verifyAarch64Blob
      [encStpPre64 0#5 1#5 SP_REG (BitVec.ofInt 7 (-2)),
       encSubImm SP_REG SP_REG 16#12 false,
       encStrImm64 2#5 SP_REG 3#12, encLdrImm64 3#5 SP_REG 3#12,
       encAddImm SP_REG SP_REG 16#12 false,
       encLdpPost64 0#5 1#5 SP_REG 2#7, encRet] .basic = true := by
  decide

/-- Both operand orders mask the offset. Neither unextended access is UXTW. -/
example :
    let masked := [encAndReg 1#5 SLICE_MASK_REG 0#5, encLdrReg64 2#5 SLICE_BASE_REG 1#5,
                   encAndReg 1#5 0#5 SLICE_MASK_REG, encStrReg64 2#5 SLICE_BASE_REG 1#5, encRet]
    verifyAarch64Blob masked .andMaskPht = true ∧
    verifyAarch64Blob masked .uxtw4GiB = false ∧
    verifyAarch64Blob tenantVerifiedLoop .andMaskPht = false := by
  decide

/--
Planted-bug negative controls: proves `verifyAarch64Blob` rejects:
1. `SVC #0` (`0xD400_0001`) syscall,
2. `MRS x0, CNTVCT_EL0` (`0xD53B_E040`) raw hardware timer,
3. Raw unguarded indirect branch `BR x0`,
4. Unguarded tenant slice load `LDR x0, [x26, x1]`,
5. Unmetered infinite loop `B .` (`imm26 = 0`),
6. Unguarded `BLR x16` (missing preceding `ldr x16, [x23, #imm]`),
7. Wrong-register `BLR x0` even after `ldr x16, [x23, #0]`,
8. Wrong-base `ldr x16, [x0, #0]; blr x16`,
9. Guard-bypass branch jumping directly onto `blr x16` (`b +2`),
10. Clobbering pinned hostcall table base `x23` (`add x23, x23, #8`),
11–17. Stack pivots, repeated or excessive allocation, out-of-frame loads and slot overflow.
-/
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
      encBlr HOSTCALL_SCRATCH_REG] .basic = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact verifyAarch64Blob_rejects_svc [0xD4000001#32] .basic 0 (by decide) (by decide)
  · exact verifyAarch64Blob_rejects_mrs [0xD53BE040#32] .basic 0 (by decide) (by decide)
  · exact verifyAarch64Blob_rejects_unguarded_indirect [encBr 0#5] .basic 0 (by decide) (.br 0#5)
      (decode_encBr 0#5) rfl
  all_goals decide

end BlazeAarch64
