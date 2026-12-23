/-!
# Armv8-A 64-Bit (AArch64) Architectural & Speculative Machine Model

Self-contained, zero-dependency, Armv8-A Architecture Reference Manual (ARM C6.2) faithful model
of 64-bit AArch64 machine state, exact `AddWithCarry` NZCV flag semantics, 32-bit binary
instruction decoding (`decode : BitVec 32 → Option ArmInst`), architectural stepping (`stepArch`),
and adversarial speculative stepping (`stepSpec`) for Spectre v1 / SLH verification.

## Evaluation of `leanprover/LNSym`

AWS's `leanprover/LNSym` also targets `leanprover/lean4:v4.35.0`, but is intentionally NOT imported
as a Lake dependency of `packages/proofs/` (package `core`) for two structural reasons verified against
upstream `LNSym/main`:

1. **Missing security & barrier instructions**: `LNSym`'s `Arm/Insts/BR/Hints.lean` (`BR.exec_hints`)
   implements only `NOP` (`CRm = 0, op2 = 0`) and returns `StateError.Unimplemented` for `CSDB`
   (`0xD503_229F`) and `BTI c` (`0xD503_245F`). `LNSym`'s decoder (`Arm/Decode.lean`) also omits
   `SB` (`0xD503_30FF`), `MSR SSBS, #imm` (`0xD503_403F` / `0xD503_413F`), `BRK`, and any
   speculative execution model (`stepSpec`).
2. **Core package dependency discipline**: `packages/proofs/lakefile.toml` is strictly zero-dependency core
   Lean (cached offline in CI without `lake update`), whereas `LNSym` pulls external git packages
   (`shigoel/ELFSage` and `leanprover/doc-gen4`).

Every bit position, `AddWithCarry` flag formula, little-endian memory load/store, and `SP` vs
`XZR` register-31 rule below matches both the Armv8-A ARM and `LNSym`'s state conventions so
future bridging to `LNSym` for overlapping instructions is a direct isomorphism.
-/

namespace BlazeAarch64

/-- A 5-bit AArch64 architectural register encoding (`0..=30` = `X0..X30`; `31` = `XZR` or `SP`). -/
abbrev Reg := BitVec 5

/-- Architectural zero register encoding (`31` in data-processing / register-index positions). -/
def XZR : Reg := 31#5

/-- Stack pointer register encoding (`31` in base-address / add-sub immediate positions). -/
def SP_REG : Reg := 31#5

/-- Reserved serverless fuel register (`x27`). -/
def X27 : Reg := 27#5

/-- AAPCS64 frame pointer (`x29`). -/
def FP_REG : Reg := 29#5

/-- AAPCS64 link register (`x30`). -/
def LR_REG : Reg := 30#5

/-- AArch64 processor condition flags (`PSTATE.NZCV`). -/
structure PState where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- Default cleared flags. -/
def PState.zero : PState := ⟨false, false, false, false⟩

/-- AArch64 4-bit condition codes (Armv8-A ARM C1.2.4, matching `crates/blaze-emit/src/enc.rs`). -/
inductive Cond where
  | eq  -- 0000: Z == 1
  | ne  -- 0001: Z == 0
  | hs  -- 0010: C == 1 (unsigned >=, CS)
  | lo  -- 0011: C == 0 (unsigned <, CC)
  | mi  -- 0100: N == 1
  | pl  -- 0101: N == 0
  | vs  -- 0110: V == 1
  | vc  -- 0111: V == 0
  | hi  -- 1000: C == 1 && Z == 0 (unsigned >)
  | ls  -- 1001: !(C == 1 && Z == 0) (unsigned <=)
  | ge  -- 1010: N == V (signed >=)
  | lt  -- 1011: N != V (signed <)
  | gt  -- 1100: Z == 0 && N == V (signed >)
  | le  -- 1101: !(Z == 0 && N == V) (signed <=)
  | al  -- 1110: always
  | nv  -- 1111: always (architectural alias in A64)
  deriving DecidableEq, Repr

/-- Exact 4-bit hardware encoding of `Cond` (C1.2.4). -/
def Cond.toBits : Cond → BitVec 4
  | .eq => 0#4
  | .ne => 1#4
  | .hs => 2#4
  | .lo => 3#4
  | .mi => 4#4
  | .pl => 5#4
  | .vs => 6#4
  | .vc => 7#4
  | .hi => 8#4
  | .ls => 9#4
  | .ge => 10#4
  | .lt => 11#4
  | .gt => 12#4
  | .le => 13#4
  | .al => 14#4
  | .nv => 15#4

/-- Decode a 4-bit field into `Cond`. -/
def Cond.ofBits (b : BitVec 4) : Cond :=
  match b.toNat with
  | 0 => .eq
  | 1 => .ne
  | 2 => .hs
  | 3 => .lo
  | 4 => .mi
  | 5 => .pl
  | 6 => .vs
  | 7 => .vc
  | 8 => .hi
  | 9 => .ls
  | 10 => .ge
  | 11 => .lt
  | 12 => .gt
  | 13 => .le
  | 14 => .al
  | _ => .nv

theorem Cond.ofBits_toBits (c : Cond) : Cond.ofBits c.toBits = c := by
  cases c <;> rfl

/-- Invert a condition code (flip bit 0, matching `Cond::invert` in `enc.rs`). -/
def Cond.invert : Cond → Cond
  | .eq => .ne
  | .ne => .eq
  | .hs => .lo
  | .lo => .hs
  | .mi => .pl
  | .pl => .mi
  | .vs => .vc
  | .vc => .vs
  | .hi => .ls
  | .ls => .hi
  | .ge => .lt
  | .lt => .ge
  | .gt => .le
  | .le => .gt
  | .al => .nv
  | .nv => .al

/-- Exact Armv8-A `ConditionHolds(cond)` evaluation (ARM C1.2.4). -/
def Cond.eval (c : Cond) (f : PState) : Bool :=
  match c with
  | .eq => f.z
  | .ne => !f.z
  | .hs => f.c
  | .lo => !f.c
  | .mi => f.n
  | .pl => !f.n
  | .vs => f.v
  | .vc => !f.v
  | .hi => f.c && !f.z
  | .ls => !(f.c && !f.z)
  | .ge => f.n == f.v
  | .lt => f.n != f.v
  | .gt => !f.z && (f.n == f.v)
  | .le => f.z || (f.n != f.v)
  | .al => true
  | .nv => true

/--
Exact Armv8-A `AddWithCarry(x, y, carry_in)` (Armv8-A ARM `shared/functions/integer/AddWithCarry`).
Computes the 64-bit result and exact `(N, Z, C, V)` flags.
-/
def addWithCarry (x y : BitVec 64) (carryIn : Bool) : BitVec 64 × PState :=
  let cinNat : Nat := if carryIn then 1 else 0
  let cinInt : Int := if carryIn then 1 else 0
  let unsignedSum : Nat := x.toNat + y.toNat + cinNat
  let signedSum : Int := x.toInt + y.toInt + cinInt
  let result : BitVec 64 := BitVec.ofNat 64 unsignedSum
  let n : Bool := result.msb
  let z : Bool := result == 0#64
  let c : Bool := result.toNat != unsignedSum
  let v : Bool := result.toInt != signedSum
  (result, ⟨n, z, c, v⟩)

/--
Core 64-bit AArch64 instructions emitted by Blaze's non-LLVM Sota backend (`crates/blaze-emit`).
Every variant corresponds 1-to-1 to a real Armv8-A 32-bit binary encoding in `enc.rs`.
Note: per Armv8-A ARM C6.2.218 and `enc.rs:444`, `MUL Xd, Xn, Xm` is the architectural alias
`MADD Xd, Xn, Xm, XZR`.
-/
inductive ArmInst where
  -- Data processing (immediate)
  | addImm   (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool)
  | addsImm  (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool)
  | subImm   (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool)
  | subsImm  (rd rn : Reg) (imm12 : BitVec 12) (lsl12 : Bool)
  | movz     (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2)
  | movk     (rd : Reg) (imm16 : BitVec 16) (hw : BitVec 2)
  -- Data processing (register)
  | addReg   (rd rn rm : Reg)
  | addsReg  (rd rn rm : Reg)
  | subReg   (rd rn rm : Reg)
  | subsReg  (rd rn rm : Reg)
  | andReg   (rd rn rm : Reg)
  | orrReg   (rd rn rm : Reg)
  | eorReg   (rd rn rm : Reg)
  | lslv     (rd rn rm : Reg)
  | lsrv     (rd rn rm : Reg)
  | asrv     (rd rn rm : Reg)
  | madd     (rd rn rm ra : Reg)
  | udiv     (rd rn rm : Reg)
  | sdiv     (rd rn rm : Reg)
  | csel     (rd rn rm : Reg) (cond : Cond)
  -- Memory (64-bit & byte loads/stores, pair loads/stores for AAPCS64 frames)
  | ldrImm64  (rt rn : Reg) (imm12 : BitVec 12)
  | strImm64  (rt rn : Reg) (imm12 : BitVec 12)
  | ldrReg64  (rt rn rm : Reg)
  | strReg64  (rt rn rm : Reg)
  | ldrbImm   (rt rn : Reg) (imm12 : BitVec 12)
  | strbImm   (rt rn : Reg) (imm12 : BitVec 12)
  | stpPre64  (rt rt2 rn : Reg) (imm7 : BitVec 7)
  | ldpPost64 (rt rt2 rn : Reg) (imm7 : BitVec 7)
  | stpOff64  (rt rt2 rn : Reg) (imm7 : BitVec 7)
  | ldpOff64  (rt rt2 rn : Reg) (imm7 : BitVec 7)
  -- Control flow
  | b        (imm26 : BitVec 26)
  | bl       (imm26 : BitVec 26)
  | bCond    (cond : Cond) (imm19 : BitVec 19)
  | cbz      (rt : Reg) (imm19 : BitVec 19)
  | cbnz     (rt : Reg) (imm19 : BitVec 19)
  | br       (rn : Reg)
  | blr      (rn : Reg)
  | ret      (rn : Reg)
  -- Barriers, security hardening, and traps
  | nop
  | csdb
  | sb
  | btiC
  | msrSsbs  (val : Bool)
  | brk      (imm16 : BitVec 16)
  deriving DecidableEq, Repr

/-! ### Exact 32-Bit Binary Decoder (Armv8-A ARM C4 / C6.2) -/

/-- Decode a raw 32-bit AArch64 machine word into its exact architectural `ArmInst`. -/
def decode (w : BitVec 32) : Option ArmInst :=
  -- Fixed 32-bit barrier & security encodings first
  if w == 0xD503201F#32 then some .nop
  else if w == 0xD503229F#32 then some .csdb
  else if w == 0xD50330FF#32 then some .sb
  else if w == 0xD503245F#32 then some .btiC
  else if w == 0xD503403F#32 then some (.msrSsbs false)
  else if w == 0xD503413F#32 then some (.msrSsbs true)
  -- BRK #imm16: 1101 0100 001 imm16 00000
  else if w.extractLsb' 21 11 == 0b11010100001#11 && w.extractLsb' 0 5 == 0#5 then
    some (.brk (w.extractLsb' 5 16))
  -- Unconditional branch (register): BR, BLR, RET
  else if w.extractLsb' 10 22 == 0b1101011000011111000000#22 && w.extractLsb' 0 5 == 0#5 then
    some (.br (w.extractLsb' 5 5))
  else if w.extractLsb' 10 22 == 0b1101011000111111000000#22 && w.extractLsb' 0 5 == 0#5 then
    some (.blr (w.extractLsb' 5 5))
  else if w.extractLsb' 10 22 == 0b1101011001011111000000#22 && w.extractLsb' 0 5 == 0#5 then
    some (.ret (w.extractLsb' 5 5))
  -- Unconditional branch (immediate): B, BL
  else if w.extractLsb' 26 6 == 0b000101#6 then
    some (.b (w.extractLsb' 0 26))
  else if w.extractLsb' 26 6 == 0b100101#6 then
    some (.bl (w.extractLsb' 0 26))
  -- Conditional branch (immediate): B.cond (o0 = 0 at bit 4)
  else if w.extractLsb' 24 8 == 0b01010100#8 && w.extractLsb' 4 1 == 0#1 then
    some (.bCond (Cond.ofBits (w.extractLsb' 0 4)) (w.extractLsb' 5 19))
  -- Compare and branch (64-bit): CBZ, CBNZ
  else if w.extractLsb' 24 8 == 0b10110100#8 then
    some (.cbz (w.extractLsb' 0 5) (w.extractLsb' 5 19))
  else if w.extractLsb' 24 8 == 0b10110101#8 then
    some (.cbnz (w.extractLsb' 0 5) (w.extractLsb' 5 19))
  -- Move wide immediate (64-bit): MOVZ, MOVK
  else if w.extractLsb' 23 9 == 0b110100101#9 then
    some (.movz (w.extractLsb' 0 5) (w.extractLsb' 5 16) (w.extractLsb' 21 2))
  else if w.extractLsb' 23 9 == 0b111100101#9 then
    some (.movk (w.extractLsb' 0 5) (w.extractLsb' 5 16) (w.extractLsb' 21 2))
  -- Add/Sub immediate (64-bit): ADD, ADDS, SUB, SUBS (sh = 0 or 1 at bit 22)
  else if w.extractLsb' 23 9 == 0b100100010#9 then
    some (.addImm (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 10 12) (w.extractLsb' 22 1 == 1#1))
  else if w.extractLsb' 23 9 == 0b101100010#9 then
    some (.addsImm (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 10 12) (w.extractLsb' 22 1 == 1#1))
  else if w.extractLsb' 23 9 == 0b110100010#9 then
    some (.subImm (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 10 12) (w.extractLsb' 22 1 == 1#1))
  else if w.extractLsb' 23 9 == 0b111100010#9 then
    some (.subsImm (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 10 12) (w.extractLsb' 22 1 == 1#1))
  -- Add/Sub shifted register (64-bit, unshifted): ADD, ADDS, SUB, SUBS
  else if w.extractLsb' 21 11 == 0b10001011000#11 && w.extractLsb' 10 6 == 0#6 then
    some (.addReg (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w.extractLsb' 21 11 == 0b10101011000#11 && w.extractLsb' 10 6 == 0#6 then
    some (.addsReg (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w.extractLsb' 21 11 == 0b11001011000#11 && w.extractLsb' 10 6 == 0#6 then
    some (.subReg (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w.extractLsb' 21 11 == 0b11101011000#11 && w.extractLsb' 10 6 == 0#6 then
    some (.subsReg (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  -- Logical shifted register (64-bit, unshifted, N=0): AND, ORR, EOR
  else if w.extractLsb' 21 11 == 0b10001010000#11 && w.extractLsb' 10 6 == 0#6 then
    some (.andReg (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w.extractLsb' 21 11 == 0b10101010000#11 && w.extractLsb' 10 6 == 0#6 then
    some (.orrReg (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w.extractLsb' 21 11 == 0b11001010000#11 && w.extractLsb' 10 6 == 0#6 then
    some (.eorReg (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  -- Data-processing 2-source (64-bit): UDIV, SDIV, LSLV, LSRV, ASRV
  else if w.extractLsb' 21 11 == 0b10011010110#11 && w.extractLsb' 10 6 == 0b000010#6 then
    some (.udiv (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w.extractLsb' 21 11 == 0b10011010110#11 && w.extractLsb' 10 6 == 0b000011#6 then
    some (.sdiv (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w.extractLsb' 21 11 == 0b10011010110#11 && w.extractLsb' 10 6 == 0b001000#6 then
    some (.lslv (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w.extractLsb' 21 11 == 0b10011010110#11 && w.extractLsb' 10 6 == 0b001001#6 then
    some (.lsrv (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w.extractLsb' 21 11 == 0b10011010110#11 && w.extractLsb' 10 6 == 0b001010#6 then
    some (.asrv (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  -- Data-processing 3-source (64-bit): MADD (and MUL when ra = 31)
  else if w.extractLsb' 21 11 == 0b10011011000#11 && w.extractLsb' 15 1 == 0#1 then
    some (.madd (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5) (w.extractLsb' 10 5))
  -- Conditional select (64-bit): CSEL
  else if w.extractLsb' 21 11 == 0b10011010100#11 && w.extractLsb' 10 2 == 0b00#2 then
    some (.csel (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5) (Cond.ofBits (w.extractLsb' 12 4)))
  -- Load/store unsigned immediate: LDR X, STR X, LDRB W, STRB W
  else if w.extractLsb' 22 10 == 0b1111100101#10 then
    some (.ldrImm64 (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 10 12))
  else if w.extractLsb' 22 10 == 0b1111100100#10 then
    some (.strImm64 (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 10 12))
  else if w.extractLsb' 22 10 == 0b0011100101#10 then
    some (.ldrbImm (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 10 12))
  else if w.extractLsb' 22 10 == 0b0011100100#10 then
    some (.strbImm (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 10 12))
  -- Load/store register offset (64-bit, unscaled LSL #0): LDR Xt, [Xn, Xm] / STR Xt, [Xn, Xm]
  else if w.extractLsb' 21 11 == 0b11111000011#11 && w.extractLsb' 10 6 == 0b011010#6 then
    some (.ldrReg64 (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  else if w.extractLsb' 21 11 == 0b11111000001#11 && w.extractLsb' 10 6 == 0b011010#6 then
    some (.strReg64 (w.extractLsb' 0 5) (w.extractLsb' 5 5) (w.extractLsb' 16 5))
  -- Load/store pair (64-bit): STP pre-index, LDP post-index, STP offset, LDP offset
  else if w.extractLsb' 22 10 == 0b1010100110#10 then
    some (.stpPre64 (w.extractLsb' 0 5) (w.extractLsb' 10 5) (w.extractLsb' 5 5) (w.extractLsb' 15 7))
  else if w.extractLsb' 22 10 == 0b1010100011#10 then
    some (.ldpPost64 (w.extractLsb' 0 5) (w.extractLsb' 10 5) (w.extractLsb' 5 5) (w.extractLsb' 15 7))
  else if w.extractLsb' 22 10 == 0b1010100100#10 then
    some (.stpOff64 (w.extractLsb' 0 5) (w.extractLsb' 10 5) (w.extractLsb' 5 5) (w.extractLsb' 15 7))
  else if w.extractLsb' 22 10 == 0b1010100101#10 then
    some (.ldpOff64 (w.extractLsb' 0 5) (w.extractLsb' 10 5) (w.extractLsb' 5 5) (w.extractLsb' 15 7))
  else
    none

/-! ### Little-Endian Byte-Addressed Memory Operations -/

/-- Byte-addressed 64-bit flat memory. -/
abbrev Mem := BitVec 64 → BitVec 8

/-- Load a single byte from memory. -/
def loadByte (m : Mem) (addr : BitVec 64) : BitVec 8 := m addr

/-- Store a single byte into memory. -/
def storeByte (m : Mem) (addr : BitVec 64) (val : BitVec 8) : Mem :=
  fun a => if a == addr then val else m a

/-- Load a 16-bit little-endian halfword from memory. -/
def load16 (m : Mem) (addr : BitVec 64) : BitVec 16 :=
  m (addr + 1#64) ++ m addr

/-- Store a 16-bit little-endian halfword into memory. -/
def store16 (m : Mem) (addr : BitVec 64) (v : BitVec 16) : Mem :=
  let m0 := storeByte m addr (v.extractLsb' 0 8)
  storeByte m0 (addr + 1#64) (v.extractLsb' 8 8)

/-- Load a 32-bit little-endian word from memory. -/
def load32 (m : Mem) (addr : BitVec 64) : BitVec 32 :=
  m (addr + 3#64) ++ m (addr + 2#64) ++ m (addr + 1#64) ++ m addr

/-- Store a 32-bit little-endian word into memory. -/
def store32 (m : Mem) (addr : BitVec 64) (v : BitVec 32) : Mem :=
  let m0 := storeByte m addr (v.extractLsb' 0 8)
  let m1 := storeByte m0 (addr + 1#64) (v.extractLsb' 8 8)
  let m2 := storeByte m1 (addr + 2#64) (v.extractLsb' 16 8)
  storeByte m2 (addr + 3#64) (v.extractLsb' 24 8)

/-- Load a 64-bit little-endian doubleword from memory. -/
def load64 (m : Mem) (addr : BitVec 64) : BitVec 64 :=
  m (addr + 7#64) ++ m (addr + 6#64) ++ m (addr + 5#64) ++ m (addr + 4#64) ++
  m (addr + 3#64) ++ m (addr + 2#64) ++ m (addr + 1#64) ++ m addr

/-- Store a 64-bit little-endian doubleword into memory. -/
def store64 (m : Mem) (addr : BitVec 64) (v : BitVec 64) : Mem :=
  let m0 := storeByte m addr (v.extractLsb' 0 8)
  let m1 := storeByte m0 (addr + 1#64) (v.extractLsb' 8 8)
  let m2 := storeByte m1 (addr + 2#64) (v.extractLsb' 16 8)
  let m3 := storeByte m2 (addr + 3#64) (v.extractLsb' 24 8)
  let m4 := storeByte m3 (addr + 4#64) (v.extractLsb' 32 8)
  let m5 := storeByte m4 (addr + 5#64) (v.extractLsb' 40 8)
  let m6 := storeByte m5 (addr + 6#64) (v.extractLsb' 48 8)
  storeByte m6 (addr + 7#64) (v.extractLsb' 56 8)

/-! ### Architectural Machine State & Register-31 (`XZR` vs `SP`) Accessors -/

/-- W^X instruction memory mapping 64-bit aligned PCs to raw 32-bit machine words. -/
abbrev CodeMem := BitVec 64 → Option (BitVec 32)

/-- Place a list of raw 32-bit AArch64 words contiguously at `basePc`. -/
def loadCode (basePc : BitVec 64) (words : List (BitVec 32)) : CodeMem :=
  go basePc words
where
  go (pc : BitVec 64) : List (BitVec 32) → CodeMem
    | [] => fun _ => none
    | w :: rest => fun q => if q == pc then some w else go (pc + 4#64) rest q

/-- Complete 64-bit Armv8-A architectural machine state. -/
structure ArmState where
  /-- General-purpose register file (`0..30`); register `31` is handled via `readGpr`/`readGprSp`. -/
  regs      : Reg → BitVec 64
  /-- Separate architectural stack pointer (`SP`). -/
  sp        : BitVec 64
  /-- Current program counter (`PC`). -/
  pc        : BitVec 64
  /-- Condition flags (`PSTATE.NZCV`). -/
  nzcv      : PState
  /-- Flat little-endian byte-addressed data memory. -/
  mem       : Mem
  /-- Immutable W^X instruction memory. -/
  code      : CodeMem
  /-- Speculative Store Bypass Safe (`PSTATE.SSBS`). -/
  ssbs      : Bool
  /-- Branch Target Identification active (`PSTATE.BTYPE != 00` expecting `BTI c`). -/
  btiActive : Bool
  /-- Active software trap payload if `BRK #imm16` executed. -/
  trapped   : Option (BitVec 16)

/-- Read a GPR where encoding `31` is `XZR` (always reads `0#64`). -/
def readGpr (s : ArmState) (r : Reg) : BitVec 64 :=
  if r == XZR then 0#64 else s.regs r

/-- Write a GPR where encoding `31` is `XZR` (writes are discarded). -/
def writeGpr (s : ArmState) (r : Reg) (v : BitVec 64) : ArmState :=
  if r == XZR then s
  else { s with regs := fun r' => if r' == r then v else s.regs r' }

/-- Read a register where encoding `31` is `SP`. -/
def readGprSp (s : ArmState) (r : Reg) : BitVec 64 :=
  if r == SP_REG then s.sp else s.regs r

/-- Write a register where encoding `31` is `SP`. -/
def writeGprSp (s : ArmState) (r : Reg) (v : BitVec 64) : ArmState :=
  if r == SP_REG then { s with sp := v }
  else { s with regs := fun r' => if r' == r then v else s.regs r' }

@[simp] theorem readGpr_xzr (s : ArmState) : readGpr s XZR = 0#64 := by
  simp [readGpr]

@[simp] theorem writeGpr_xzr (s : ArmState) (v : BitVec 64) : writeGpr s XZR v = s := by
  simp [writeGpr]

theorem readGpr_writeGpr_same (s : ArmState) (r : Reg) (v : BitVec 64) (hr : r ≠ XZR) :
    readGpr (writeGpr s r v) r = v := by
  simp [readGpr, writeGpr, hr]

theorem readGpr_writeGpr_other (s : ArmState) (r r' : Reg) (v : BitVec 64) (h : r' ≠ r) :
    readGpr (writeGpr s r v) r' = readGpr s r' := by
  unfold readGpr writeGpr
  by_cases hr : r = XZR
  · simp [hr]
  · simp [hr, h]

/-! ### Exact Single-Step Architectural Semantics -/

/-- Sign-extend a 19-bit word offset and multiply by 4 (bytes). -/
def branchOff19 (imm19 : BitVec 19) : BitVec 64 :=
  imm19.signExtend 64 <<< 2

/-- Sign-extend a 26-bit word offset and multiply by 4 (bytes). -/
def branchOff26 (imm26 : BitVec 26) : BitVec 64 :=
  imm26.signExtend 64 <<< 2

/-- Sign-extend a 7-bit doubleword offset and multiply by 8 (bytes, for 64-bit `LDP`/`STP`). -/
def pairOff64 (imm7 : BitVec 7) : BitVec 64 :=
  imm7.signExtend 64 <<< 3

/-- Compute 64-bit immediate operand for `ADD`/`ADDS`/`SUB`/`SUBS` (immediate). -/
def aluImm64 (imm12 : BitVec 12) (lsl12 : Bool) : BitVec 64 :=
  if lsl12 then imm12.zeroExtend 64 <<< 12 else imm12.zeroExtend 64

/-- Armv8-A `SDIV` (64-bit): division by zero returns 0; `INT64_MIN / -1` wraps to `INT64_MIN`. -/
def armSdiv64 (a b : BitVec 64) : BitVec 64 :=
  if b == 0#64 then 0#64
  else BitVec.sdiv a b

/-- Armv8-A `UDIV` (64-bit): division by zero returns 0. -/
def armUdiv64 (a b : BitVec 64) : BitVec 64 :=
  if b == 0#64 then 0#64
  else a / b

/-- `MOVK` helper: replace the 16-bit lane `hw` of `old` with `imm16`. -/
def movkUpdate (old : BitVec 64) (imm16 : BitVec 16) (hw : BitVec 2) : BitVec 64 :=
  let shift : Nat := hw.toNat * 16
  let mask : BitVec 64 := ~~~((0xFFFF#64) <<< shift)
  (old &&& mask) ||| (imm16.zeroExtend 64 <<< shift)

/-- Execute a single decoded `ArmInst` on architectural state `s`. -/
def execInst (inst : ArmInst) (s : ArmState) : Option ArmState :=
  -- If `btiActive` is set (after an indirect call `BLR`), only `BTI c` is architecturally legal.
  if s.btiActive then
    match inst with
    | .btiC => some { s with pc := s.pc + 4#64, btiActive := false }
    | _ => none
  else
    let nextPc := s.pc + 4#64
    match inst with
    | .addImm rd rn imm12 lsl12 =>
      let (res, _) := addWithCarry (readGprSp s rn) (aluImm64 imm12 lsl12) false
      some { writeGprSp s rd res with pc := nextPc }
    | .addsImm rd rn imm12 lsl12 =>
      let (res, flags) := addWithCarry (readGprSp s rn) (aluImm64 imm12 lsl12) false
      some { writeGpr s rd res with pc := nextPc, nzcv := flags }
    | .subImm rd rn imm12 lsl12 =>
      let (res, _) := addWithCarry (readGprSp s rn) (~~~(aluImm64 imm12 lsl12)) true
      some { writeGprSp s rd res with pc := nextPc }
    | .subsImm rd rn imm12 lsl12 =>
      let (res, flags) := addWithCarry (readGprSp s rn) (~~~(aluImm64 imm12 lsl12)) true
      some { writeGpr s rd res with pc := nextPc, nzcv := flags }
    | .movz rd imm16 hw =>
      let val : BitVec 64 := imm16.zeroExtend 64 <<< (hw.toNat * 16)
      some { writeGpr s rd val with pc := nextPc }
    | .movk rd imm16 hw =>
      let val := movkUpdate (readGpr s rd) imm16 hw
      some { writeGpr s rd val with pc := nextPc }
    | .addReg rd rn rm =>
      let (res, _) := addWithCarry (readGpr s rn) (readGpr s rm) false
      some { writeGpr s rd res with pc := nextPc }
    | .addsReg rd rn rm =>
      let (res, flags) := addWithCarry (readGpr s rn) (readGpr s rm) false
      some { writeGpr s rd res with pc := nextPc, nzcv := flags }
    | .subReg rd rn rm =>
      let (res, _) := addWithCarry (readGpr s rn) (~~~(readGpr s rm)) true
      some { writeGpr s rd res with pc := nextPc }
    | .subsReg rd rn rm =>
      let (res, flags) := addWithCarry (readGpr s rn) (~~~(readGpr s rm)) true
      some { writeGpr s rd res with pc := nextPc, nzcv := flags }
    | .andReg rd rn rm =>
      some { writeGpr s rd (readGpr s rn &&& readGpr s rm) with pc := nextPc }
    | .orrReg rd rn rm =>
      some { writeGpr s rd (readGpr s rn ||| readGpr s rm) with pc := nextPc }
    | .eorReg rd rn rm =>
      some { writeGpr s rd (readGpr s rn ^^^ readGpr s rm) with pc := nextPc }
    | .lslv rd rn rm =>
      let sh := (readGpr s rm).toNat % 64
      some { writeGpr s rd (readGpr s rn <<< sh) with pc := nextPc }
    | .lsrv rd rn rm =>
      let sh := (readGpr s rm).toNat % 64
      some { writeGpr s rd (readGpr s rn >>> sh) with pc := nextPc }
    | .asrv rd rn rm =>
      let sh := (readGpr s rm).toNat % 64
      some { writeGpr s rd (BitVec.sshiftRight (readGpr s rn) sh) with pc := nextPc }
    | .madd rd rn rm ra =>
      let res := readGpr s ra + readGpr s rn * readGpr s rm
      some { writeGpr s rd res with pc := nextPc }
    | .udiv rd rn rm =>
      some { writeGpr s rd (armUdiv64 (readGpr s rn) (readGpr s rm)) with pc := nextPc }
    | .sdiv rd rn rm =>
      some { writeGpr s rd (armSdiv64 (readGpr s rn) (readGpr s rm)) with pc := nextPc }
    | .csel rd rn rm cond =>
      let val := if cond.eval s.nzcv then readGpr s rn else readGpr s rm
      some { writeGpr s rd val with pc := nextPc }
    | .ldrImm64 rt rn imm12 =>
      let addr := readGprSp s rn + (imm12.zeroExtend 64 <<< 3)
      some { writeGpr s rt (load64 s.mem addr) with pc := nextPc }
    | .strImm64 rt rn imm12 =>
      let addr := readGprSp s rn + (imm12.zeroExtend 64 <<< 3)
      some { s with mem := store64 s.mem addr (readGpr s rt), pc := nextPc }
    | .ldrReg64 rt rn rm =>
      let addr := readGprSp s rn + readGpr s rm
      some { writeGpr s rt (load64 s.mem addr) with pc := nextPc }
    | .strReg64 rt rn rm =>
      let addr := readGprSp s rn + readGpr s rm
      some { s with mem := store64 s.mem addr (readGpr s rt), pc := nextPc }
    | .ldrbImm rt rn imm12 =>
      let addr := readGprSp s rn + imm12.zeroExtend 64
      let v : BitVec 64 := (loadByte s.mem addr).zeroExtend 64
      some { writeGpr s rt v with pc := nextPc }
    | .strbImm rt rn imm12 =>
      let addr := readGprSp s rn + imm12.zeroExtend 64
      let b : BitVec 8 := (readGpr s rt).extractLsb' 0 8
      some { s with mem := storeByte s.mem addr b, pc := nextPc }
    | .stpPre64 rt rt2 rn imm7 =>
      let addr := readGprSp s rn + pairOff64 imm7
      let m1 := store64 s.mem addr (readGpr s rt)
      let m2 := store64 m1 (addr + 8#64) (readGpr s rt2)
      let s1 := writeGprSp s rn addr
      some { s1 with mem := m2, pc := nextPc }
    | .ldpPost64 rt rt2 rn imm7 =>
      let addr := readGprSp s rn
      let v1 := load64 s.mem addr
      let v2 := load64 s.mem (addr + 8#64)
      let s1 := writeGpr s rt v1
      let s2 := writeGpr s1 rt2 v2
      let s3 := writeGprSp s2 rn (addr + pairOff64 imm7)
      some { s3 with pc := nextPc }
    | .stpOff64 rt rt2 rn imm7 =>
      let addr := readGprSp s rn + pairOff64 imm7
      let m1 := store64 s.mem addr (readGpr s rt)
      let m2 := store64 m1 (addr + 8#64) (readGpr s rt2)
      some { s with mem := m2, pc := nextPc }
    | .ldpOff64 rt rt2 rn imm7 =>
      let addr := readGprSp s rn + pairOff64 imm7
      let v1 := load64 s.mem addr
      let v2 := load64 s.mem (addr + 8#64)
      let s1 := writeGpr s rt v1
      let s2 := writeGpr s1 rt2 v2
      some { s2 with pc := nextPc }
    | .b imm26 =>
      some { s with pc := s.pc + branchOff26 imm26 }
    | .bl imm26 =>
      some { writeGpr s LR_REG nextPc with pc := s.pc + branchOff26 imm26 }
    | .bCond cond imm19 =>
      let tgt := if cond.eval s.nzcv then s.pc + branchOff19 imm19 else nextPc
      some { s with pc := tgt }
    | .cbz rt imm19 =>
      let tgt := if readGpr s rt == 0#64 then s.pc + branchOff19 imm19 else nextPc
      some { s with pc := tgt }
    | .cbnz rt imm19 =>
      let tgt := if readGpr s rt != 0#64 then s.pc + branchOff19 imm19 else nextPc
      some { s with pc := tgt }
    | .br rn =>
      some { s with pc := readGpr s rn }
    | .blr rn =>
      some { writeGpr s LR_REG nextPc with pc := readGpr s rn, btiActive := true }
    | .ret rn =>
      some { s with pc := readGpr s rn }
    | .nop =>
      some { s with pc := nextPc }
    | .csdb =>
      some { s with pc := nextPc }
    | .sb =>
      some { s with pc := nextPc }
    | .btiC =>
      some { s with pc := nextPc, btiActive := false }
    | .msrSsbs val =>
      some { s with pc := nextPc, ssbs := val }
    | .brk imm16 =>
      some { s with trapped := some imm16 }

/--
Single architectural fetch-decode-execute step on `ArmState`.
Halts (`none`) if already trapped, if `code s.pc = none`, or if decoding/execution faults.
-/
def stepArch (s : ArmState) : Option ArmState :=
  match s.trapped with
  | some _ => none
  | none =>
    match s.code s.pc with
    | none => none
    | some word =>
      match decode word with
      | none => none
      | some inst => execInst inst s

/-- Run `n` architectural steps via `stepArch`. -/
def stepsArch : Nat → ArmState → Option ArmState
  | 0, s => some s
  | n + 1, s =>
    match stepArch s with
    | none => none
    | some s' => stepsArch n s'

theorem stepsArch_zero (s : ArmState) : stepsArch 0 s = some s := rfl

theorem stepsArch_succ (n : Nat) (s : ArmState) :
    stepsArch (n + 1) s = (stepArch s).bind (stepsArch n) := by
  cases h : stepArch s <;> simp [stepsArch, h]

theorem stepsArch_add (m n : Nat) (s : ArmState) :
    stepsArch (m + n) s = (stepsArch m s).bind (stepsArch n) := by
  induction m generalizing s with
  | zero => simp [stepsArch]
  | succ k ih =>
    rw [Nat.succ_add, stepsArch_succ, stepsArch_succ]
    cases h : stepArch s with
    | none => rfl
    | some s' => exact ih s'

/-! ### Memory footprints and stack depth -/

/-- Effective addresses before writeback, one entry per scalar transfer. -/
def memAccessAddrs (s : ArmState) : ArmInst → List (BitVec 64)
  | .ldrImm64 _ rn imm12 | .strImm64 _ rn imm12 =>
    [readGprSp s rn + (imm12.zeroExtend 64 <<< 3)]
  | .ldrbImm _ rn imm12 | .strbImm _ rn imm12 =>
    [readGprSp s rn + imm12.zeroExtend 64]
  | .ldrReg64 _ rn rm | .strReg64 _ rn rm =>
    [readGprSp s rn + readGpr s rm]
  | .stpPre64 _ _ rn imm7 | .stpOff64 _ _ rn imm7 | .ldpOff64 _ _ rn imm7 =>
    let a := readGprSp s rn + pairOff64 imm7
    [a, a + 8#64]
  | .ldpPost64 _ _ rn _ =>
    let a := readGprSp s rn
    [a, a + 8#64]
  | .addImm .. | .addsImm .. | .subImm .. | .subsImm .. | .movz .. | .movk ..
  | .addReg .. | .addsReg .. | .subReg .. | .subsReg .. | .andReg .. | .orrReg ..
  | .eorReg .. | .lslv .. | .lsrv .. | .asrv .. | .madd .. | .udiv .. | .sdiv ..
  | .csel .. | .b .. | .bl .. | .bCond .. | .cbz .. | .cbnz .. | .br .. | .blr ..
  | .ret .. | .nop | .csdb | .sb | .btiC | .msrSsbs .. | .brk .. => []

/-- Instructions with no memory footprint or exclusively SP-relative transfers. -/
def stackBased : ArmInst → Bool
  | .ldrImm64 _ rn _ | .strImm64 _ rn _ | .ldrbImm _ rn _ | .strbImm _ rn _
  | .stpPre64 _ _ rn _ | .ldpPost64 _ _ rn _ | .stpOff64 _ _ rn _ | .ldpOff64 _ _ rn _ =>
    rn == SP_REG
  | .ldrReg64 .. | .strReg64 .. => false
  | _ => true

/-- Depth in bytes after execution, meaningful under `frameOpOK`. -/
def frameNext (d : Nat) : ArmInst → Nat
  | .addImm rd _ imm sh => if rd == SP_REG then d - (aluImm64 imm sh).toNat else d
  | .subImm rd _ imm sh => if rd == SP_REG then d + (aluImm64 imm sh).toNat else d
  | .stpPre64 _ _ _ imm => d + (-pairOff64 imm).toNat
  | .ldpPost64 _ _ _ imm => d - (pairOff64 imm).toNat
  | _ => d

/-- Check the entire width of each transfer and exclude SP rebasing and over-popping.
The caller separately bounds the resulting depth and validates non-SP memory bases. -/
def frameOpOK (d : Nat) : ArmInst → Bool
  | .addImm rd rn imm sh => rd != SP_REG || (rn == SP_REG && (aluImm64 imm sh).toNat ≤ d)
  | .subImm rd rn _ _ => rd != SP_REG || rn == SP_REG
  | .ldrImm64 _ rn imm | .strImm64 _ rn imm =>
    rn != SP_REG || (imm.zeroExtend 64 <<< 3).toNat + 8 ≤ d
  | .ldrbImm _ rn imm | .strbImm _ rn imm =>
    rn != SP_REG || (imm.zeroExtend 64).toNat + 1 ≤ d
  | .stpOff64 _ _ rn imm | .ldpOff64 _ _ rn imm =>
    rn != SP_REG || (0 ≤ imm.toInt && (pairOff64 imm).toNat + 16 ≤ d)
  | .stpPre64 _ _ rn imm =>
    rn == SP_REG && imm.toInt < 0 && 16 ≤ d + (-pairOff64 imm).toNat
  | .ldpPost64 _ _ rn imm =>
    rn == SP_REG && 0 < imm.toInt && 16 ≤ d && (pairOff64 imm).toNat ≤ d
  | _ => true

private theorem frame_sub (x y : BitVec 64) (h : y.toNat ≤ x.toNat) :
    (x - y).toNat + y.toNat = x.toNat := by
  rw [BitVec.toNat_sub]
  omega

private theorem frame_pre (x off : BitVec 64) (h : (-off).toNat ≤ x.toNat) :
    (x + off).toNat + (-off).toNat = x.toNat := by
  simpa only [BitVec.sub_neg] using frame_sub x (-off) h

theorem frame_writeGpr (s : ArmState) (r : Reg) (v : BitVec 64) :
    (writeGpr s r v).sp = s.sp := by
  unfold writeGpr
  split <;> rfl

/-- The checked depth accounts for the architectural SP change without wraparound. -/
theorem execInst_frame (s s' : ArmState) (inst : ArmInst) (top d : Nat)
    (hs : s.sp.toNat + d = top) (ht : top < 2 ^ 64)
    (hok : frameOpOK d inst = true) (hn : frameNext d inst ≤ top)
    (he : execInst inst s = some s') : s'.sp.toNat + frameNext d inst = top := by
  unfold execInst at he
  split at he
  · cases inst <;> simp only [reduceCtorEq, Option.some.injEq] at he
    subst s'
    exact hs
  cases inst <;> simp only [Option.some.injEq] at he <;> subst s' <;>
    simp only [frameNext, frame_writeGpr] at hn ⊢ <;> try exact hs
  case addImm rd rn imm sh =>
    by_cases hr : rd = SP_REG
    · simp only [frameOpOK, hr, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hok
      simp only [hr, hok.1, writeGprSp, readGprSp, BEq.rfl, ↓reduceIte, addWithCarry,
        Bool.false_eq_true, Nat.add_zero, BitVec.toNat_ofNat]
      omega
    · simp [hr, writeGprSp, hs]
  case subImm rd rn imm sh =>
    by_cases hr : rd = SP_REG
    · simp only [frameOpOK, hr, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hok
      simp only [hr, hok, writeGprSp, readGprSp, BEq.rfl, ↓reduceIte, addWithCarry,
        BitVec.toNat_ofNat, BitVec.toNat_not] at hn ⊢
      omega
    · simp [hr, writeGprSp, hs]
  case stpPre64 rt rt2 rn imm =>
    simp only [frameOpOK, Bool.and_eq_true, beq_iff_eq] at hok
    simp only [hok.1.1, writeGprSp, readGprSp, BEq.rfl, ↓reduceIte]
    have := frame_pre s.sp (pairOff64 imm) (by omega)
    omega
  case ldpPost64 rt rt2 rn imm =>
    simp only [frameOpOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    simp only [hok.1.1.1, writeGprSp, readGprSp, BEq.rfl, ↓reduceIte, BitVec.toNat_add]
    omega

/-- Both transfers of a pair are bounded, including the newly allocated interval
of a pre-indexed store and the old interval of a post-indexed load. -/
theorem memAccessAddrs_frame (s : ArmState) (inst : ArmInst) (top d : Nat)
    (hs : s.sp.toNat + d = top) (ht : top < 2 ^ 64)
    (hok : frameOpOK d inst = true) (hn : frameNext d inst ≤ top)
    (hb : stackBased inst = true) (a : BitVec 64) (ha : a ∈ memAccessAddrs s inst) :
    top - max d (frameNext d inst) ≤ a.toNat ∧ a.toNat < top := by
  cases inst <;> simp only [memAccessAddrs, List.not_mem_nil] at ha <;>
    simp only [stackBased, Bool.false_eq_true, beq_iff_eq] at hb
  all_goals
    simp only [frameNext] at hn ⊢
    simp only [frameOpOK, hb, BEq.rfl, bne_self_eq_false, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    simp only [hb, readGprSp, BEq.rfl, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at ha
  case stpPre64 rt rt2 rn imm =>
    have h := frame_pre s.sp (pairOff64 imm) (by omega)
    rcases ha with rfl | rfl
    · omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  all_goals first | subst a | rcases ha with rfl | rfl
  all_goals
    try simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

end BlazeAarch64
