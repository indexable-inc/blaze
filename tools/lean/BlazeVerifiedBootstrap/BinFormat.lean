import BlazeAarch64.Armv8Isa
import BlazeAarch64.BinaryVerifier
import BlazeVerifiedBootstrap.MiniBlaze
import BlazeVerifiedBootstrap.RefCompiler
import BlazeVerifiedBootstrap.QttErasure
import BlazeVerifiedBootstrap.MultiFunc

/-!
# BlazeVerifiedBootstrap.BinFormat — Formally Verified ELF64 & Mach-O AArch64 Executable Emitter

Pure computable executable binary format emitters + machine-checked round-trip & header-validity
proofs closing the mathematical bootstrap chain:
`QttStmt / MultiFunc → MiniBlaze → AArch64 32-bit machine words → Executable ELF64 / Mach-O bytes`!

1. **Minimal AArch64 Linux ELF64 Executable Emitter (`emitElf64Aarch64`)**:
   - 64-byte `Elf64_Ehdr` (`\x7fELF`, `ELFCLASS64 = 2`, `ELFDATA2LSB = 1`, `ET_EXEC = 2`,
     `EM_AARCH64 = 183`, `e_entry = 0x400000 + 120 + entryOffset`)
   - 56-byte `Elf64_Phdr` (`PT_LOAD = 1`, `PF_R | PF_X = 5`, `p_offset = 0`,
     `p_vaddr = p_paddr = 0x400000`, `p_filesz = p_memsz = 120 + 4 * words.length`, `p_align = 0x10000`)
   - Little-endian encoded 32-bit AArch64 `.text` machine words starting at exact byte offset `120` (`0x78`).
2. **Minimal Apple Silicon ARM64 Mach-O Executable Emitter (`emitMacho64Aarch64`)**:
   - 32-byte `mach_header_64` (`MH_MAGIC_64 = 0xFEEDFACF`, `CPU_TYPE_ARM64 = 0x0100000C`,
     `MH_EXECUTE = 2`, `ncmds = 1`, `sizeofcmds = 152`)
   - 72-byte `LC_SEGMENT_64` (`__TEXT`, RX `prot = 5`) + 80-byte `__text` `section_64`
   - Little-endian encoded 32-bit AArch64 `__text` words starting at exact byte offset `184` (`0xB8`).
3. **Machine-Checked Master Theorems (0 `sorry`s, Standard Kernel Axioms Only)**:
   - `emitElf64_header_valid`: verifies ELF magic, `ELFCLASS64`, little-endian, `ET_EXEC`,
     `EM_AARCH64 = 183`, exact entry point `0x400078 + entryOffset`, `PT_LOAD` RX segment, and exact size.
   - `emitElf64_decodes_exact_code`: `decodeElf64Text (emitElf64Aarch64 entryOffset codeWords) = some codeWords`.
   - `emitMacho64_header_valid` & `emitMacho64_decodes_exact_code`: exact Mach-O ARM64 counterparts.
   - `qtt_to_elf64_end_to_end`: End-to-end chain from `QttProg` (ghost erasure) → SFI-verified AArch64
     words → ELF64 executable byte stream → decoded `.text` execution under `BlazeAarch64.stepsArch`.
   - `multiFunc_to_elf64_end_to_end`: End-to-end chain from recursive multi-function `MProgram` →
     AAPCS64 AArch64 words → ELF64 executable byte stream → decoded `.text` execution.

Core Lean 4 only — zero `sorry`, zero custom axioms.
-/

namespace BlazeVerifiedBootstrap.BinFormat

open BlazeAarch64
open BlazeSemantics
open BlazeSemantics.AArch64 hiding Reg Cond Mem decode
open BlazeVerifiedBootstrap.MiniBlaze
open BlazeVerifiedBootstrap.RefCompiler
open BlazeVerifiedBootstrap.QttErasure
open BlazeVerifiedBootstrap.MultiFunc

/-! ### Section 1: Little-Endian Byte Serialization & Round-Trip Proofs -/

/-- Encode a `UInt16` as 2 little-endian bytes. -/
def u16LE (v : UInt16) : List UInt8 :=
  [ UInt8.ofBitVec (v.toBitVec.extractLsb' 0 8)
  , UInt8.ofBitVec (v.toBitVec.extractLsb' 8 8) ]

/-- Decode 2 little-endian bytes into a `UInt16`. -/
def readU16LE (b0 b1 : UInt8) : UInt16 :=
  UInt16.ofBitVec (b1.toBitVec ++ b0.toBitVec)

/-- Encode a `UInt32` as 4 little-endian bytes. -/
def u32LE (v : UInt32) : List UInt8 :=
  [ UInt8.ofBitVec (v.toBitVec.extractLsb' 0 8)
  , UInt8.ofBitVec (v.toBitVec.extractLsb' 8 8)
  , UInt8.ofBitVec (v.toBitVec.extractLsb' 16 8)
  , UInt8.ofBitVec (v.toBitVec.extractLsb' 24 8) ]

/-- Decode 4 little-endian bytes into a `UInt32`. -/
def readU32LE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofBitVec (b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec)

/-- Encode a `UInt64` as 8 little-endian bytes. -/
def u64LE (v : UInt64) : List UInt8 :=
  [ UInt8.ofBitVec (v.toBitVec.extractLsb' 0 8)
  , UInt8.ofBitVec (v.toBitVec.extractLsb' 8 8)
  , UInt8.ofBitVec (v.toBitVec.extractLsb' 16 8)
  , UInt8.ofBitVec (v.toBitVec.extractLsb' 24 8)
  , UInt8.ofBitVec (v.toBitVec.extractLsb' 32 8)
  , UInt8.ofBitVec (v.toBitVec.extractLsb' 40 8)
  , UInt8.ofBitVec (v.toBitVec.extractLsb' 48 8)
  , UInt8.ofBitVec (v.toBitVec.extractLsb' 56 8) ]

/-- Decode 8 little-endian bytes into a `UInt64`. -/
def readU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofBitVec
    (b7.toBitVec ++ b6.toBitVec ++ b5.toBitVec ++ b4.toBitVec ++
     b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec)

/-- Encode a single 32-bit AArch64 instruction word as 4 little-endian bytes. -/
def encodeWord32LE (w : BitVec 32) : List UInt8 :=
  [ UInt8.ofBitVec (w.extractLsb' 0 8)
  , UInt8.ofBitVec (w.extractLsb' 8 8)
  , UInt8.ofBitVec (w.extractLsb' 16 8)
  , UInt8.ofBitVec (w.extractLsb' 24 8) ]

/-- Decode 4 little-endian bytes back into a 32-bit AArch64 instruction word. -/
def decodeWord32LE (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  b3.toBitVec ++ b2.toBitVec ++ b1.toBitVec ++ b0.toBitVec

/-- Encode a list of 32-bit AArch64 instruction words into contiguous little-endian bytes. -/
def encodeWordsLE : List (BitVec 32) → List UInt8
  | [] => []
  | w :: rest => encodeWord32LE w ++ encodeWordsLE rest

/-- Decode contiguous little-endian bytes into a list of 32-bit AArch64 instruction words. -/
def decodeWordsLE : List UInt8 → Option (List (BitVec 32))
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: rest =>
    (decodeWordsLE rest).map (decodeWord32LE b0 b1 b2 b3 :: ·)
  | _ => none

/-- Read a `UInt16` at byte offset `off` in `bytes`. -/
def readU16At (bytes : List UInt8) (off : Nat) : Option UInt16 :=
  match bytes[off]?, bytes[off + 1]? with
  | some b0, some b1 => some (readU16LE b0 b1)
  | _, _ => none

/-- Read a `UInt32` at byte offset `off` in `bytes`. -/
def readU32At (bytes : List UInt8) (off : Nat) : Option UInt32 :=
  match bytes[off]?, bytes[off + 1]?, bytes[off + 2]?, bytes[off + 3]? with
  | some b0, some b1, some b2, some b3 => some (readU32LE b0 b1 b2 b3)
  | _, _, _, _ => none

/-- Read a `UInt64` at byte offset `off` in `bytes`. -/
def readU64At (bytes : List UInt8) (off : Nat) : Option UInt64 :=
  match bytes[off]?, bytes[off + 1]?, bytes[off + 2]?, bytes[off + 3]?,
        bytes[off + 4]?, bytes[off + 5]?, bytes[off + 6]?, bytes[off + 7]? with
  | some b0, some b1, some b2, some b3, some b4, some b5, some b6, some b7 =>
    some (readU64LE b0 b1 b2 b3 b4 b5 b6 b7)
  | _, _, _, _, _, _, _, _ => none

theorem decodeWord32LE_encodeWord32LE (w : BitVec 32) :
    decodeWord32LE
      (UInt8.ofBitVec (w.extractLsb' 0 8))
      (UInt8.ofBitVec (w.extractLsb' 8 8))
      (UInt8.ofBitVec (w.extractLsb' 16 8))
      (UInt8.ofBitVec (w.extractLsb' 24 8)) = w := by
  unfold decodeWord32LE
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  split
  · simp [BitVec.getLsbD_eq_getElem, hi]
  · split
    · have h : 8 + (i - 8) = i := by omega
      simp [BitVec.getLsbD_eq_getElem, hi, h]
    · split
      · have h : 16 + (i - 8 - 8) = i := by omega
        simp [BitVec.getLsbD_eq_getElem, hi, h]
      · have h : 24 + (i - 8 - 8 - 8) = i := by omega
        simp [BitVec.getLsbD_eq_getElem, hi, h]

theorem readU64LE_u64LE (v : UInt64) :
    readU64LE
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 0 8))
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 8 8))
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 16 8))
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 24 8))
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 32 8))
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 40 8))
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 48 8))
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 56 8)) = v := by
  unfold readU64LE
  apply UInt64.toBitVec_inj.mp
  dsimp only
  ext i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  repeat (first
    | (split; · (try have : 8 + (i - 8) = i := by omega;
                 try have : 16 + (i - 8 - 8) = i := by omega;
                 try have : 24 + (i - 8 - 8 - 8) = i := by omega;
                 try have : 32 + (i - 8 - 8 - 8 - 8) = i := by omega;
                 try have : 40 + (i - 8 - 8 - 8 - 8 - 8) = i := by omega;
                 try have : 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega;
                 try have : 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega;
                 simp [BitVec.getLsbD_eq_getElem, *]))
    | (have : 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i := by omega;
       simp [BitVec.getLsbD_eq_getElem, hi, this]))

theorem readU32LE_u32LE (v : UInt32) :
    readU32LE
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 0 8))
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 8 8))
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 16 8))
      (UInt8.ofBitVec (v.toBitVec.extractLsb' 24 8)) = v := by
  unfold readU32LE
  apply UInt32.toBitVec_inj.mp
  exact decodeWord32LE_encodeWord32LE v.toBitVec

theorem encodeWordsLE_length (ws : List (BitVec 32)) :
    (encodeWordsLE ws).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [encodeWordsLE, encodeWord32LE, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

theorem decodeWordsLE_encodeWordsLE (ws : List (BitVec 32)) :
    decodeWordsLE (encodeWordsLE ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [encodeWordsLE, encodeWord32LE, List.cons_append, List.nil_append, decodeWordsLE,
      ih, Option.map_some, decodeWord32LE_encodeWord32LE]

/-! ### Section 2: Minimal AArch64 Linux ELF64 Executable Emitter (`emitElf64Aarch64`) -/

/-- Standard AArch64 Linux static executable virtual load base (`0x400000`, 64 KiB aligned). -/
def elf64LoadVaddr : UInt64 := 0x400000

/-- Exact ELF64 file header size (`64` bytes). -/
def elf64EhdrSize : Nat := 64

/-- Exact ELF64 program header size (`56` bytes). -/
def elf64PhdrSize : Nat := 56

/-- Exact byte offset of `.text` immediately following `Ehdr + Phdr` (`64 + 56 = 120 = 0x78`). -/
def elf64TextOffset : Nat := elf64EhdrSize + elf64PhdrSize

/-- ELF64 header constants (System V ABI / AArch64 ELF64). -/
def ELFCLASS64  : UInt8  := 2
def ELFDATA2LSB : UInt8  := 1
def ET_EXEC     : UInt16 := 2
def EM_AARCH64  : UInt16 := 183
def PT_LOAD     : UInt32 := 1
def PF_RX       : UInt32 := 5  -- PF_R (4) | PF_X (1)

/-- Emit the 64-byte `Elf64_Ehdr` for an AArch64 little-endian static executable. -/
def emitElf64Ehdr (entryVaddr : UInt64) : List UInt8 :=
  -- e_ident[0..15] (16 bytes): "\x7fELF", ELFCLASS64, ELFDATA2LSB, EV_CURRENT, ELFOSABI_NONE, 8 zero pad
  [ 0x7F, 0x45, 0x4C, 0x46, ELFCLASS64, ELFDATA2LSB, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0 ] ++
  u16LE ET_EXEC ++             -- 16..17: e_type = ET_EXEC (2)
  u16LE EM_AARCH64 ++          -- 18..19: e_machine = EM_AARCH64 (183)
  u32LE 1 ++                   -- 20..23: e_version = EV_CURRENT (1)
  u64LE entryVaddr ++          -- 24..31: e_entry
  u64LE 64 ++                  -- 32..39: e_phoff = 64
  u64LE 0 ++                   -- 40..47: e_shoff = 0
  u32LE 0 ++                   -- 48..51: e_flags = 0
  u16LE 64 ++                  -- 52..53: e_ehsize = 64
  u16LE 56 ++                  -- 54..55: e_phentsize = 56
  u16LE 1 ++                   -- 56..57: e_phnum = 1
  u16LE 0 ++                   -- 58..59: e_shentsize = 0
  u16LE 0 ++                   -- 60..61: e_shnum = 0
  u16LE 0                      -- 62..63: e_shstrndx = 0

/-- Emit the 56-byte `Elf64_Phdr` (`PT_LOAD`, `PF_R | PF_X`) mapping the entire executable RX. -/
def emitElf64Phdr (totalBytes : UInt64) : List UInt8 :=
  u32LE PT_LOAD ++             -- 0..3:   p_type = PT_LOAD (1)
  u32LE PF_RX ++               -- 4..7:   p_flags = PF_R | PF_X (5)
  u64LE 0 ++                   -- 8..15:  p_offset = 0
  u64LE elf64LoadVaddr ++      -- 16..23: p_vaddr = 0x400000
  u64LE elf64LoadVaddr ++      -- 24..31: p_paddr = 0x400000
  u64LE totalBytes ++          -- 32..39: p_filesz
  u64LE totalBytes ++          -- 40..47: p_memsz
  u64LE 0x10000                -- 48..55: p_align = 64 KiB

/--
**Pure Computable AArch64 ELF64 Executable Emitter (`emitElf64Aarch64`)**:
Emits a complete AArch64 Linux ELF64 executable (`Ehdr` + `Phdr` + little-endian `.text` words)
with `e_entry = elf64LoadVaddr + 120 + entryOffset`.
-/
def emitElf64Aarch64 (entryOffset : UInt32) (codeWords : List (BitVec 32)) : List UInt8 :=
  let totalBytes : UInt64 := UInt64.ofNat (elf64TextOffset + 4 * codeWords.length)
  let entryVaddr : UInt64 := elf64LoadVaddr + UInt64.ofNat elf64TextOffset + entryOffset.toUInt64
  emitElf64Ehdr entryVaddr ++ emitElf64Phdr totalBytes ++ encodeWordsLE codeWords

/-- Validated ELF64 header predicate checking magic, class=64, LSB, `ET_EXEC`, `EM_AARCH64`,
`PT_LOAD` RX, and exact `e_entry` virtual address. -/
def Elf64HeaderValid (bytes : List UInt8) (entryOffset : UInt32) (numWords : Nat) : Prop :=
  bytes.take 4 = [0x7F, 0x45, 0x4C, 0x46] ∧
  bytes[4]? = some ELFCLASS64 ∧
  bytes[5]? = some ELFDATA2LSB ∧
  readU16At bytes 16 = some ET_EXEC ∧
  readU16At bytes 18 = some EM_AARCH64 ∧
  readU64At bytes 24 = some (elf64LoadVaddr + UInt64.ofNat elf64TextOffset + entryOffset.toUInt64) ∧
  readU32At bytes 64 = some PT_LOAD ∧
  readU32At bytes 68 = some PF_RX ∧
  readU64At bytes 96 = some (UInt64.ofNat (elf64TextOffset + 4 * numWords)) ∧
  bytes.length = elf64TextOffset + 4 * numWords

/-- Validate an ELF64 AArch64 header and decode its `.text` section into raw 32-bit AArch64 words. -/
def decodeElf64Text (bytes : List UInt8) : Option (List (BitVec 32)) :=
  if bytes.take 4 == [0x7F, 0x45, 0x4C, 0x46] &&
     bytes[4]? == some ELFCLASS64 &&
     bytes[5]? == some ELFDATA2LSB &&
     readU16At bytes 16 == some ET_EXEC &&
     readU16At bytes 18 == some EM_AARCH64 &&
     readU32At bytes 64 == some PT_LOAD &&
     readU32At bytes 68 == some PF_RX &&
     elf64TextOffset ≤ bytes.length then
    decodeWordsLE (bytes.drop elf64TextOffset)
  else
    none

private theorem emitElf64Ehdr_length (e : UInt64) : (emitElf64Ehdr e).length = 64 := rfl
private theorem emitElf64Phdr_length (t : UInt64) : (emitElf64Phdr t).length = 56 := rfl

private theorem emitElf64Header_length (e t : UInt64) :
    (emitElf64Ehdr e ++ emitElf64Phdr t).length = elf64TextOffset := by
  simp [emitElf64Ehdr_length, emitElf64Phdr_length, elf64TextOffset, elf64EhdrSize, elf64PhdrSize]

/--
**Landmark ELF64 Theorem 1 (`emitElf64_header_valid`)**:
For EVERY `entryOffset : UInt32` and EVERY `codeWords : List (BitVec 32)`,
`emitElf64Aarch64 entryOffset codeWords` has valid `\x7fELF` magic, `ELFCLASS64`, little-endian,
`ET_EXEC`, `EM_AARCH64 = 183`, exact entry point `0x400078 + entryOffset`, `PT_LOAD` RX segment,
exact `p_filesz`, and exact total byte length `120 + 4 * codeWords.length`!
-/
theorem emitElf64_header_valid (entryOffset : UInt32) (codeWords : List (BitVec 32)) :
    Elf64HeaderValid (emitElf64Aarch64 entryOffset codeWords) entryOffset codeWords.length := by
  unfold Elf64HeaderValid emitElf64Aarch64
  dsimp only
  generalize elf64LoadVaddr + UInt64.ofNat elf64TextOffset + entryOffset.toUInt64 = entryVaddr
  generalize UInt64.ofNat (elf64TextOffset + 4 * codeWords.length) = totalBytes
  have hlen : (emitElf64Ehdr entryVaddr ++ emitElf64Phdr totalBytes ++ encodeWordsLE codeWords).length =
      elf64TextOffset + 4 * codeWords.length := by
    rw [List.length_append, emitElf64Header_length, encodeWordsLE_length]
  have hget_ehdr : ∀ (i : Nat), i < 64 →
      (emitElf64Ehdr entryVaddr ++ emitElf64Phdr totalBytes ++ encodeWordsLE codeWords)[i]? =
      (emitElf64Ehdr entryVaddr)[i]? := by
    intro i hi
    rw [List.append_assoc, List.getElem?_append_left (by rw [emitElf64Ehdr_length]; exact hi)]
  have hget_phdr : ∀ (j : Nat), j < 56 →
      (emitElf64Ehdr entryVaddr ++ emitElf64Phdr totalBytes ++ encodeWordsLE codeWords)[64 + j]? =
      (emitElf64Phdr totalBytes)[j]? := by
    intro j hj
    rw [List.append_assoc,
        List.getElem?_append_right (by rw [emitElf64Ehdr_length]; omega),
        emitElf64Ehdr_length, show 64 + j - 64 = j by omega,
        List.getElem?_append_left (by rw [emitElf64Phdr_length]; exact hj)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlen⟩
  · -- Magic `\x7fELF`
    rw [List.append_assoc, List.take_append_of_le_length (by rw [emitElf64Ehdr_length]; omega)]
    rfl
  · -- EI_CLASS = 2
    rw [hget_ehdr 4 (by omega)]; rfl
  · -- EI_DATA = 1
    rw [hget_ehdr 5 (by omega)]; rfl
  · -- e_type = ET_EXEC (2)
    simp only [readU16At, hget_ehdr 16 (by omega), hget_ehdr 17 (by omega)]; rfl
  · -- e_machine = EM_AARCH64 (183)
    simp only [readU16At, hget_ehdr 18 (by omega), hget_ehdr 19 (by omega)]; rfl
  · -- e_entry = elf64LoadVaddr + 120 + entryOffset
    simp only [readU64At,
      hget_ehdr 24 (by omega), hget_ehdr 25 (by omega), hget_ehdr 26 (by omega), hget_ehdr 27 (by omega),
      hget_ehdr 28 (by omega), hget_ehdr 29 (by omega), hget_ehdr 30 (by omega), hget_ehdr 31 (by omega)]
    simp only [emitElf64Ehdr, u16LE, u32LE, u64LE,
      List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
    exact congrArg some (readU64LE_u64LE entryVaddr)
  · -- p_type = PT_LOAD (1)
    simp only [readU32At,
      hget_phdr 0 (by omega), hget_phdr 1 (by omega), hget_phdr 2 (by omega), hget_phdr 3 (by omega)]; rfl
  · -- p_flags = PF_R | PF_X (5)
    simp only [readU32At,
      hget_phdr 4 (by omega), hget_phdr 5 (by omega), hget_phdr 6 (by omega), hget_phdr 7 (by omega)]; rfl
  · -- p_filesz = 120 + 4 * codeWords.length
    simp only [readU64At,
      hget_phdr 32 (by omega), hget_phdr 33 (by omega), hget_phdr 34 (by omega), hget_phdr 35 (by omega),
      hget_phdr 36 (by omega), hget_phdr 37 (by omega), hget_phdr 38 (by omega), hget_phdr 39 (by omega)]
    simp only [emitElf64Phdr, u32LE, u64LE,
      List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero]
    exact congrArg some (readU64LE_u64LE totalBytes)

/--
**Landmark ELF64 Theorem 2 (`emitElf64_decodes_exact_code`)**:
For EVERY `entryOffset : UInt32` and EVERY `codeWords : List (BitVec 32)`, validating and decoding
the `.text` bytes from `emitElf64Aarch64 entryOffset codeWords` recovers the **EXACT** `codeWords`
list bit-for-bit!
-/
theorem emitElf64_decodes_exact_code (entryOffset : UInt32) (codeWords : List (BitVec 32)) :
    decodeElf64Text (emitElf64Aarch64 entryOffset codeWords) = some codeWords := by
  have hv := emitElf64_header_valid entryOffset codeWords
  rcases hv with ⟨hmag, hcls, hdata, htype, hmach, _, hpt, hpf, _, hlen⟩
  unfold decodeElf64Text
  have hcond :
      ((emitElf64Aarch64 entryOffset codeWords).take 4 == [0x7F, 0x45, 0x4C, 0x46] &&
       (emitElf64Aarch64 entryOffset codeWords)[4]? == some ELFCLASS64 &&
       (emitElf64Aarch64 entryOffset codeWords)[5]? == some ELFDATA2LSB &&
       readU16At (emitElf64Aarch64 entryOffset codeWords) 16 == some ET_EXEC &&
       readU16At (emitElf64Aarch64 entryOffset codeWords) 18 == some EM_AARCH64 &&
       readU32At (emitElf64Aarch64 entryOffset codeWords) 64 == some PT_LOAD &&
       readU32At (emitElf64Aarch64 entryOffset codeWords) 68 == some PF_RX &&
       decide (elf64TextOffset ≤ (emitElf64Aarch64 entryOffset codeWords).length)) = true := by
    simp only [hmag, hcls, hdata, htype, hmach, hpt, hpf, hlen, beq_self_eq_true, Bool.true_and,
      decide_eq_true_eq]
    omega
  simp only [hcond, ↓reduceIte]
  unfold emitElf64Aarch64; dsimp only
  rw [List.drop_append, emitElf64Header_length, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by rw [emitElf64Header_length]; exact Nat.le_refl _), List.nil_append]
  exact decodeWordsLE_encodeWordsLE codeWords

/-! ### Section 3: Minimal ARM64 Mach-O Executable Emitter (`emitMacho64Aarch64`) -/

def MH_MAGIC_64    : UInt32 := 0xFEEDFACF
def CPU_TYPE_ARM64 : UInt32 := 0x0100000C
def MH_EXECUTE     : UInt32 := 2
def LC_SEGMENT_64  : UInt32 := 0x19
def machoTextOffset : Nat   := 32 + 72 + 80  -- 184 bytes (0xB8, 8-byte aligned)

/-- Zero-padded fixed 16-byte Mach-O ASCII name (e.g. `"__TEXT"` or `"__text"`). -/
def pad16 (bs : List UInt8) : List UInt8 :=
  (bs.take 16) ++ List.replicate (16 - (bs.take 16).length) 0

/-- Emit the 184-byte Mach-O 64-bit ARM64 header (`mach_header_64` + `LC_SEGMENT_64 __TEXT` +
`section_64 __text`) for `numWords` AArch64 instructions. -/
def emitMacho64Header (numWords : Nat) : List UInt8 :=
  let codeBytes : UInt64 := UInt64.ofNat (4 * numWords)
  let totalBytes : UInt64 := UInt64.ofNat (machoTextOffset + 4 * numWords)
  -- 32-byte mach_header_64
  let hdr : List UInt8 :=
    u32LE MH_MAGIC_64 ++
    u32LE CPU_TYPE_ARM64 ++
    u32LE 0 ++                -- cpusubtype = CPU_SUBTYPE_ARM64_ALL
    u32LE MH_EXECUTE ++
    u32LE 1 ++                -- ncmds = 1
    u32LE 152 ++              -- sizeofcmds = 72 + 80
    u32LE 0x85 ++             -- MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL
    u32LE 0                   -- reserved
  -- 72-byte LC_SEGMENT_64 (__TEXT)
  let seg : List UInt8 :=
    u32LE LC_SEGMENT_64 ++
    u32LE 152 ++              -- cmdsize = 72 + 80
    pad16 [0x5F, 0x5F, 0x54, 0x45, 0x58, 0x54] ++  -- "__TEXT"
    u64LE 0x100000000 ++      -- vmaddr
    u64LE totalBytes ++       -- vmsize
    u64LE 0 ++                -- fileoff
    u64LE totalBytes ++       -- filesize
    u32LE 5 ++                -- maxprot = VM_PROT_READ | VM_PROT_EXECUTE
    u32LE 5 ++                -- initprot = VM_PROT_READ | VM_PROT_EXECUTE
    u32LE 1 ++                -- nsects = 1
    u32LE 0                   -- flags
  -- 80-byte section_64 (__text)
  let sect : List UInt8 :=
    pad16 [0x5F, 0x5F, 0x74, 0x65, 0x78, 0x74] ++  -- "__text"
    pad16 [0x5F, 0x5F, 0x54, 0x45, 0x58, 0x54] ++  -- "__TEXT"
    u64LE (0x100000000 + UInt64.ofNat machoTextOffset) ++  -- addr
    u64LE codeBytes ++        -- size
    u32LE (UInt32.ofNat machoTextOffset) ++  -- offset = 184
    u32LE 2 ++                -- align = 2^2 = 4 bytes
    u32LE 0 ++                -- reloff
    u32LE 0 ++                -- nreloc
    u32LE 0x80000400 ++       -- S_ATTR_PURE_INSTRUCTIONS | S_ATTR_SOME_INSTRUCTIONS
    u32LE 0 ++ u32LE 0 ++ u32LE 0  -- reserved1, reserved2, reserved3
  hdr ++ seg ++ sect

private theorem u32LE_length (v : UInt32) : (u32LE v).length = 4 := rfl
private theorem u64LE_length (v : UInt64) : (u64LE v).length = 8 := rfl

private theorem pad16_length (xs : List UInt8) (h : xs.length ≤ 16) :
    (pad16 xs).length = 16 := by
  unfold pad16; simp [List.length_append, List.length_replicate]; omega

theorem emitMacho64Header_length (numWords : Nat) :
    (emitMacho64Header numWords).length = machoTextOffset := by
  unfold emitMacho64Header machoTextOffset
  simp only [List.length_append, u32LE_length, u64LE_length,
    pad16_length [0x5F, 0x5F, 0x54, 0x45, 0x58, 0x54] (by decide),
    pad16_length [0x5F, 0x5F, 0x74, 0x65, 0x78, 0x74] (by decide)]

/-- Emit a minimal 64-bit Apple Silicon ARM64 Mach-O executable (`mach_header_64` +
`LC_SEGMENT_64 __TEXT` + `section_64 __text` + little-endian 32-bit AArch64 words). -/
def emitMacho64Aarch64 (codeWords : List (BitVec 32)) : List UInt8 :=
  emitMacho64Header codeWords.length ++ encodeWordsLE codeWords

/-- Validate Mach-O 64-bit ARM64 header and decode `__text` machine words. -/
def decodeMacho64Text (bytes : List UInt8) : Option (List (BitVec 32)) :=
  if readU32At bytes 0 == some MH_MAGIC_64 &&
     readU32At bytes 4 == some CPU_TYPE_ARM64 &&
     readU32At bytes 12 == some MH_EXECUTE &&
     readU32At bytes 32 == some LC_SEGMENT_64 &&
     machoTextOffset ≤ bytes.length then
    decodeWordsLE (bytes.drop machoTextOffset)
  else
    none

theorem emitMacho64_header_valid (codeWords : List (BitVec 32)) :
    readU32At (emitMacho64Aarch64 codeWords) 0 = some MH_MAGIC_64 ∧
    readU32At (emitMacho64Aarch64 codeWords) 4 = some CPU_TYPE_ARM64 ∧
    readU32At (emitMacho64Aarch64 codeWords) 12 = some MH_EXECUTE ∧
    readU32At (emitMacho64Aarch64 codeWords) 32 = some LC_SEGMENT_64 ∧
    (emitMacho64Aarch64 codeWords).length = machoTextOffset + 4 * codeWords.length := by
  unfold emitMacho64Aarch64
  have hget : ∀ i, i < 36 →
      (emitMacho64Header codeWords.length ++ encodeWordsLE codeWords)[i]? =
      (emitMacho64Header codeWords.length)[i]? := by
    intro i hi
    rw [List.getElem?_append_left (by rw [emitMacho64Header_length]; unfold machoTextOffset; omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [readU32At, hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]; rfl
  · simp only [readU32At, hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]; rfl
  · simp only [readU32At, hget 12 (by omega), hget 13 (by omega), hget 14 (by omega), hget 15 (by omega)]; rfl
  · simp only [readU32At, hget 32 (by omega), hget 33 (by omega), hget 34 (by omega), hget 35 (by omega)]; rfl
  · rw [List.length_append, emitMacho64Header_length, encodeWordsLE_length]

theorem emitMacho64_decodes_exact_code (codeWords : List (BitVec 32)) :
    decodeMacho64Text (emitMacho64Aarch64 codeWords) = some codeWords := by
  rcases emitMacho64_header_valid codeWords with ⟨h0, h4, h12, h32, hlen⟩
  unfold decodeMacho64Text
  have hcond :
      (readU32At (emitMacho64Aarch64 codeWords) 0 == some MH_MAGIC_64 &&
       readU32At (emitMacho64Aarch64 codeWords) 4 == some CPU_TYPE_ARM64 &&
       readU32At (emitMacho64Aarch64 codeWords) 12 == some MH_EXECUTE &&
       readU32At (emitMacho64Aarch64 codeWords) 32 == some LC_SEGMENT_64 &&
       decide (machoTextOffset ≤ (emitMacho64Aarch64 codeWords).length)) = true := by
    simp only [h0, h4, h12, h32, hlen, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    omega
  simp only [hcond, ↓reduceIte]
  unfold emitMacho64Aarch64
  rw [List.drop_append, emitMacho64Header_length, Nat.sub_self, List.drop_zero,
      List.drop_eq_nil_of_le (by rw [emitMacho64Header_length]; exact Nat.le_refl _), List.nil_append]
  exact decodeWordsLE_encodeWordsLE codeWords

/-! ### Section 4: Full-Chain Bootstrap Composition (`QttProg / MultiFunc → AArch64 → ELF64`) -/

/--
**End-to-End Mathematical Bootstrap Chain (`qtt_to_elf64_end_to_end`)**:
`QttProg` (with `Qty.zero` ghost proofs + `Qty.one` linear safety)
  `──eraseGhostProg──►` `MiniBlaze.Program`
  `──compileToWords──►` SFI-verified raw 32-bit AArch64 words (`verifyAarch64Blob .strict = true`)
  `──emitElf64Aarch64──►` valid AArch64 Linux ELF64 executable byte stream
  `──decodeElf64Text + stepsArch──►` exact return value in `X0` & bit-for-bit identical memory!
-/
theorem qtt_to_elf64_end_to_end
    (cfg : SliceConfig) (fuel : Nat) (mem0 : BlazeAarch64.Mem)
    (args : List (BitVec 64)) (qp : QttProg) (words : List (BitVec 32))
    (retVal : BitVec 64) (memEnd : BlazeAarch64.Mem)
    (hwt : WellTypedQttProg qp)
    (hc : compileToWords (eraseGhostProg qp) = some words)
    (heval : evalQttProg cfg fuel mem0 args qp = some (retVal, memEnd))
    (hargsLen : args.length ≤ qp.entry.paramQtys.length)
    (s0 : AArch64.State)
    (hcode0 : CodeMatches s0.code s0.pc words)
    (hargs0 : ∀ i, i < qp.entry.paramQtys.length → readGpr s0 (argReg i) = args.getD i 0#64)
    (hbase0 : readGpr s0 SLICE_BASE_REG = cfg.base)
    (hmask0 : readGpr s0 SLICE_MASK_REG = cfg.mask)
    (hmem0 : s0.mem = mem0)
    (htrap0 : s0.trapped = none)
    (hfuel0 : (execBackEdges cfg fuel ⟨initialEnv args, mem0⟩ (eraseGhost qp.entry.body) : Int) + 1 ≤
              (readGpr s0 FUEL_REG).toInt) :
    let elfBytes := emitElf64Aarch64 0 words
    Elf64HeaderValid elfBytes 0 words.length ∧
    decodeElf64Text elfBytes = some words ∧
    verifyAarch64Blob words .strict = true ∧
    ∃ steps sEnd,
      BlazeAarch64.stepsArch steps s0 = some sEnd ∧
      readGpr sEnd (0#5) = retVal ∧
      sEnd.mem = memEnd ∧
      sEnd.pc = readGpr s0 LR_REG ∧
      sEnd.sp = s0.sp := by
  intro elfBytes
  rcases eraseGhost_compileToWords_preserves_semantics cfg fuel mem0 args qp words retVal memEnd
    hwt hc heval hargsLen s0 hcode0 hargs0 hbase0 hmask0 hmem0 htrap0 hfuel0 with
    ⟨hsfi, steps, sEnd, hrun, hret, hmem, hpc, hsp, _⟩
  exact ⟨emitElf64_header_valid 0 words,
         emitElf64_decodes_exact_code 0 words,
         hsfi,
         ⟨steps, sEnd, hrun, hret, hmem, hpc, hsp⟩⟩

/--
**End-to-End Multi-Function Recursive + ADT → ELF64 Chain (`multiFunc_to_elf64_end_to_end`)**:
`MultiFunc.MProgram` (recursion + AAPCS64 `BL`/`STP`/`LDP`/`RET` + `mkStruct`/`proj`/`switchTag`)
  `──compileMultiFunc──►` raw 32-bit AArch64 words + exact entry word offset
  `──emitElf64Aarch64 (4 * entryOffset)──►` valid AArch64 Linux ELF64 executable byte stream
  `──decodeElf64Text + stepsArch──►` exact return value in `X0` & slice memory!
-/
theorem multiFunc_to_elf64_end_to_end
    (cfg : SliceConfig) (k : Nat) (hvs : ValidSlice cfg k)
    (fuel : Nat) (mem0 : BlazeAarch64.Mem)
    (args : List (BitVec 64)) (p : MProgram) (cm : CompiledMultiFunc)
    (retVal : BitVec 64) (memEnd : BlazeAarch64.Mem)
    (hc : compileMultiFunc p = some cm)
    (heval : evalMProg cfg fuel mem0 args p = some (retVal, memEnd))
    (hargsLen : ∀ fn, p.funcs[p.entryId]? = some fn → args.length ≤ fn.numParams)
    (basePc : BitVec 64) (s0 : AArch64.State)
    (hcode0 : CodeMatches s0.code basePc cm.words)
    (hpc0 : s0.pc = basePc + BitVec.ofNat 64 (4 * cm.entryOffset))
    (hargs0 : ∀ fn, p.funcs[p.entryId]? = some fn →
      ∀ i, i < fn.numParams → readGpr s0 (argReg i) = args.getD i 0#64)
    (hbase0 : readGpr s0 SLICE_BASE_REG = cfg.base)
    (hmask0 : readGpr s0 SLICE_MASK_REG = cfg.mask)
    (hmem0 : FullSliceAgree cfg.base k s0.mem mem0)
    (hstack0 : StackDisjointFromSlice cfg.base k s0.sp (fuel + 1))
    (htrap0 : s0.trapped = none)
    (hbti0 : s0.btiActive = false) :
    let entryByteOff : UInt32 := UInt32.ofNat (4 * cm.entryOffset)
    let elfBytes := emitElf64Aarch64 entryByteOff cm.words
    Elf64HeaderValid elfBytes entryByteOff cm.words.length ∧
    decodeElf64Text elfBytes = some cm.words ∧
    ∃ steps sEnd,
      BlazeAarch64.stepsArch steps s0 = some sEnd ∧
      readGpr sEnd (0#5) = retVal ∧
      FullSliceAgree cfg.base k sEnd.mem memEnd ∧
      sEnd.pc = readGpr s0 LR_REG ∧
      sEnd.sp = s0.sp := by
  intro entryByteOff elfBytes
  rcases compileMultiFunc_preserves_semantics cfg k hvs fuel mem0 args p cm retVal memEnd
    hc heval hargsLen basePc s0 hcode0 hpc0 hargs0 hbase0 hmask0 hmem0 hstack0 htrap0 hbti0 with
    ⟨steps, sEnd, hrun, hret, hmem, hpc, hsp, _⟩
  exact ⟨emitElf64_header_valid entryByteOff cm.words,
         emitElf64_decodes_exact_code entryByteOff cm.words,
         ⟨steps, sEnd, hrun, hret, hmem, hpc, hsp⟩⟩

/-! ### Section 5: Concrete Emitted ELF64 & Mach-O Binary Witnesses -/

def recFactElf64 : List UInt8 :=
  emitElf64Aarch64 (UInt32.ofNat (4 * recFactCompiled.entryOffset)) recFactCompiled.words

def recFibElf64 : List UInt8 :=
  emitElf64Aarch64 (UInt32.ofNat (4 * recFibCompiled.entryOffset)) recFibCompiled.words

def qttLinearElf64 : List UInt8 :=
  emitElf64Aarch64 0 qttLinearWords

def recFactMacho64 : List UInt8 :=
  emitMacho64Aarch64 recFactCompiled.words

theorem recFactElf64_valid :
    Elf64HeaderValid recFactElf64 (UInt32.ofNat (4 * recFactCompiled.entryOffset)) recFactCompiled.words.length :=
  emitElf64_header_valid _ _

theorem recFactElf64_decodes :
    decodeElf64Text recFactElf64 = some recFactCompiled.words :=
  emitElf64_decodes_exact_code _ _

theorem recFibElf64_decodes :
    decodeElf64Text recFibElf64 = some recFibCompiled.words :=
  emitElf64_decodes_exact_code _ _

theorem qttLinearElf64_decodes :
    decodeElf64Text qttLinearElf64 = some qttLinearWords :=
  emitElf64_decodes_exact_code 0 qttLinearWords

theorem recFactMacho64_decodes :
    decodeMacho64Text recFactMacho64 = some recFactCompiled.words :=
  emitMacho64_decodes_exact_code recFactCompiled.words

end BlazeVerifiedBootstrap.BinFormat
