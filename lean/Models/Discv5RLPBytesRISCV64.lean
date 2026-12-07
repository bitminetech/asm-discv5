import LeanRV64D.InstsEnd
import LeanRV64D.Fetch
import Models.Discv5RLPBytesImage

noncomputable section

namespace Discv5.RLPBytes.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1

abbrev Machine := SequentialState RegisterType trivialChoiceSource

inductive Encoding where
  | compressed (word : BitVec 16)
  | base (word : BitVec 32)
  deriving DecidableEq

def Encoding.width : Encoding → Nat
  | .compressed _ => 2
  | .base _ => 4

private def wordBytes {w : Nat} (word : BitVec w) (size : Nat) : List (BitVec 8) :=
  (List.range size).map (fun i => (word >>> (8 * i)).setWidth 8)

def Encoding.bytes : Encoding → List (BitVec 8)
  | .compressed word => wordBytes word 2
  | .base word => wordBytes word 4

def Encoding.decode : Encoding → SailM instruction
  | .compressed word => encdec_compressed_backwards word
  | .base word => encdec_backwards word

/-- Read the next little-endian instruction encoding from the mapped byte extent.
Sail's width classifier selects compressed or 32-bit decoding. -/
def encodingAt (bytes : List (BitVec 8)) (offset : Nat) : Option Encoding := do
  let lo := (← bytes[offset + 1]?) ++ (← bytes[offset]?)
  if isRVC lo then
    return .compressed lo
  else
    return .base ((← bytes[offset + 3]?) ++ (← bytes[offset + 2]?) ++ lo)

def decodeAt (bytes : List (BitVec 8)) (offset : Nat) (m : Machine) :
    Option (Nat × EStateM.Result (Sail.Error exception) Machine instruction) :=
  (encodingAt bytes offset).map (fun i => (i.width, i.decode.run m))

structure Site where
  offset : Nat
  encoding : Encoding
  instr : instruction
  scalar : instruction

private abbrev r : BitVec 5 → regidx := .Regidx

/-- Exact linked instruction encodings, including the resolved loop branch displacements. -/
def sites : List Site :=
  [⟨0, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨2, .base 0x00561c63, .BTYPE (24, r 5, r 12, .BNE), .BTYPE (24, r 5, r 12, .BNE)⟩,
   ⟨6, .base 0x0005c283, .LOAD (0, r 11, r 5, true, 1), .LOAD (0, r 11, r 5, true, 1)⟩,
   ⟨10, .base 0x08000313, .ITYPE (128, r 0, r 6, .ADDI), .ITYPE (128, r 0, r 6, .ADDI)⟩,
   ⟨14, .base 0x0062f663, .BTYPE (12, r 6, r 5, .BGEU), .BTYPE (12, r 6, r 5, .BGEU)⟩,
   ⟨18, .base 0x00550023, .STORE (0, r 5, r 10, 1), .STORE (0, r 5, r 10, 1)⟩,
   ⟨22, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨24, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨26, .base 0x03700293, .ITYPE (55, r 0, r 5, .ADDI), .ITYPE (55, r 0, r 5, .ADDI)⟩,
   ⟨30, .base 0x00c2e863, .BTYPE (16, r 12, r 5, .BLTU), .BTYPE (16, r 12, r 5, .BLTU)⟩,
   ⟨34, .base 0x08060313, .ITYPE (128, r 12, r 6, .ADDI), .ITYPE (128, r 12, r 6, .ADDI)⟩,
   ⟨38, .base 0x00650023, .STORE (0, r 6, r 10, 1), .STORE (0, r 6, r 10, 1)⟩,
   ⟨42, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨44, .compressed 0xa03d, .C_J (23), .JAL (46, r 0)⟩,
   ⟨46, .compressed 0x83b2, .C_MV (r 7, r 12), .RTYPE (r 12, r 0, r 7, .ADD)⟩,
   ⟨48, .compressed 0x4301, .C_LI (0, r 6), .ITYPE (0, r 0, r 6, .ADDI)⟩,
   ⟨50, .compressed 0x0305, .C_ADDI (1, r 6), .ITYPE (1, r 6, r 6, .ADDI)⟩,
   ⟨52, .base 0x0083d393, .SHIFTIOP (8, r 7, r 7, .SRLI), .SHIFTIOP (8, r 7, r 7, .SRLI)⟩,
   ⟨56, .base 0xfe039de3, .BTYPE (-6, r 0, r 7, .BNE), .BTYPE (-6, r 0, r 7, .BNE)⟩,
   ⟨60, .base 0x0b730e13, .ITYPE (183, r 6, r 28, .ADDI), .ITYPE (183, r 6, r 28, .ADDI)⟩,
   ⟨64, .base 0x01c50023, .STORE (0, r 28, r 10, 1), .STORE (0, r 28, r 10, 1)⟩,
   ⟨68, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨70, .base 0x00331393, .SHIFTIOP (3, r 6, r 7, .SLLI), .SHIFTIOP (3, r 6, r 7, .SLLI)⟩,
   ⟨74, .compressed 0x13e1, .C_ADDI (-8, r 7), .ITYPE (-8, r 7, r 7, .ADDI)⟩,
   ⟨76, .base 0x00765e33, .RTYPE (r 7, r 12, r 28, .SRL), .RTYPE (r 7, r 12, r 28, .SRL)⟩,
   ⟨80, .base 0x01c50023, .STORE (0, r 28, r 10, 1), .STORE (0, r 28, r 10, 1)⟩,
   ⟨84, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨86, .base 0xfe039ae3, .BTYPE (-12, r 0, r 7, .BNE), .BTYPE (-12, r 0, r 7, .BNE)⟩,
   ⟨90, .compressed 0xca09, .C_BEQZ (9, .Cregidx 4), .BTYPE (18, r 0, r 12, .BEQ)⟩,
   ⟨92, .base 0x0005c283, .LOAD (0, r 11, r 5, true, 1), .LOAD (0, r 11, r 5, true, 1)⟩,
   ⟨96, .base 0x00550023, .STORE (0, r 5, r 10, 1), .STORE (0, r 5, r 10, 1)⟩,
   ⟨100, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨102, .compressed 0x0585, .C_ADDI (1, r 11), .ITYPE (1, r 11, r 11, .ADDI)⟩,
   ⟨104, .compressed 0x167d, .C_ADDI (-1, r 12), .ITYPE (-1, r 12, r 12, .ADDI)⟩,
   ⟨106, .compressed 0xbfc5, .C_J (2040), .JAL (-16, r 0)⟩,
   ⟨108, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_ADDI (imm, reg) => some (execute_C_ADDI imm reg)
  | .C_BEQZ (off, src) => some (execute_C_BEQZ off src)
  | .C_J off => some (execute_C_J off)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

end Discv5.RLPBytes.RISCV64
