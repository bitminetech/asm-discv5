import LeanRV64D.InstsEnd
import LeanRV64D.Fetch
import Models.Discv5RLPHeaderImage

noncomputable section

namespace Discv5.RLPHeader.RISCV64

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
  [⟨0, .base 0x03700293, .ITYPE (55, r 0, r 5, .ADDI), .ITYPE (55, r 0, r 5, .ADDI)⟩,
   ⟨4, .base 0x00b2e763, .BTYPE (14, r 11, r 5, .BLTU), .BTYPE (14, r 11, r 5, .BLTU)⟩,
   ⟨8, .compressed 0x962e, .C_ADD (r 12, r 11), .RTYPE (r 11, r 12, r 12, .ADD)⟩,
   ⟨10, .base 0x00c50023, .STORE (0, r 12, r 10, 1), .STORE (0, r 12, r 10, 1)⟩,
   ⟨14, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨16, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨18, .compressed 0x83ae, .C_MV (r 7, r 11), .RTYPE (r 11, r 0, r 7, .ADD)⟩,
   ⟨20, .compressed 0x4301, .C_LI (0, r 6), .ITYPE (0, r 0, r 6, .ADDI)⟩,
   ⟨22, .compressed 0x0305, .C_ADDI (1, r 6), .ITYPE (1, r 6, r 6, .ADDI)⟩,
   ⟨24, .base 0x0083d393, .SHIFTIOP (8, r 7, r 7, .SRLI), .SHIFTIOP (8, r 7, r 7, .SRLI)⟩,
   ⟨28, .base 0xfe039de3, .BTYPE (-6, r 0, r 7, .BNE), .BTYPE (-6, r 0, r 7, .BNE)⟩,
   ⟨32, .base 0x03760613, .ITYPE (55, r 12, r 12, .ADDI), .ITYPE (55, r 12, r 12, .ADDI)⟩,
   ⟨36, .compressed 0x961a, .C_ADD (r 12, r 6), .RTYPE (r 6, r 12, r 12, .ADD)⟩,
   ⟨38, .base 0x00c50023, .STORE (0, r 12, r 10, 1), .STORE (0, r 12, r 10, 1)⟩,
   ⟨42, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨44, .base 0x00331393, .SHIFTIOP (3, r 6, r 7, .SLLI), .SHIFTIOP (3, r 6, r 7, .SLLI)⟩,
   ⟨48, .compressed 0x13e1, .C_ADDI (-8, r 7), .ITYPE (-8, r 7, r 7, .ADDI)⟩,
   ⟨50, .base 0x0075de33, .RTYPE (r 7, r 11, r 28, .SRL), .RTYPE (r 7, r 11, r 28, .SRL)⟩,
   ⟨54, .base 0x01c50023, .STORE (0, r 28, r 10, 1), .STORE (0, r 28, r 10, 1)⟩,
   ⟨58, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨60, .base 0xfe039ae3, .BTYPE (-12, r 0, r 7, .BNE), .BTYPE (-12, r 0, r 7, .BNE)⟩,
   ⟨64, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_ADDI (imm, reg) => some (execute_C_ADDI imm reg)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

end Discv5.RLPHeader.RISCV64
