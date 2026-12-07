import LeanRV64D.InstsEnd
import LeanRV64D.Fetch
import Models.Discv5ItemUIntImage

noncomputable section

namespace Discv5.ItemUInt.RISCV64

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
  [⟨0, .compressed 0x862e, .C_MV (r 12, r 11), .RTYPE (r 11, r 0, r 12, .ADD)⟩,
   ⟨2, .compressed 0x4581, .C_LI (0, r 11), .ITYPE (0, r 0, r 11, .ADDI)⟩,
   ⟨4, .compressed 0xc621, .C_BEQZ (36, .Cregidx 4), .BTYPE (72, r 0, r 12, .BEQ)⟩,
   ⟨6, .base 0x00063283, .LOAD (0, r 12, r 5, false, 8), .LOAD (0, r 12, r 5, false, 8)⟩,
   ⟨10, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨12, .base 0x05129063, .BTYPE (64, r 17, r 5, .BNE), .BTYPE (64, r 17, r 5, .BNE)⟩,
   ⟨16, .base 0x01063303, .LOAD (16, r 12, r 6, false, 8), .LOAD (16, r 12, r 6, false, 8)⟩,
   ⟨20, .compressed 0x48a1, .C_LI (8, r 17), .ITYPE (8, r 0, r 17, .ADDI)⟩,
   ⟨22, .base 0x0268eb63, .BTYPE (54, r 6, r 17, .BLTU), .BTYPE (54, r 6, r 17, .BLTU)⟩,
   ⟨26, .base 0x00863383, .LOAD (8, r 12, r 7, false, 8), .LOAD (8, r 12, r 7, false, 8)⟩,
   ⟨30, .compressed 0x6889, .C_LUI (2, r 17), .UTYPE (2, r 17, .LUI)⟩,
   ⟨32, .base 0x4c088893, .ITYPE (1216, r 17, r 17, .ADDI), .ITYPE (1216, r 17, r 17, .ADDI)⟩,
   ⟨36, .base 0x01150e33, .RTYPE (r 17, r 10, r 28, .ADD), .RTYPE (r 17, r 10, r 28, .ADD)⟩,
   ⟨40, .compressed 0x9e1e, .C_ADD (r 28, r 7), .RTYPE (r 7, r 28, r 28, .ADD)⟩,
   ⟨42, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨44, .base 0x00030f63, .BTYPE (30, r 0, r 6, .BEQ), .BTYPE (30, r 0, r 6, .BEQ)⟩,
   ⟨48, .base 0x000e4e83, .LOAD (0, r 28, r 29, true, 1), .LOAD (0, r 28, r 29, true, 1)⟩,
   ⟨52, .base 0x000e8c63, .BTYPE (24, r 0, r 29, .BEQ), .BTYPE (24, r 0, r 29, .BEQ)⟩,
   ⟨56, .base 0x000e4e83, .LOAD (0, r 28, r 29, true, 1), .LOAD (0, r 28, r 29, true, 1)⟩,
   ⟨60, .compressed 0x0522, .C_SLLI (8, r 10), .SHIFTIOP (8, r 10, r 10, .SLLI)⟩,
   ⟨62, .base 0x01d56533, .RTYPE (r 29, r 10, r 10, .OR), .RTYPE (r 29, r 10, r 10, .OR)⟩,
   ⟨66, .compressed 0x0e05, .C_ADDI (1, r 28), .ITYPE (1, r 28, r 28, .ADDI)⟩,
   ⟨68, .compressed 0x137d, .C_ADDI (-1, r 6), .ITYPE (-1, r 6, r 6, .ADDI)⟩,
   ⟨70, .base 0xfe0319e3, .BTYPE (-14, r 0, r 6, .BNE), .BTYPE (-14, r 0, r 6, .BNE)⟩,
   ⟨74, .compressed 0x4585, .C_LI (1, r 11), .ITYPE (1, r 0, r 11, .ADDI)⟩,
   ⟨76, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_ADDI (imm, reg) => some (execute_C_ADDI imm reg)
  | .C_BEQZ (off, src) => some (execute_C_BEQZ off src)
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_SLLI (shamt, dst) => some (execute_C_SLLI shamt dst)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

end Discv5.ItemUInt.RISCV64
