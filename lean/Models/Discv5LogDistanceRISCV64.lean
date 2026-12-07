import LeanRV64D.InstsEnd
import LeanRV64D.Fetch
import Models.Discv5LogDistanceImage

noncomputable section

namespace Discv5.LogDistance.RISCV64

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
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- The Linux image contains the fully linked branch displacements. -/
def sites : List Site :=
  [⟨0, .compressed 0x4281, .C_LI (0, r 5), .ITYPE (0, r 0, r 5, .ADDI)⟩,
   ⟨2, .base 0x00550333, .RTYPE (r 5, r 10, r 6, .ADD), .RTYPE (r 5, r 10, r 6, .ADD)⟩,
   ⟨6, .base 0x00034303, .LOAD (0, r 6, r 6, true, 1), .LOAD (0, r 6, r 6, true, 1)⟩,
   ⟨10, .base 0x005583b3, .RTYPE (r 5, r 11, r 7, .ADD), .RTYPE (r 5, r 11, r 7, .ADD)⟩,
   ⟨14, .base 0x0003c383, .LOAD (0, r 7, r 7, true, 1), .LOAD (0, r 7, r 7, true, 1)⟩,
   ⟨18, .base 0x00734333, .RTYPE (r 7, r 6, r 6, .XOR), .RTYPE (r 7, r 6, r 6, .XOR)⟩,
   ⟨22, .base 0x00031963, .BTYPE (18, r 0, r 6, .BNE), .BTYPE (18, r 0, r 6, .BNE)⟩,
   ⟨26, .compressed 0x0285, .C_ADDI (1, r 5), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   ⟨28, .base 0x02000393, .ITYPE (32, r 0, r 7, .ADDI), .ITYPE (32, r 0, r 7, .ADDI)⟩,
   ⟨32, .base 0xfe72e1e3, .BTYPE (-30, r 7, r 5, .BLTU), .BTYPE (-30, r 7, r 5, .BLTU)⟩,
   ⟨36, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨38, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨40, .compressed 0x43fd, .C_LI (31, r 7), .ITYPE (31, r 0, r 7, .ADDI)⟩,
   ⟨42, .base 0x405383b3, .RTYPE (r 5, r 7, r 7, .SUB), .RTYPE (r 5, r 7, r 7, .SUB)⟩,
   ⟨46, .compressed 0x038e, .C_SLLI (3, r 7), .SHIFTIOP (3, r 7, r 7, .SLLI)⟩,
   ⟨48, .compressed 0x0385, .C_ADDI (1, r 7), .ITYPE (1, r 7, r 7, .ADDI)⟩,
   ⟨50, .base 0x00135313, .SHIFTIOP (1, r 6, r 6, .SRLI), .SHIFTIOP (1, r 6, r 6, .SRLI)⟩,
   ⟨54, .base 0xfe031de3, .BTYPE (-6, r 0, r 6, .BNE), .BTYPE (-6, r 0, r 6, .BNE)⟩,
   ⟨58, .compressed 0x851e, .C_MV (r 10, r 7), .RTYPE (r 7, r 0, r 10, .ADD)⟩,
   ⟨60, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

/-- The compressed instruction forms within the symbol expand without modifying state. -/
def expand : instruction → Option ExecutionResult
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_SLLI (amount, reg) => some (execute_C_SLLI amount reg)
  | .C_ADDI (imm, reg) => some (execute_C_ADDI imm reg)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

end Discv5.LogDistance.RISCV64
