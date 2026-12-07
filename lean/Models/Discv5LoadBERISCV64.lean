import LeanRV64D.InstsEnd
import LeanRV64D.Fetch
import Models.Discv5LoadBEImage

noncomputable section

namespace Discv5.LoadBE.RISCV64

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

/-- The final linked image has already resolved the two compressed branch relocations. -/
def sites : List Site :=
  [⟨0, .compressed 0x4281, .C_LI (0, r 5), .ITYPE (0, r 0, r 5, .ADDI)⟩,
   ⟨2, .compressed 0xc989, .C_BEQZ (9, c 3), .BTYPE (18, r 0, r 11, .BEQ)⟩,
   ⟨4, .base 0x00054303, .LOAD (0, r 10, r 6, true, 1), .LOAD (0, r 10, r 6, true, 1)⟩,
   ⟨8, .compressed 0x02a2, .C_SLLI (8, r 5), .SHIFTIOP (8, r 5, r 5, .SLLI)⟩,
   ⟨10, .base 0x0062e2b3, .RTYPE (r 6, r 5, r 5, .OR), .RTYPE (r 6, r 5, r 5, .OR)⟩,
   ⟨14, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨16, .compressed 0x15fd, .C_ADDI (63, r 11), .ITYPE (4095, r 11, r 11, .ADDI)⟩,
   ⟨18, .compressed 0xbfc5, .C_J (2040), .JAL (2097136, r 0)⟩,
   ⟨20, .compressed 0x8516, .C_MV (r 10, r 5), .RTYPE (r 5, r 0, r 10, .ADD)⟩,
   ⟨22, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

/-- Sequential Sail decode uses a machine-mode profile with C enabled and landing pads disabled. -/
structure DecodeProfile (m : Machine) : Prop where
  misa : m.regs.get? .misa = some 0x800000000014112d
  privilege : m.regs.get? .cur_privilege = some .Machine
  security : m.regs.get? .mseccfg = some 0

/-- The compressed forms in this leaf expand without reading or writing machine state. -/
def expand : instruction → Option ExecutionResult
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_BEQZ (imm, reg) => some (execute_C_BEQZ imm reg)
  | .C_SLLI (amount, reg) => some (execute_C_SLLI amount reg)
  | .C_ADDI (imm, reg) => some (execute_C_ADDI imm reg)
  | .C_J imm => some (execute_C_J imm)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

end Discv5.LoadBE.RISCV64
