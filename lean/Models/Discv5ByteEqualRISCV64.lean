import Models.Discv5ByteEqualImage
import Models.Discv5LoadBERISCV64

noncomputable section

namespace Discv5.Model.ByteEqual.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Encoding Site Machine encodingAt decodeAt)

abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def linkedBytes : List (BitVec 8) := Image.riscv64Bytes.map UInt8.toBitVec

/-- Instruction sites from the linked RV64GC comparator. The two compressed
branch displacements are those in the linked symbol after relocation. -/
def sites : List Site :=
  [⟨0, .compressed 0x4301, .C_LI (0, r 6), .ITYPE (0, r 0, r 6, .ADDI)⟩,
   ⟨2, .compressed 0xce09, .C_BEQZ (13, c 4), .BTYPE (26, r 0, r 12, .BEQ)⟩,
   ⟨4, .base 0x00054283, .LOAD (0, r 10, r 5, true, 1), .LOAD (0, r 10, r 5, true, 1)⟩,
   ⟨8, .base 0x0005c383, .LOAD (0, r 11, r 7, true, 1), .LOAD (0, r 11, r 7, true, 1)⟩,
   ⟨12, .base 0x0072c2b3, .RTYPE (r 7, r 5, r 5, .XOR), .RTYPE (r 7, r 5, r 5, .XOR)⟩,
   ⟨16, .base 0x00536333, .RTYPE (r 5, r 6, r 6, .OR), .RTYPE (r 5, r 6, r 6, .OR)⟩,
   ⟨20, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨22, .compressed 0x0585, .C_ADDI (1, r 11), .ITYPE (1, r 11, r 11, .ADDI)⟩,
   ⟨24, .compressed 0x167d, .C_ADDI (63, r 12), .ITYPE (4095, r 12, r 12, .ADDI)⟩,
   ⟨26, .compressed 0xb7e5, .C_J 2036, .JAL (2097128, r 0)⟩,
   ⟨28, .base 0x00133513, .ITYPE (1, r 6, r 10, .SLTIU), .ITYPE (1, r 6, r 10, .SLTIU)⟩,
   ⟨32, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

/-- These forms expand to the scalar instruction without a machine-state effect. -/
def expand : instruction → Option ExecutionResult
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_BEQZ (imm, reg) => some (execute_C_BEQZ imm reg)
  | .C_ADDI (imm, reg) => some (execute_C_ADDI imm reg)
  | .C_J imm => some (execute_C_J imm)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

end Discv5.Model.ByteEqual.RISCV64
