import Models.Discv5PrefixEqualImage
import Models.Discv5LoadBERISCV64

noncomputable section

namespace Discv5.Model.PrefixEqual.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Encoding Site Machine encodingAt decodeAt)

abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def linkedBytes : List (BitVec 8) := Image.riscv64Bytes.map UInt8.toBitVec

/-- Instruction sites from the linked RV64GC comparator. The two compressed
branch displacements are those in the linked symbol after relocation. -/
def sites : List Site :=
  [⟨0, .compressed 0x42a1, .C_LI (8, r 5), .ITYPE (8, r 0, r 5, .ADDI)⟩,
   ⟨2, .compressed 0x4301, .C_LI (0, r 6), .ITYPE (0, r 0, r 6, .ADDI)⟩,
   ⟨4, .base 0x00566d63, .BTYPE (26, r 5, r 12, .BLTU), .BTYPE (26, r 5, r 12, .BLTU)⟩,
   ⟨8, .base 0x00054683, .LOAD (0, r 10, r 13, true, 1), .LOAD (0, r 10, r 13, true, 1)⟩,
   ⟨12, .base 0x0005c703, .LOAD (0, r 11, r 14, true, 1), .LOAD (0, r 11, r 14, true, 1)⟩,
   ⟨16, .compressed 0x8eb9, .C_XOR (c 5, c 6), .RTYPE (r 14, r 13, r 13, .XOR)⟩,
   ⟨18, .base 0x00d36333, .RTYPE (r 13, r 6, r 6, .OR), .RTYPE (r 13, r 6, r 6, .OR)⟩,
   ⟨22, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨24, .compressed 0x0585, .C_ADDI (1, r 11), .ITYPE (1, r 11, r 11, .ADDI)⟩,
   ⟨26, .compressed 0x1661, .C_ADDI (56, r 12), .ITYPE (4088, r 12, r 12, .ADDI)⟩,
   ⟨28, .compressed 0xb7e5, .C_J 2036, .JAL (2097128, r 0)⟩,
   ⟨30, .compressed 0xce01, .C_BEQZ (12, c 4), .BTYPE (24, r 0, r 12, .BEQ)⟩,
   ⟨32, .base 0x00054683, .LOAD (0, r 10, r 13, true, 1), .LOAD (0, r 10, r 13, true, 1)⟩,
   ⟨36, .base 0x0005c703, .LOAD (0, r 11, r 14, true, 1), .LOAD (0, r 11, r 14, true, 1)⟩,
   ⟨40, .compressed 0x8eb9, .C_XOR (c 5, c 6), .RTYPE (r 14, r 13, r 13, .XOR)⟩,
   ⟨42, .base 0x40c287b3, .RTYPE (r 12, r 5, r 15, .SUB), .RTYPE (r 12, r 5, r 15, .SUB)⟩,
   ⟨46, .base 0x00f6d6b3, .RTYPE (r 15, r 13, r 13, .SRL), .RTYPE (r 15, r 13, r 13, .SRL)⟩,
   ⟨50, .base 0x00d36333, .RTYPE (r 13, r 6, r 6, .OR), .RTYPE (r 13, r 6, r 6, .OR)⟩,
   ⟨54, .base 0x00133513, .ITYPE (1, r 6, r 10, .SLTIU), .ITYPE (1, r 6, r 10, .SLTIU)⟩,
   ⟨58, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

/-- These forms expand to the scalar instruction without a machine-state effect. -/
def expand : instruction → Option ExecutionResult
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_BEQZ (imm, reg) => some (execute_C_BEQZ imm reg)
  | .C_ADDI (imm, reg) => some (execute_C_ADDI imm reg)
  | .C_XOR (dst, rhs) => some (execute_C_XOR dst rhs)
  | .C_J imm => some (execute_C_J imm)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

end Discv5.Model.PrefixEqual.RISCV64
