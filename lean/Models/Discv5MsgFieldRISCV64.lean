import Models.Discv5MsgFieldImage
import Models.Discv5LoadBERISCV64

noncomputable section

namespace Discv5.Model.MsgField.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Encoding Site)

abbrev r : BitVec 5 → regidx := .Regidx

def linkedBytes : List (BitVec 8) := Image.riscv64Bytes.map UInt8.toBitVec

def sites : List Site :=
  [⟨0, .compressed 0x6899, .C_LUI (6, r 17), .UTYPE (6, r 17, .LUI)⟩,
   ⟨2, .base 0xce088893, .ITYPE (3296, r 17, r 17, .ADDI), .ITYPE (3296, r 17, r 17, .ADDI)⟩,
   ⟨6, .base 0x011502b3, .RTYPE (r 17, r 10, r 5, .ADD), .RTYPE (r 17, r 10, r 5, .ADD)⟩,
   ⟨10, .base 0x0082b303, .LOAD (8, r 5, r 6, false, 8), .LOAD (8, r 5, r 6, false, 8)⟩,
   ⟨14, .compressed 0x929a, .C_ADD (r 5, r 6), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨16, .base 0x0182b383, .LOAD (24, r 5, r 7, false, 8), .LOAD (24, r 5, r 7, false, 8)⟩,
   ⟨20, .compressed 0x4305, .C_LI (1, r 6), .ITYPE (1, r 0, r 6, .ADDI)⟩,
   ⟨22, .base 0x00737b63, .BTYPE (22, r 7, r 6, .BGEU), .BTYPE (22, r 7, r 6, .BGEU)⟩,
   ⟨26, .base 0x00531e13, .SHIFTIOP (5, r 6, r 28, .SLLI), .SHIFTIOP (5, r 6, r 28, .SLLI)⟩,
   ⟨30, .compressed 0x9e16, .C_ADD (r 28, r 5), .RTYPE (r 5, r 28, r 28, .ADD)⟩,
   ⟨32, .compressed 0xc981, .C_BEQZ (8, .Cregidx 3), .BTYPE (16, r 0, r 11, .BEQ)⟩,
   ⟨34, .compressed 0x15fd, .C_ADDI (63, r 11), .ITYPE (4095, r 11, r 11, .ADDI)⟩,
   ⟨36, .base 0x018e3e83, .LOAD (24, r 28, r 29, false, 8), .LOAD (24, r 28, r 29, false, 8)⟩,
   ⟨40, .compressed 0x9376, .C_ADD (r 6, r 29), .RTYPE (r 29, r 6, r 6, .ADD)⟩,
   ⟨42, .compressed 0xb7f5, .C_J 2038, .JAL (2097132, r 0)⟩,
   ⟨44, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨46, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨48, .compressed 0x8572, .C_MV (r 10, r 28), .RTYPE (r 28, r 0, r 10, .ADD)⟩,
   ⟨50, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LI (value, target) => some (execute_C_LI value target)
  | .C_ADDI (value, target) => some (execute_C_ADDI value target)
  | .C_LUI (value, target) => some (execute_C_LUI value target)
  | .C_MV (target, source) => some (execute_C_MV target source)
  | .C_J distance => some (execute_C_J distance)
  | .C_ADD (target, source) => some (execute_C_ADD target source)
  | .C_BEQZ (distance, source) => some (execute_C_BEQZ distance source)
  | .C_JR target => some (execute_C_JR target)
  | _ => none

end Discv5.Model.MsgField.RISCV64
