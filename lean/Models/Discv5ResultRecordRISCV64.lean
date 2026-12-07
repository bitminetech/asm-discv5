import Models.Discv5ResultRecordImage
import Models.Discv5LoadBERISCV64

noncomputable section

namespace Discv5.Model.ResultRecord.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Encoding Site)

abbrev r : BitVec 5 → regidx := .Regidx

def linkedBytes : List (BitVec 8) := Image.riscv64Bytes.map UInt8.toBitVec

def sites : List Site :=
  [⟨0, .compressed 0xe981, .C_BNEZ (8, .Cregidx 3), .BTYPE (16, r 0, r 11, .BNE)⟩,
   ⟨2, .base 0x00853283, .LOAD (8, r 10, r 5, false, 8), .LOAD (8, r 10, r 5, false, 8)⟩,
   ⟨6, .base 0x0b82b583, .LOAD (184, r 5, r 11, false, 8), .LOAD (184, r 5, r 11, false, 8)⟩,
   ⟨10, .base 0x0c028513, .ITYPE (192, r 5, r 10, .ADDI), .ITYPE (192, r 5, r 10, .ADDI)⟩,
   ⟨14, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨16, .base 0x09058513, .ITYPE (144, r 11, r 10, .ADDI), .ITYPE (144, r 11, r 10, .ADDI)⟩,
   ⟨20, .compressed 0x65cc, .C_LD (17, .Cregidx 3, .Cregidx 3), .LOAD (136, r 11, r 11, false, 8)⟩,
   ⟨22, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_BNEZ (distance, source) => some (execute_C_BNEZ distance source)
  | .C_LD (offset, source, target) => some (execute_C_LD offset source target)
  | .C_JR target => some (execute_C_JR target)
  | _ => none

end Discv5.Model.ResultRecord.RISCV64
