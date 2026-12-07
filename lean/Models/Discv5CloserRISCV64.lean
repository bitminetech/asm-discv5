import Models.Discv5CloserImage
import Models.Discv5LoadBERISCV64

noncomputable section

namespace Discv5.Model.Closer.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Encoding Site)

abbrev r : BitVec 5 → regidx := .Regidx

def linkedBytes : List (BitVec 8) := Image.riscv64Bytes.map UInt8.toBitVec

def sites : List Site :=
  [⟨0, .compressed 0x4281, .C_LI (0, r 5), .ITYPE (0, r 0, r 5, .ADDI)⟩,
   ⟨2, .base 0x00550333, .RTYPE (r 5, r 10, r 6, .ADD), .RTYPE (r 5, r 10, r 6, .ADD)⟩,
   ⟨6, .base 0x00034303, .LOAD (0, r 6, r 6, true, 1), .LOAD (0, r 6, r 6, true, 1)⟩,
   ⟨10, .base 0x005583b3, .RTYPE (r 5, r 11, r 7, .ADD), .RTYPE (r 5, r 11, r 7, .ADD)⟩,
   ⟨14, .base 0x0003c383, .LOAD (0, r 7, r 7, true, 1), .LOAD (0, r 7, r 7, true, 1)⟩,
   ⟨18, .base 0x00560e33, .RTYPE (r 5, r 12, r 28, .ADD), .RTYPE (r 5, r 12, r 28, .ADD)⟩,
   ⟨22, .base 0x000e4e03, .LOAD (0, r 28, r 28, true, 1), .LOAD (0, r 28, r 28, true, 1)⟩,
   ⟨26, .base 0x01c34333, .RTYPE (r 28, r 6, r 6, .XOR), .RTYPE (r 28, r 6, r 6, .XOR)⟩,
   ⟨30, .base 0x01c3c3b3, .RTYPE (r 28, r 7, r 7, .XOR), .RTYPE (r 28, r 7, r 7, .XOR)⟩,
   ⟨34, .base 0x00731963, .BTYPE (18, r 7, r 6, .BNE), .BTYPE (18, r 7, r 6, .BNE)⟩,
   ⟨38, .compressed 0x0285, .C_ADDI (1, r 5), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   ⟨40, .base 0x02000e13, .ITYPE (32, r 0, r 28, .ADDI), .ITYPE (32, r 0, r 28, .ADDI)⟩,
   ⟨44, .base 0xfdc2ebe3, .BTYPE (8150, r 28, r 5, .BLTU), .BTYPE (8150, r 28, r 5, .BLTU)⟩,
   ⟨48, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨50, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨52, .base 0x00733533, .RTYPE (r 7, r 6, r 10, .SLTU), .RTYPE (r 7, r 6, r 10, .SLTU)⟩,
   ⟨56, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LI (value, target) => some (execute_C_LI value target)
  | .C_ADDI (value, target) => some (execute_C_ADDI value target)
  | .C_JR target => some (execute_C_JR target)
  | _ => none

end Discv5.Model.Closer.RISCV64
