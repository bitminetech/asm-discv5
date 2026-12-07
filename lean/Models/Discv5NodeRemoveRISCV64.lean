import Models.Discv5NodeRemoveImage
import Models.Discv5LoadBERISCV64

noncomputable section

namespace Discv5.Model.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Encoding Site)

abbrev r : BitVec 5 → regidx := .Regidx

def linkedBytes : List (BitVec 8) := Image.riscv64Bytes.map UInt8.toBitVec

def sites : List Site :=
  [⟨0, .base 0x0685c283, .LOAD (104, r 11, r 5, true, 1), .LOAD (104, r 11, r 5, true, 1)⟩,
   ⟨4, .base 0x0695c303, .LOAD (105, r 11, r 6, true, 1), .LOAD (105, r 11, r 6, true, 1)⟩,
   ⟨8, .base 0x06058423, .STORE (104, r 0, r 11, 1), .STORE (104, r 0, r 11, 1)⟩,
   ⟨12, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨14, .base 0x05129f63, .BTYPE (94, r 17, r 5, .BNE), .BTYPE (94, r 17, r 5, .BNE)⟩,
   ⟨18, .base 0x00853383, .LOAD (8, r 10, r 7, false, 8), .LOAD (8, r 10, r 7, false, 8)⟩,
   ⟨22, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨24, .base 0x83088893, .ITYPE (2096, r 17, r 17, .ADDI), .ITYPE (2096, r 17, r 17, .ADDI)⟩,
   ⟨28, .compressed 0x93c6, .C_ADD (r 7, r 17), .RTYPE (r 17, r 7, r 7, .ADD)⟩,
   ⟨30, .base 0x1ba00e13, .ITYPE (442, r 0, r 28, .ADDI), .ITYPE (442, r 0, r 28, .ADDI)⟩,
   ⟨34, .compressed 0x4e81, .C_LI (0, r 29), .ITYPE (0, r 0, r 29, .ADDI)⟩,
   ⟨36, .base 0x0683cf03, .LOAD (104, r 7, r 30, true, 1), .LOAD (104, r 7, r 30, true, 1)⟩,
   ⟨40, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨42, .base 0x011f1f63, .BTYPE (30, r 17, r 30, .BNE), .BTYPE (30, r 17, r 30, .BNE)⟩,
   ⟨46, .base 0x0693cf03, .LOAD (105, r 7, r 30, true, 1), .LOAD (105, r 7, r 30, true, 1)⟩,
   ⟨50, .base 0x006f1b63, .BTYPE (22, r 6, r 30, .BNE), .BTYPE (22, r 6, r 30, .BNE)⟩,
   ⟨54, .base 0x000e8863, .BTYPE (16, r 0, r 29, .BEQ), .BTYPE (16, r 0, r 29, .BEQ)⟩,
   ⟨58, .base 0x0783bf03, .LOAD (120, r 7, r 30, false, 8), .LOAD (120, r 7, r 30, false, 8)⟩,
   ⟨62, .base 0x078ebf83, .LOAD (120, r 29, r 31, false, 8), .LOAD (120, r 29, r 31, false, 8)⟩,
   ⟨66, .base 0x01ff6363, .BTYPE (6, r 31, r 30, .BLTU), .BTYPE (6, r 31, r 30, .BLTU)⟩,
   ⟨70, .compressed 0x8e9e, .C_MV (r 29, r 7), .RTYPE (r 7, r 0, r 29, .ADD)⟩,
   ⟨72, .base 0x1c038393, .ITYPE (448, r 7, r 7, .ADDI), .ITYPE (448, r 7, r 7, .ADDI)⟩,
   ⟨76, .compressed 0x1e7d, .C_ADDI (63, r 28), .ITYPE (4095, r 28, r 28, .ADDI)⟩,
   ⟨78, .base 0xfc0e1be3, .BTYPE (8150, r 0, r 28, .BNE), .BTYPE (8150, r 0, r 28, .BNE)⟩,
   ⟨82, .base 0x000e8d63, .BTYPE (26, r 0, r 29, .BEQ), .BTYPE (26, r 0, r 29, .BEQ)⟩,
   ⟨86, .compressed 0x4f05, .C_LI (1, r 30), .ITYPE (1, r 0, r 30, .ADDI)⟩,
   ⟨88, .base 0x07ee8423, .STORE (104, r 30, r 29, 1), .STORE (104, r 30, r 29, 1)⟩,
   ⟨92, .base 0x060e8523, .STORE (106, r 0, r 29, 1), .STORE (106, r 0, r 29, 1)⟩,
   ⟨96, .base 0x060e85a3, .STORE (107, r 0, r 29, 1), .STORE (107, r 0, r 29, 1)⟩,
   ⟨100, .base 0x01853f03, .LOAD (24, r 10, r 30, false, 8), .LOAD (24, r 10, r 30, false, 8)⟩,
   ⟨104, .base 0x09eeb023, .STORE (128, r 30, r 29, 8), .STORE (128, r 30, r 29, 8)⟩,
   ⟨108, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LI (value, target) => some (execute_C_LI value target)
  | .C_ADDI (value, target) => some (execute_C_ADDI value target)
  | .C_LUI (value, target) => some (execute_C_LUI value target)
  | .C_MV (target, source) => some (execute_C_MV target source)
  | .C_ADD (target, source) => some (execute_C_ADD target source)
  | .C_JR target => some (execute_C_JR target)
  | _ => none

end Discv5.Model.NodeRemove.RISCV64
