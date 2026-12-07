import Models.Discv5NodeCountImage
import Models.Discv5LoadBERISCV64

noncomputable section

namespace Discv5.Model.NodeCount.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Encoding Site)

abbrev r : BitVec 5 → regidx := .Regidx

def linkedBytes : List (BitVec 8) := Image.riscv64Bytes.map UInt8.toBitVec

def sites : List Site :=
  [⟨0, .base 0x00853283, .LOAD (8, r 10, r 5, false, 8), .LOAD (8, r 10, r 5, false, 8)⟩,
   ⟨4, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨6, .base 0x83088893, .ITYPE (2096, r 17, r 17, .ADDI), .ITYPE (2096, r 17, r 17, .ADDI)⟩,
   ⟨10, .base 0x01128333, .RTYPE (r 17, r 5, r 6, .ADD), .RTYPE (r 17, r 5, r 6, .ADD)⟩,
   ⟨14, .base 0x1ba00393, .ITYPE (442, r 0, r 7, .ADDI), .ITYPE (442, r 0, r 7, .ADDI)⟩,
   ⟨18, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨20, .compressed 0x4e01, .C_LI (0, r 28), .ITYPE (0, r 0, r 28, .ADDI)⟩,
   ⟨22, .compressed 0x4e81, .C_LI (0, r 29), .ITYPE (0, r 0, r 29, .ADDI)⟩,
   ⟨24, .base 0x06834283, .LOAD (104, r 6, r 5, true, 1), .LOAD (104, r 6, r 5, true, 1)⟩,
   ⟨28, .base 0x00029663, .BTYPE (12, r 0, r 5, .BNE), .BTYPE (12, r 0, r 5, .BNE)⟩,
   ⟨32, .base 0x020e1463, .BTYPE (40, r 0, r 28, .BNE), .BTYPE (40, r 0, r 28, .BNE)⟩,
   ⟨36, .compressed 0x8e1a, .C_MV (r 28, r 6), .RTYPE (r 6, r 0, r 28, .ADD)⟩,
   ⟨38, .compressed 0xa00d, .C_J 17, .JAL (34, r 0)⟩,
   ⟨40, .base 0x02c29063, .BTYPE (32, r 12, r 5, .BNE), .BTYPE (32, r 12, r 5, .BNE)⟩,
   ⟨44, .base 0x06934283, .LOAD (105, r 6, r 5, true, 1), .LOAD (105, r 6, r 5, true, 1)⟩,
   ⟨48, .base 0x00b29c63, .BTYPE (24, r 11, r 5, .BNE), .BTYPE (24, r 11, r 5, .BNE)⟩,
   ⟨52, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨54, .base 0x000e8863, .BTYPE (16, r 0, r 29, .BEQ), .BTYPE (16, r 0, r 29, .BEQ)⟩,
   ⟨58, .base 0x07833283, .LOAD (120, r 6, r 5, false, 8), .LOAD (120, r 6, r 5, false, 8)⟩,
   ⟨62, .base 0x078ebf03, .LOAD (120, r 29, r 30, false, 8), .LOAD (120, r 29, r 30, false, 8)⟩,
   ⟨66, .base 0x01e2f363, .BTYPE (6, r 30, r 5, .BGEU), .BTYPE (6, r 30, r 5, .BGEU)⟩,
   ⟨70, .compressed 0x8e9a, .C_MV (r 29, r 6), .RTYPE (r 6, r 0, r 29, .ADD)⟩,
   ⟨72, .base 0x1c030313, .ITYPE (448, r 6, r 6, .ADDI), .ITYPE (448, r 6, r 6, .ADDI)⟩,
   ⟨76, .compressed 0x13fd, .C_ADDI (63, r 7), .ITYPE (4095, r 7, r 7, .ADDI)⟩,
   ⟨78, .base 0xfc0395e3, .BTYPE (8138, r 0, r 7, .BNE), .BTYPE (8138, r 0, r 7, .BNE)⟩,
   ⟨82, .compressed 0x85f2, .C_MV (r 11, r 28), .RTYPE (r 28, r 0, r 11, .ADD)⟩,
   ⟨84, .compressed 0x8676, .C_MV (r 12, r 29), .RTYPE (r 29, r 0, r 12, .ADD)⟩,
   ⟨86, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LI (value, target) => some (execute_C_LI value target)
  | .C_ADDI (value, target) => some (execute_C_ADDI value target)
  | .C_LUI (value, target) => some (execute_C_LUI value target)
  | .C_MV (target, source) => some (execute_C_MV target source)
  | .C_J distance => some (execute_C_J distance)
  | .C_JR target => some (execute_C_JR target)
  | _ => none

end Discv5.Model.NodeCount.RISCV64
