import Models.Discv5LoadBERISCV64
import Models.Discv5StoreBEImage

noncomputable section

namespace Discv5.StoreBE.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Encoding Site)

private abbrev r : BitVec 5 → regidx := .Regidx

def imageBytes : List (BitVec 8) := Image.riscv64.toList.map UInt8.toBitVec

/-- The eight sites in the final linked body. The branch and jump words
contain the resolved ELF relocations. -/
def sites : List Site :=
  [⟨0, .base 0x00361293, .SHIFTIOP (3, r 12, r 5, .SLLI), .SHIFTIOP (3, r 12, r 5, .SLLI)⟩,
   ⟨4, .base 0x00028963, .BTYPE (18, r 0, r 5, .BEQ), .BTYPE (18, r 0, r 5, .BEQ)⟩,
   ⟨8, .compressed 0x12e1, .C_ADDI (56, r 5), .ITYPE (4088, r 5, r 5, .ADDI)⟩,
   ⟨10, .base 0x0055d333, .RTYPE (r 5, r 11, r 6, .SRL), .RTYPE (r 5, r 11, r 6, .SRL)⟩,
   ⟨14, .base 0x00650023, .STORE (0, r 6, r 10, 1), .STORE (0, r 6, r 10, 1)⟩,
   ⟨18, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨20, .compressed 0xbfc5, .C_J 2040, .JAL (2097136, r 0)⟩,
   ⟨22, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

end Discv5.StoreBE.RISCV64
