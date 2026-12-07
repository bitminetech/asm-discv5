import Models.Discv5CopyImage
import Models.Discv5LoadBERISCV64

noncomputable section

namespace Discv5.Copy.RISCV64

open LeanRV64D
open Discv5.LoadBE.RISCV64 (Encoding Site)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def imageBytes : List (BitVec 8) := Image.riscv64.map UInt8.toBitVec

def sites : List Site :=
  [⟨0, .compressed 0xca09, .C_BEQZ (9, c 4), .BTYPE (18, r 0, r 12, .BEQ)⟩,
   ⟨2, .base 0x0005c283, .LOAD (0, r 11, r 5, true, 1), .LOAD (0, r 11, r 5, true, 1)⟩,
   ⟨6, .base 0x00550023, .STORE (0, r 5, r 10, 1), .STORE (0, r 5, r 10, 1)⟩,
   ⟨10, .compressed 0x0505, .C_ADDI (1, r 10), .ITYPE (1, r 10, r 10, .ADDI)⟩,
   ⟨12, .compressed 0x0585, .C_ADDI (1, r 11), .ITYPE (1, r 11, r 11, .ADDI)⟩,
   ⟨14, .compressed 0x167d, .C_ADDI (63, r 12), .ITYPE (4095, r 12, r 12, .ADDI)⟩,
   ⟨16, .compressed 0xbfc5, .C_J 2040, .JAL (2097136, r 0)⟩,
   ⟨18, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

end Discv5.Copy.RISCV64
