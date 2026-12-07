
import Models.Discv5ENREndpointImage
import Models.Discv5LoadBERISCV64

noncomputable section

namespace Discv5.ENREndpoint.RISCV64
open LeanRV64D
open Discv5.LoadBE.RISCV64 (Site)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def imageBytes : List (BitVec 8) := Image.riscv64.map UInt8.toBitVec

def sites : List Site :=
  [⟨0, .base 0x0005b023, .STORE (0, r 0, r 11, 8), .STORE (0, r 0, r 11, 8)⟩,
   ⟨4, .base 0x0005b423, .STORE (8, r 0, r 11, 8), .STORE (8, r 0, r 11, 8)⟩,
   ⟨8, .base 0x0005b823, .STORE (16, r 0, r 11, 8), .STORE (16, r 0, r 11, 8)⟩,
   ⟨12, .base 0x0005bc23, .STORE (24, r 0, r 11, 8), .STORE (24, r 0, r 11, 8)⟩,
   ⟨16, .base 0x07853283, .LOAD (120, r 10, r 5, false, 8), .LOAD (120, r 10, r 5, false, 8)⟩,
   ⟨20, .base 0x0032f313, .ITYPE (3, r 5, r 6, .ANDI), .ITYPE (3, r 5, r 6, .ANDI)⟩,
   ⟨24, .compressed 0x438d, .C_LI (3, r 7), .ITYPE (3, r 0, r 7, .ADDI)⟩,
   ⟨26, .base 0x02731163, .BTYPE (34, r 7, r 6, .BNE), .BTYPE (34, r 7, r 6, .BNE)⟩,
   ⟨30, .base 0x05853303, .LOAD (88, r 10, r 6, false, 8), .LOAD (88, r 10, r 6, false, 8)⟩,
   ⟨34, .base 0x00030d63, .BTYPE (26, r 0, r 6, .BEQ), .BTYPE (26, r 0, r 6, .BEQ)⟩,
   ⟨38, .base 0x0065b023, .STORE (0, r 6, r 11, 8), .STORE (0, r 6, r 11, 8)⟩,
   ⟨42, .compressed 0x4311, .C_LI (4, r 6), .ITYPE (4, r 0, r 6, .ADDI)⟩,
   ⟨44, .base 0x0065b423, .STORE (8, r 6, r 11, 8), .STORE (8, r 6, r 11, 8)⟩,
   ⟨48, .base 0x05056303, .LOAD (80, r 10, r 6, true, 4), .LOAD (80, r 10, r 6, true, 4)⟩,
   ⟨52, .base 0x0065a823, .STORE (16, r 6, r 11, 4), .STORE (16, r 6, r 11, 4)⟩,
   ⟨56, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨58, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨60, .base 0x00c2f313, .ITYPE (12, r 5, r 6, .ANDI), .ITYPE (12, r 5, r 6, .ANDI)⟩,
   ⟨64, .compressed 0x43b1, .C_LI (12, r 7), .ITYPE (12, r 0, r 7, .ADDI)⟩,
   ⟨66, .base 0x02731563, .BTYPE (42, r 7, r 6, .BNE), .BTYPE (42, r 7, r 6, .BNE)⟩,
   ⟨70, .base 0x07053303, .LOAD (112, r 10, r 6, false, 8), .LOAD (112, r 10, r 6, false, 8)⟩,
   ⟨74, .base 0x02030163, .BTYPE (34, r 0, r 6, .BEQ), .BTYPE (34, r 0, r 6, .BEQ)⟩,
   ⟨78, .base 0x0065b023, .STORE (0, r 6, r 11, 8), .STORE (0, r 6, r 11, 8)⟩,
   ⟨82, .compressed 0x4319, .C_LI (6, r 6), .ITYPE (6, r 0, r 6, .ADDI)⟩,
   ⟨84, .base 0x0065b423, .STORE (8, r 6, r 11, 8), .STORE (8, r 6, r 11, 8)⟩,
   ⟨88, .base 0x06053303, .LOAD (96, r 10, r 6, false, 8), .LOAD (96, r 10, r 6, false, 8)⟩,
   ⟨92, .base 0x0065b823, .STORE (16, r 6, r 11, 8), .STORE (16, r 6, r 11, 8)⟩,
   ⟨96, .base 0x06853303, .LOAD (104, r 10, r 6, false, 8), .LOAD (104, r 10, r 6, false, 8)⟩,
   ⟨100, .base 0x0065bc23, .STORE (24, r 6, r 11, 8), .STORE (24, r 6, r 11, 8)⟩,
   ⟨104, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨106, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨108, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨110, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult := Discv5.LoadBE.RISCV64.expand

end Discv5.ENREndpoint.RISCV64
