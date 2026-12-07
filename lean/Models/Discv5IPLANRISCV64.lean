
import Models.Discv5IPLANImage
import Models.Discv5LoadBERISCV64

noncomputable section

namespace Discv5.IPLAN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Site)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def imageBytes : List (BitVec 8) := Image.riscv64.map UInt8.toBitVec

def sites : List Site :=
  [⟨0, .compressed 0x650c, .C_LD (1, c 2, c 3), .LOAD (8, r 10, r 11, false, 8)⟩,
   ⟨2, .base 0x01050613, .ITYPE (16, r 10, r 12, .ADDI), .ITYPE (16, r 10, r 12, .ADDI)⟩,
   ⟨6, .compressed 0x4291, .C_LI (4, r 5), .ITYPE (4, r 0, r 5, .ADDI)⟩,
   ⟨8, .base 0x04558863, .BTYPE (80, r 5, r 11, .BEQ), .BTYPE (80, r 5, r 11, .BEQ)⟩,
   ⟨12, .compressed 0x6214, .C_LD (0, c 4, c 5), .LOAD (0, r 12, r 13, false, 8)⟩,
   ⟨14, .compressed 0x6618, .C_LD (1, c 4, c 6), .LOAD (8, r 12, r 14, false, 8)⟩,
   ⟨16, .compressed 0xee99, .C_BNEZ (15, c 5), .BTYPE (30, r 0, r 13, .BNE)⟩,
   ⟨18, .compressed 0x4785, .C_LI (1, r 15), .ITYPE (1, r 0, r 15, .ADDI)⟩,
   ⟨20, .compressed 0x17e2, .C_SLLI (56, r 15), .SHIFTIOP (56, r 15, r 15, .SLLI)⟩,
   ⟨22, .base 0x08f70963, .BTYPE (146, r 15, r 14, .BEQ), .BTYPE (146, r 15, r 14, .BEQ)⟩,
   ⟨26, .base 0x02071793, .SHIFTIOP (32, r 14, r 15, .SLLI), .SHIFTIOP (32, r 14, r 15, .SLLI)⟩,
   ⟨30, .compressed 0x9381, .C_SRLI (32, c 7), .SHIFTIOP (32, r 15, r 15, .SRLI)⟩,
   ⟨32, .base 0x0ffff837, .UTYPE (65535, r 16, .LUI), .UTYPE (65535, r 16, .LUI)⟩,
   ⟨36, .compressed 0x0812, .C_SLLI (4, r 16), .SHIFTIOP (4, r 16, r 16, .SLLI)⟩,
   ⟨38, .base 0x07079f63, .BTYPE (126, r 16, r 15, .BNE), .BTYPE (126, r 16, r 15, .BNE)⟩,
   ⟨42, .compressed 0x0631, .C_ADDI (12, r 12), .ITYPE (12, r 12, r 12, .ADDI)⟩,
   ⟨44, .compressed 0xa035, .C_J 22, .JAL (44, r 0)⟩,
   ⟨46, .base 0x00064783, .LOAD (0, r 12, r 15, true, 1), .LOAD (0, r 12, r 15, true, 1)⟩,
   ⟨50, .base 0x0fe7f813, .ITYPE (254, r 15, r 16, .ANDI), .ITYPE (254, r 15, r 16, .ANDI)⟩,
   ⟨54, .base 0x0fc00293, .ITYPE (252, r 0, r 5, .ADDI), .ITYPE (252, r 0, r 5, .ADDI)⟩,
   ⟨58, .base 0x06580763, .BTYPE (110, r 5, r 16, .BEQ), .BTYPE (110, r 5, r 16, .BEQ)⟩,
   ⟨62, .base 0x0fe00293, .ITYPE (254, r 0, r 5, .ADDI), .ITYPE (254, r 0, r 5, .ADDI)⟩,
   ⟨66, .base 0x06579163, .BTYPE (98, r 5, r 15, .BNE), .BTYPE (98, r 5, r 15, .BNE)⟩,
   ⟨70, .base 0x00164803, .LOAD (1, r 12, r 16, true, 1), .LOAD (1, r 12, r 16, true, 1)⟩,
   ⟨74, .base 0x0c087813, .ITYPE (192, r 16, r 16, .ANDI), .ITYPE (192, r 16, r 16, .ANDI)⟩,
   ⟨78, .base 0x08000293, .ITYPE (128, r 0, r 5, .ADDI), .ITYPE (128, r 0, r 5, .ADDI)⟩,
   ⟨82, .base 0x04580b63, .BTYPE (86, r 5, r 16, .BEQ), .BTYPE (86, r 5, r 16, .BEQ)⟩,
   ⟨86, .compressed 0xa0b9, .C_J 39, .JAL (78, r 0)⟩,
   ⟨88, .base 0x00064783, .LOAD (0, r 12, r 15, true, 1), .LOAD (0, r 12, r 15, true, 1)⟩,
   ⟨92, .base 0x00164803, .LOAD (1, r 12, r 16, true, 1), .LOAD (1, r 12, r 16, true, 1)⟩,
   ⟨96, .base 0x07f00293, .ITYPE (127, r 0, r 5, .ADDI), .ITYPE (127, r 0, r 5, .ADDI)⟩,
   ⟨100, .base 0x04578263, .BTYPE (68, r 5, r 15, .BEQ), .BTYPE (68, r 5, r 15, .BEQ)⟩,
   ⟨104, .compressed 0x42a9, .C_LI (10, r 5), .ITYPE (10, r 0, r 5, .ADDI)⟩,
   ⟨106, .base 0x02578f63, .BTYPE (62, r 5, r 15, .BEQ), .BTYPE (62, r 5, r 15, .BEQ)⟩,
   ⟨110, .base 0x0ac00293, .ITYPE (172, r 0, r 5, .ADDI), .ITYPE (172, r 0, r 5, .ADDI)⟩,
   ⟨114, .base 0x00579863, .BTYPE (16, r 5, r 15, .BNE), .BTYPE (16, r 5, r 15, .BNE)⟩,
   ⟨118, .base 0x0f087293, .ITYPE (240, r 16, r 5, .ANDI), .ITYPE (240, r 16, r 5, .ANDI)⟩,
   ⟨122, .compressed 0x46c1, .C_LI (16, r 13), .ITYPE (16, r 0, r 13, .ADDI)⟩,
   ⟨124, .base 0x02d28663, .BTYPE (44, r 13, r 5, .BEQ), .BTYPE (44, r 13, r 5, .BEQ)⟩,
   ⟨128, .compressed 0xa015, .C_J 18, .JAL (36, r 0)⟩,
   ⟨130, .base 0x0c000293, .ITYPE (192, r 0, r 5, .ADDI), .ITYPE (192, r 0, r 5, .ADDI)⟩,
   ⟨134, .base 0x00579763, .BTYPE (14, r 5, r 15, .BNE), .BTYPE (14, r 5, r 15, .BNE)⟩,
   ⟨138, .base 0x0a800293, .ITYPE (168, r 0, r 5, .ADDI), .ITYPE (168, r 0, r 5, .ADDI)⟩,
   ⟨142, .base 0x00580d63, .BTYPE (26, r 5, r 16, .BEQ), .BTYPE (26, r 5, r 16, .BEQ)⟩,
   ⟨146, .compressed 0xa809, .C_J 9, .JAL (18, r 0)⟩,
   ⟨148, .base 0x0a900293, .ITYPE (169, r 0, r 5, .ADDI), .ITYPE (169, r 0, r 5, .ADDI)⟩,
   ⟨152, .base 0x00579663, .BTYPE (12, r 5, r 15, .BNE), .BTYPE (12, r 5, r 15, .BNE)⟩,
   ⟨156, .base 0x0fe00293, .ITYPE (254, r 0, r 5, .ADDI), .ITYPE (254, r 0, r 5, .ADDI)⟩,
   ⟨160, .base 0x00580463, .BTYPE (8, r 5, r 16, .BEQ), .BTYPE (8, r 5, r 16, .BEQ)⟩,
   ⟨164, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨166, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨168, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨170, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand (i : instruction) : Option ExecutionResult :=
  match i with
  | .C_LD (off, src, dst) => some (execute_C_LD off src dst)
  | .C_BNEZ (off, src) => some (execute_C_BNEZ off src)
  | .C_SRLI (amount, dst) => some (execute_C_SRLI amount dst)
  | _ => Discv5.LoadBE.RISCV64.expand i

end Discv5.IPLAN.RISCV64
