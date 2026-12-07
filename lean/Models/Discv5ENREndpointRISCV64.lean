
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
  [⟨0, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨2, .compressed 0xe194, .C_SD (0, c 3, c 5), .STORE (0, r 13, r 11, 8)⟩,
   ⟨4, .compressed 0xe594, .C_SD (1, c 3, c 5), .STORE (8, r 13, r 11, 8)⟩,
   ⟨6, .compressed 0xe994, .C_SD (2, c 3, c 5), .STORE (16, r 13, r 11, 8)⟩,
   ⟨8, .compressed 0xed94, .C_SD (3, c 3, c 5), .STORE (24, r 13, r 11, 8)⟩,
   ⟨10, .compressed 0x7d30, .C_LD (15, c 2, c 4), .LOAD (120, r 10, r 12, false, 8)⟩,
   ⟨12, .base 0x00367693, .ITYPE (3, r 12, r 13, .ANDI), .ITYPE (3, r 12, r 13, .ANDI)⟩,
   ⟨16, .compressed 0x470d, .C_LI (3, r 14), .ITYPE (3, r 0, r 14, .ADDI)⟩,
   ⟨18, .base 0x00e69c63, .BTYPE (24, r 14, r 13, .BNE), .BTYPE (24, r 14, r 13, .BNE)⟩,
   ⟨22, .compressed 0x6d34, .C_LD (11, c 2, c 5), .LOAD (88, r 10, r 13, false, 8)⟩,
   ⟨24, .compressed 0xca89, .C_BEQZ (9, c 5), .BTYPE (18, r 0, r 13, .BEQ)⟩,
   ⟨26, .compressed 0xe194, .C_SD (0, c 3, c 5), .STORE (0, r 13, r 11, 8)⟩,
   ⟨28, .compressed 0x4691, .C_LI (4, r 13), .ITYPE (4, r 0, r 13, .ADDI)⟩,
   ⟨30, .compressed 0xe594, .C_SD (1, c 3, c 5), .STORE (8, r 13, r 11, 8)⟩,
   ⟨32, .base 0x05056683, .LOAD (80, r 10, r 13, true, 4), .LOAD (80, r 10, r 13, true, 4)⟩,
   ⟨36, .compressed 0xc994, .C_SW (4, c 3, c 5), .STORE (16, r 13, r 11, 4)⟩,
   ⟨38, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨40, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨42, .base 0x00467693, .ITYPE (4, r 12, r 13, .ANDI), .ITYPE (4, r 12, r 13, .ANDI)⟩,
   ⟨46, .compressed 0xc685, .C_BEQZ (20, c 5), .BTYPE (40, r 0, r 13, .BEQ)⟩,
   ⟨48, .base 0x00867693, .ITYPE (8, r 12, r 13, .ANDI), .ITYPE (8, r 12, r 13, .ANDI)⟩,
   ⟨52, .compressed 0xe691, .C_BNEZ (6, c 5), .BTYPE (12, r 0, r 13, .BNE)⟩,
   ⟨54, .base 0x00267693, .ITYPE (2, r 12, r 13, .ANDI), .ITYPE (2, r 12, r 13, .ANDI)⟩,
   ⟨58, .compressed 0xce91, .C_BEQZ (14, c 5), .BTYPE (28, r 0, r 13, .BEQ)⟩,
   ⟨60, .compressed 0x6d34, .C_LD (11, c 2, c 5), .LOAD (88, r 10, r 13, false, 8)⟩,
   ⟨62, .compressed 0xa011, .C_J 2, .JAL (4, r 0)⟩,
   ⟨64, .compressed 0x7934, .C_LD (14, c 2, c 5), .LOAD (112, r 10, r 13, false, 8)⟩,
   ⟨66, .compressed 0xca91, .C_BEQZ (10, c 5), .BTYPE (20, r 0, r 13, .BEQ)⟩,
   ⟨68, .compressed 0xe194, .C_SD (0, c 3, c 5), .STORE (0, r 13, r 11, 8)⟩,
   ⟨70, .compressed 0x4699, .C_LI (6, r 13), .ITYPE (6, r 0, r 13, .ADDI)⟩,
   ⟨72, .compressed 0xe594, .C_SD (1, c 3, c 5), .STORE (8, r 13, r 11, 8)⟩,
   ⟨74, .compressed 0x7134, .C_LD (12, c 2, c 5), .LOAD (96, r 10, r 13, false, 8)⟩,
   ⟨76, .compressed 0xe994, .C_SD (2, c 3, c 5), .STORE (16, r 13, r 11, 8)⟩,
   ⟨78, .compressed 0x7534, .C_LD (13, c 2, c 5), .LOAD (104, r 10, r 13, false, 8)⟩,
   ⟨80, .compressed 0xed94, .C_SD (3, c 3, c 5), .STORE (24, r 13, r 11, 8)⟩,
   ⟨82, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨84, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩,
   ⟨86, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨88, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_SD (offset, base, src) => some (Functions.execute_C_SD offset base src)
  | .C_SW (offset, base, src) => some (Functions.execute_C_SW offset base src)
  | .C_LD (offset, base, dst) => some (Functions.execute_C_LD offset base dst)
  | .C_BNEZ (offset, src) => some (Functions.execute_C_BNEZ offset src)
  | other => Discv5.LoadBE.RISCV64.expand other

end Discv5.ENREndpoint.RISCV64
