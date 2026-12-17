import Models.Discv5OnNodesImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.OnNodes.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LogDistance.RISCV64 (Encoding Site)
open Discv5.Bucket.RISCV64 (storeSite loadSite)

private abbrev r : BitVec 5 → regidx := .Regidx

private abbrev c : BitVec 3 → cregidx := .Cregidx

def lowProduct : mul_op := ⟨.Low, .Signed, .Signed⟩

def linkedBytes : List (BitVec 8) := Image.riscv64.map UInt8.toBitVec

def sites : List Site :=
  [⟨0, .compressed 0x7159, .C_ADDI16SP (-7), .ITYPE (-112, r 2, r 2, .ADDI)⟩,
   storeSite 2 0xe006 0 (r 1),
   storeSite 4 0xe422 1 (r 8),
   storeSite 6 0xe826 2 (r 9),
   storeSite 8 0xec4a 3 (r 18),
   storeSite 10 0xf04e 4 (r 19),
   storeSite 12 0xf452 5 (r 20),
   storeSite 14 0xf856 6 (r 21),
   storeSite 16 0xfc5a 7 (r 22),
   storeSite 18 0xe0de 8 (r 23),
   storeSite 20 0xe4e2 9 (r 24),
   storeSite 22 0xe8e6 10 (r 25),
   storeSite 24 0xecea 11 (r 26),
   storeSite 26 0xf0ee 12 (r 27),
   ⟨28, .compressed 0x8d2a, .C_MV (r 26, r 10), .RTYPE (r 10, r 0, r 26, .ADD)⟩,
   ⟨30, .base 0x048d3283, .LOAD (72, r 26, r 5, false, 8), .LOAD (72, r 26, r 5, false, 8)⟩,
   ⟨34, .compressed 0x48a1, .C_LI (8, r 17), .ITYPE (8, r 0, r 17, .ADDI)⟩,
   ⟨36, .base 0x11129d63, .BTYPE (282, r 17, r 5, .BNE), .BTYPE (282, r 17, r 5, .BNE)⟩,
   ⟨40, .compressed 0x4585, .C_LI (1, r 11), .ITYPE (1, r 0, r 11, .ADDI)⟩,
   ⟨42, .base 0xe96ff0ef, .JAL (-2410, r 1), .JAL (-2410, r 1)⟩,
   ⟨46, .compressed 0x85aa, .C_MV (r 11, r 10), .RTYPE (r 10, r 0, r 11, .ADD)⟩,
   ⟨48, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨50, .base 0xeceff0ef, .JAL (-2354, r 1), .JAL (-2354, r 1)⟩,
   ⟨54, .base 0x10058463, .BTYPE (264, r 0, r 11, .BEQ), .BTYPE (264, r 0, r 11, .BEQ)⟩,
   ⟨58, .compressed 0x8baa, .C_MV (r 23, r 10), .RTYPE (r 10, r 0, r 23, .ADD)⟩,
   ⟨60, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨62, .compressed 0x4589, .C_LI (2, r 11), .ITYPE (2, r 0, r 11, .ADDI)⟩,
   ⟨64, .base 0xe80ff0ef, .JAL (-2432, r 1), .JAL (-2432, r 1)⟩,
   ⟨68, .base 0x0e050d63, .BTYPE (250, r 0, r 10, .BEQ), .BTYPE (250, r 0, r 10, .BEQ)⟩,
   ⟨72, .compressed 0x8b2a, .C_MV (r 22, r 10), .RTYPE (r 10, r 0, r 22, .ADD)⟩,
   ⟨74, .base 0x000b3283, .LOAD (0, r 22, r 5, false, 8), .LOAD (0, r 22, r 5, false, 8)⟩,
   ⟨78, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨80, .base 0x0f129763, .BTYPE (238, r 17, r 5, .BNE), .BTYPE (238, r 17, r 5, .BNE)⟩,
   ⟨84, .base 0x040d0513, .ITYPE (64, r 26, r 10, .ADDI), .ITYPE (64, r 26, r 10, .ADDI)⟩,
   ⟨88, .compressed 0x45a1, .C_LI (8, r 11), .ITYPE (8, r 0, r 11, .ADDI)⟩,
   ⟨90, .base 0xb97fc0ef, .JAL (-13418, r 1), .JAL (-13418, r 1)⟩,
   ⟨94, .compressed 0x862a, .C_MV (r 12, r 10), .RTYPE (r 10, r 0, r 12, .ADD)⟩,
   ⟨96, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨98, .base 0x0b0d0593, .ITYPE (176, r 26, r 11, .ADDI), .ITYPE (176, r 26, r 11, .ADDI)⟩,
   ⟨102, .compressed 0x468d, .C_LI (3, r 13), .ITYPE (3, r 0, r 13, .ADDI)⟩,
   ⟨104, .base 0xcc8fe0ef, .JAL (-6968, r 1), .JAL (-6968, r 1)⟩,
   ⟨108, .compressed 0xc969, .C_BEQZ (105, c 2), .BTYPE (210, r 0, r 10, .BEQ)⟩,
   ⟨110, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨112, .compressed 0x4a81, .C_LI (0, r 21), .ITYPE (0, r 0, r 21, .ADDI)⟩,
   ⟨114, .base 0x07e4c283, .LOAD (126, r 9, r 5, true, 1), .LOAD (126, r 9, r 5, true, 1)⟩,
   ⟨118, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨120, .base 0x03129563, .BTYPE (42, r 17, r 5, .BNE), .BTYPE (42, r 17, r 5, .BNE)⟩,
   ⟨124, .base 0x07f4c283, .LOAD (127, r 9, r 5, true, 1), .LOAD (127, r 9, r 5, true, 1)⟩,
   ⟨128, .base 0x73800313, .ITYPE (1848, r 0, r 6, .ADDI), .ITYPE (1848, r 0, r 6, .ADDI)⟩,
   ⟨132, .base 0x026282b3, .MUL (r 6, r 5, r 5, lowProduct), .MUL (r 6, r 5, r 5, lowProduct)⟩,
   ⟨136, .base 0x008d3303, .LOAD (8, r 26, r 6, false, 8), .LOAD (8, r 26, r 6, false, 8)⟩,
   ⟨140, .base 0x0003a8b7, .UTYPE (58, r 17, .LUI), .UTYPE (58, r 17, .LUI)⟩,
   ⟨144, .base 0x1b088893, .ITYPE (432, r 17, r 17, .ADDI), .ITYPE (432, r 17, r 17, .ADDI)⟩,
   ⟨148, .compressed 0x9346, .C_ADD (r 6, r 17), .RTYPE (r 17, r 6, r 6, .ADD)⟩,
   ⟨150, .compressed 0x929a, .C_ADD (r 5, r 6), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨152, .base 0x0202b303, .LOAD (32, r 5, r 6, false, 8), .LOAD (32, r 5, r 6, false, 8)⟩,
   ⟨156, .base 0x00030363, .BTYPE (6, r 0, r 6, .BEQ), .BTYPE (6, r 0, r 6, .BEQ)⟩,
   ⟨160, .compressed 0x8a96, .C_MV (r 21, r 5), .RTYPE (r 5, r 0, r 21, .ADD)⟩,
   ⟨162, .compressed 0x6899, .C_LUI (6, r 17), .UTYPE (6, r 17, .LUI)⟩,
   ⟨164, .base 0xce088893, .ITYPE ((-800), r 17, r 17, .ADDI), .ITYPE ((-800), r 17, r 17, .ADDI)⟩,
   ⟨168, .base 0x011d0a33, .RTYPE (r 17, r 26, r 20, .ADD), .RTYPE (r 17, r 26, r 20, .ADD)⟩,
   ⟨172, .base 0x008a3283, .LOAD (8, r 20, r 5, false, 8), .LOAD (8, r 20, r 5, false, 8)⟩,
   ⟨176, .compressed 0x9a16, .C_ADD (r 20, r 5), .RTYPE (r 5, r 20, r 20, .ADD)⟩,
   ⟨178, .base 0x414b0933, .RTYPE (r 20, r 22, r 18, .SUB), .RTYPE (r 20, r 22, r 18, .SUB)⟩,
   ⟨182, .base 0x00595913, .SHIFTIOP (5, r 18, r 18, .SRLI), .SHIFTIOP (5, r 18, r 18, .SRLI)⟩,
   ⟨186, .base 0x018b3983, .LOAD (24, r 22, r 19, false, 8), .LOAD (24, r 22, r 19, false, 8)⟩,
   ⟨190, .compressed 0x99ca, .C_ADD (r 19, r 18), .RTYPE (r 18, r 19, r 19, .ADD)⟩,
   ⟨192, .compressed 0x0905, .C_ADDI (1, r 18), .ITYPE (1, r 18, r 18, .ADDI)⟩,
   ⟨194, .base 0x03397e63, .BTYPE (60, r 19, r 18, .BGEU), .BTYPE (60, r 19, r 18, .BGEU)⟩,
   ⟨198, .base 0x00591b13, .SHIFTIOP (5, r 18, r 22, .SLLI), .SHIFTIOP (5, r 18, r 22, .SLLI)⟩,
   ⟨202, .compressed 0x9b52, .C_ADD (r 22, r 20), .RTYPE (r 20, r 22, r 22, .ADD)⟩,
   ⟨204, .base 0x018b3283, .LOAD (24, r 22, r 5, false, 8), .LOAD (24, r 22, r 5, false, 8)⟩,
   ⟨208, .compressed 0x9916, .C_ADD (r 18, r 5), .RTYPE (r 5, r 18, r 18, .ADD)⟩,
   ⟨210, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨212, .compressed 0x85da, .C_MV (r 11, r 22), .RTYPE (r 22, r 0, r 11, .ADD)⟩,
   ⟨214, .compressed 0x8626, .C_MV (r 12, r 9), .RTYPE (r 9, r 0, r 12, .ADD)⟩,
   ⟨216, .compressed 0x86d6, .C_MV (r 13, r 21), .RTYPE (r 21, r 0, r 13, .ADD)⟩,
   ⟨218, .compressed 0x4281, .C_LI (0, r 5), .ITYPE (0, r 0, r 5, .ADDI)⟩,
   ⟨220, .compressed 0x4301, .C_LI (0, r 6), .ITYPE (0, r 0, r 6, .ADDI)⟩,
   ⟨222, .compressed 0x4381, .C_LI (0, r 7), .ITYPE (0, r 0, r 7, .ADDI)⟩,
   ⟨224, .compressed 0x4e01, .C_LI (0, r 28), .ITYPE (0, r 0, r 28, .ADDI)⟩,
   ⟨226, .compressed 0x4e81, .C_LI (0, r 29), .ITYPE (0, r 0, r 29, .ADDI)⟩,
   ⟨228, .compressed 0x4f01, .C_LI (0, r 30), .ITYPE (0, r 0, r 30, .ADDI)⟩,
   ⟨230, .compressed 0x4f81, .C_LI (0, r 31), .ITYPE (0, r 0, r 31, .ADDI)⟩,
   ⟨232, .compressed 0x4701, .C_LI (0, r 14), .ITYPE (0, r 0, r 14, .ADDI)⟩,
   ⟨234, .compressed 0x4781, .C_LI (0, r 15), .ITYPE (0, r 0, r 15, .ADDI)⟩,
   ⟨236, .compressed 0x4801, .C_LI (0, r 16), .ITYPE (0, r 0, r 16, .ADDI)⟩,
   ⟨238, .compressed 0x4881, .C_LI (0, r 17), .ITYPE (0, r 0, r 17, .ADDI)⟩,
   ⟨240, .compressed 0x4401, .C_LI (0, r 8), .ITYPE (0, r 0, r 8, .ADDI)⟩,
   ⟨242, .compressed 0x4c01, .C_LI (0, r 24), .ITYPE (0, r 0, r 24, .ADDI)⟩,
   ⟨244, .compressed 0x4c81, .C_LI (0, r 25), .ITYPE (0, r 0, r 25, .ADDI)⟩,
   ⟨246, .compressed 0x4d81, .C_LI (0, r 27), .ITYPE (0, r 0, r 27, .ADDI)⟩,
   ⟨248, .base 0xd49ff0ef, .JAL (-696, r 1), .JAL (-696, r 1)⟩,
   ⟨252, .compressed 0xb7d9, .C_J (-29), .JAL (-58, r 0)⟩,
   ⟨254, .base 0x08a4c283, .LOAD (138, r 9, r 5, true, 1), .LOAD (138, r 9, r 5, true, 1)⟩,
   ⟨258, .base 0x00029b63, .BTYPE (22, r 0, r 5, .BNE), .BTYPE (22, r 0, r 5, .BNE)⟩,
   ⟨262, .compressed 0x4295, .C_LI (5, r 5), .ITYPE (5, r 0, r 5, .ADDI)⟩,
   ⟨264, .base 0x005bf363, .BTYPE (6, r 5, r 23, .BGEU), .BTYPE (6, r 5, r 23, .BGEU)⟩,
   ⟨268, .compressed 0x82de, .C_MV (r 5, r 23), .RTYPE (r 23, r 0, r 5, .ADD)⟩,
   ⟨270, .base 0x00029363, .BTYPE (6, r 0, r 5, .BNE), .BTYPE (6, r 0, r 5, .BNE)⟩,
   ⟨274, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨276, .base 0x08548523, .STORE (138, r 5, r 9, 1), .STORE (138, r 5, r 9, 1)⟩,
   ⟨280, .base 0x0894c303, .LOAD (137, r 9, r 6, true, 1), .LOAD (137, r 9, r 6, true, 1)⟩,
   ⟨284, .compressed 0x0305, .C_ADDI (1, r 6), .ITYPE (1, r 6, r 6, .ADDI)⟩,
   ⟨286, .base 0x086484a3, .STORE (137, r 6, r 9, 1), .STORE (137, r 6, r 9, 1)⟩,
   ⟨290, .base 0x00536863, .BTYPE (16, r 5, r 6, .BLTU), .BTYPE (16, r 5, r 6, .BLTU)⟩,
   ⟨294, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨296, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨298, .compressed 0x4605, .C_LI (1, r 12), .ITYPE (1, r 0, r 12, .ADDI)⟩,
   ⟨300, .base 0x8a4ff0ef, .JAL (-3932, r 1), .JAL (-3932, r 1)⟩,
   ⟨304, .compressed 0xa039, .C_J 7, .JAL (14, r 0)⟩,
   ⟨306, .base 0x018d3283, .LOAD (24, r 26, r 5, false, 8), .LOAD (24, r 26, r 5, false, 8)⟩,
   ⟨310, .base 0x3e828293, .ITYPE (1000, r 5, r 5, .ADDI), .ITYPE (1000, r 5, r 5, .ADDI)⟩,
   ⟨314, .base 0x0854b023, .STORE (128, r 5, r 9, 8), .STORE (128, r 5, r 9, 8)⟩,
   loadSite 318 0x6082 0 (r 1),
   loadSite 320 0x6422 1 (r 8),
   loadSite 322 0x64c2 2 (r 9),
   loadSite 324 0x6962 3 (r 18),
   loadSite 326 0x7982 4 (r 19),
   loadSite 328 0x7a22 5 (r 20),
   loadSite 330 0x7ac2 6 (r 21),
   loadSite 332 0x7b62 7 (r 22),
   loadSite 334 0x6b86 8 (r 23),
   loadSite 336 0x6c26 9 (r 24),
   loadSite 338 0x6cc6 10 (r 25),
   loadSite 340 0x6d66 11 (r 26),
   loadSite 342 0x7d86 12 (r 27),
   ⟨344, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨346, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | i => Discv5.NodeFind.RISCV64.expand i

def executeScalar : instruction → SailM ExecutionResult
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
  | .DIV (rhs, lhs, dst, unsigned) => execute_DIV rhs lhs dst unsigned
  | i => Discv5.NodeFind.RISCV64.executeScalar i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

end Discv5.OnNodes.RISCV64
