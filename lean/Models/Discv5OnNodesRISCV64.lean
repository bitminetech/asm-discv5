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
   ⟨36, .base 0x0f129c63, .BTYPE (248, r 17, r 5, .BNE), .BTYPE (248, r 17, r 5, .BNE)⟩,
   ⟨40, .compressed 0x4585, .C_LI (1, r 11), .ITYPE (1, r 0, r 11, .ADDI)⟩,
   ⟨42, .base 0xe96ff0ef, .JAL (-2410, r 1), .JAL (-2410, r 1)⟩,
   ⟨46, .compressed 0x85aa, .C_MV (r 11, r 10), .RTYPE (r 10, r 0, r 11, .ADD)⟩,
   ⟨48, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨50, .base 0xeceff0ef, .JAL (-2354, r 1), .JAL (-2354, r 1)⟩,
   ⟨54, .compressed 0xc1fd, .C_BEQZ (115, c 3), .BTYPE (230, r 0, r 11, .BEQ)⟩,
   ⟨56, .compressed 0x8baa, .C_MV (r 23, r 10), .RTYPE (r 10, r 0, r 23, .ADD)⟩,
   ⟨58, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨60, .compressed 0x4589, .C_LI (2, r 11), .ITYPE (2, r 0, r 11, .ADDI)⟩,
   ⟨62, .base 0xe82ff0ef, .JAL (-2430, r 1), .JAL (-2430, r 1)⟩,
   ⟨66, .compressed 0xcd69, .C_BEQZ (109, c 2), .BTYPE (218, r 0, r 10, .BEQ)⟩,
   ⟨68, .compressed 0x8b2a, .C_MV (r 22, r 10), .RTYPE (r 10, r 0, r 22, .ADD)⟩,
   ⟨70, .base 0x000b3283, .LOAD (0, r 22, r 5, false, 8), .LOAD (0, r 22, r 5, false, 8)⟩,
   ⟨74, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨76, .base 0x0d129863, .BTYPE (208, r 17, r 5, .BNE), .BTYPE (208, r 17, r 5, .BNE)⟩,
   ⟨80, .base 0x040d0513, .ITYPE (64, r 26, r 10, .ADDI), .ITYPE (64, r 26, r 10, .ADDI)⟩,
   ⟨84, .compressed 0x45a1, .C_LI (8, r 11), .ITYPE (8, r 0, r 11, .ADDI)⟩,
   ⟨86, .base 0xb9bfc0ef, .JAL (-13414, r 1), .JAL (-13414, r 1)⟩,
   ⟨90, .compressed 0x862a, .C_MV (r 12, r 10), .RTYPE (r 10, r 0, r 12, .ADD)⟩,
   ⟨92, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨94, .base 0x0b0d0593, .ITYPE (176, r 26, r 11, .ADDI), .ITYPE (176, r 26, r 11, .ADDI)⟩,
   ⟨98, .compressed 0x468d, .C_LI (3, r 13), .ITYPE (3, r 0, r 13, .ADDI)⟩,
   ⟨100, .base 0xcccfe0ef, .JAL (-6964, r 1), .JAL (-6964, r 1)⟩,
   ⟨104, .compressed 0xc955, .C_BEQZ (90, c 2), .BTYPE (180, r 0, r 10, .BEQ)⟩,
   ⟨106, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨108, .compressed 0x4a81, .C_LI (0, r 21), .ITYPE (0, r 0, r 21, .ADDI)⟩,
   ⟨110, .base 0x07e4c283, .LOAD (126, r 9, r 5, true, 1), .LOAD (126, r 9, r 5, true, 1)⟩,
   ⟨114, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨116, .base 0x03129563, .BTYPE (42, r 17, r 5, .BNE), .BTYPE (42, r 17, r 5, .BNE)⟩,
   ⟨120, .base 0x07f4c283, .LOAD (127, r 9, r 5, true, 1), .LOAD (127, r 9, r 5, true, 1)⟩,
   ⟨124, .base 0x73800313, .ITYPE (1848, r 0, r 6, .ADDI), .ITYPE (1848, r 0, r 6, .ADDI)⟩,
   ⟨128, .base 0x026282b3, .MUL (r 6, r 5, r 5, lowProduct), .MUL (r 6, r 5, r 5, lowProduct)⟩,
   ⟨132, .base 0x008d3303, .LOAD (8, r 26, r 6, false, 8), .LOAD (8, r 26, r 6, false, 8)⟩,
   ⟨136, .base 0x0003a8b7, .UTYPE (58, r 17, .LUI), .UTYPE (58, r 17, .LUI)⟩,
   ⟨140, .base 0x1b088893, .ITYPE (432, r 17, r 17, .ADDI), .ITYPE (432, r 17, r 17, .ADDI)⟩,
   ⟨144, .compressed 0x9346, .C_ADD (r 6, r 17), .RTYPE (r 17, r 6, r 6, .ADD)⟩,
   ⟨146, .compressed 0x929a, .C_ADD (r 5, r 6), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨148, .base 0x0202b303, .LOAD (32, r 5, r 6, false, 8), .LOAD (32, r 5, r 6, false, 8)⟩,
   ⟨152, .base 0x00030363, .BTYPE (6, r 0, r 6, .BEQ), .BTYPE (6, r 0, r 6, .BEQ)⟩,
   ⟨156, .compressed 0x8a96, .C_MV (r 21, r 5), .RTYPE (r 5, r 0, r 21, .ADD)⟩,
   ⟨158, .compressed 0x6899, .C_LUI (6, r 17), .UTYPE (6, r 17, .LUI)⟩,
   ⟨160, .base 0xce088893, .ITYPE ((-800), r 17, r 17, .ADDI), .ITYPE ((-800), r 17, r 17, .ADDI)⟩,
   ⟨164, .base 0x011d0a33, .RTYPE (r 17, r 26, r 20, .ADD), .RTYPE (r 17, r 26, r 20, .ADD)⟩,
   ⟨168, .base 0x008a3283, .LOAD (8, r 20, r 5, false, 8), .LOAD (8, r 20, r 5, false, 8)⟩,
   ⟨172, .compressed 0x9a16, .C_ADD (r 20, r 5), .RTYPE (r 5, r 20, r 20, .ADD)⟩,
   ⟨174, .base 0x414b0933, .RTYPE (r 20, r 22, r 18, .SUB), .RTYPE (r 20, r 22, r 18, .SUB)⟩,
   ⟨178, .base 0x00595913, .SHIFTIOP (5, r 18, r 18, .SRLI), .SHIFTIOP (5, r 18, r 18, .SRLI)⟩,
   ⟨182, .base 0x018b3983, .LOAD (24, r 22, r 19, false, 8), .LOAD (24, r 22, r 19, false, 8)⟩,
   ⟨186, .compressed 0x99ca, .C_ADD (r 19, r 18), .RTYPE (r 18, r 19, r 19, .ADD)⟩,
   ⟨188, .compressed 0x0905, .C_ADDI (1, r 18), .ITYPE (1, r 18, r 18, .ADDI)⟩,
   ⟨190, .base 0x01397f63, .BTYPE (30, r 19, r 18, .BGEU), .BTYPE (30, r 19, r 18, .BGEU)⟩,
   ⟨194, .base 0x00591b13, .SHIFTIOP (5, r 18, r 22, .SLLI), .SHIFTIOP (5, r 18, r 22, .SLLI)⟩,
   ⟨198, .compressed 0x9b52, .C_ADD (r 22, r 20), .RTYPE (r 20, r 22, r 22, .ADD)⟩,
   ⟨200, .base 0x018b3283, .LOAD (24, r 22, r 5, false, 8), .LOAD (24, r 22, r 5, false, 8)⟩,
   ⟨204, .compressed 0x9916, .C_ADD (r 18, r 5), .RTYPE (r 5, r 18, r 18, .ADD)⟩,
   ⟨206, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨208, .compressed 0x85da, .C_MV (r 11, r 22), .RTYPE (r 22, r 0, r 11, .ADD)⟩,
   ⟨210, .compressed 0x8626, .C_MV (r 12, r 9), .RTYPE (r 9, r 0, r 12, .ADD)⟩,
   ⟨212, .compressed 0x86d6, .C_MV (r 13, r 21), .RTYPE (r 21, r 0, r 13, .ADD)⟩,
   ⟨214, .base 0xd6bff0ef, .JAL (-662, r 1), .JAL (-662, r 1)⟩,
   ⟨218, .compressed 0xb7d5, .C_J (-14), .JAL (-28, r 0)⟩,
   ⟨220, .base 0x08a4c283, .LOAD (138, r 9, r 5, true, 1), .LOAD (138, r 9, r 5, true, 1)⟩,
   ⟨224, .base 0x00029b63, .BTYPE (22, r 0, r 5, .BNE), .BTYPE (22, r 0, r 5, .BNE)⟩,
   ⟨228, .compressed 0x4295, .C_LI (5, r 5), .ITYPE (5, r 0, r 5, .ADDI)⟩,
   ⟨230, .base 0x005bf363, .BTYPE (6, r 5, r 23, .BGEU), .BTYPE (6, r 5, r 23, .BGEU)⟩,
   ⟨234, .compressed 0x82de, .C_MV (r 5, r 23), .RTYPE (r 23, r 0, r 5, .ADD)⟩,
   ⟨236, .base 0x00029363, .BTYPE (6, r 0, r 5, .BNE), .BTYPE (6, r 0, r 5, .BNE)⟩,
   ⟨240, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨242, .base 0x08548523, .STORE (138, r 5, r 9, 1), .STORE (138, r 5, r 9, 1)⟩,
   ⟨246, .base 0x0894c303, .LOAD (137, r 9, r 6, true, 1), .LOAD (137, r 9, r 6, true, 1)⟩,
   ⟨250, .compressed 0x0305, .C_ADDI (1, r 6), .ITYPE (1, r 6, r 6, .ADDI)⟩,
   ⟨252, .base 0x086484a3, .STORE (137, r 6, r 9, 1), .STORE (137, r 6, r 9, 1)⟩,
   ⟨256, .base 0x00536863, .BTYPE (16, r 5, r 6, .BLTU), .BTYPE (16, r 5, r 6, .BLTU)⟩,
   ⟨260, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨262, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨264, .compressed 0x4605, .C_LI (1, r 12), .ITYPE (1, r 0, r 12, .ADDI)⟩,
   ⟨266, .base 0x8c6ff0ef, .JAL (-3898, r 1), .JAL (-3898, r 1)⟩,
   ⟨270, .compressed 0xa039, .C_J 7, .JAL (14, r 0)⟩,
   ⟨272, .base 0x018d3283, .LOAD (24, r 26, r 5, false, 8), .LOAD (24, r 26, r 5, false, 8)⟩,
   ⟨276, .base 0x3e828293, .ITYPE (1000, r 5, r 5, .ADDI), .ITYPE (1000, r 5, r 5, .ADDI)⟩,
   ⟨280, .base 0x0854b023, .STORE (128, r 5, r 9, 8), .STORE (128, r 5, r 9, 8)⟩,
   loadSite 284 0x6082 0 (r 1),
   loadSite 286 0x6422 1 (r 8),
   loadSite 288 0x64c2 2 (r 9),
   loadSite 290 0x6962 3 (r 18),
   loadSite 292 0x7982 4 (r 19),
   loadSite 294 0x7a22 5 (r 20),
   loadSite 296 0x7ac2 6 (r 21),
   loadSite 298 0x7b62 7 (r 22),
   loadSite 300 0x6b86 8 (r 23),
   loadSite 302 0x6c26 9 (r 24),
   loadSite 304 0x6cc6 10 (r 25),
   loadSite 306 0x6d66 11 (r 26),
   loadSite 308 0x7d86 12 (r 27),
   ⟨310, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨312, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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
