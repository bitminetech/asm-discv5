import Models.Discv5NodeAddRISCV64Image
import Models.Discv5NodeFindRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LogDistance.RISCV64 (Encoding Site)
open Discv5.Bucket.RISCV64 (storeSite loadSite)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def linkedBytes : List (BitVec 8) := Image.riscv64.map UInt8.toBitVec

def sites : List Site :=
  [⟨0, .compressed 0x7175, .C_ADDI16SP (-9), .ITYPE ((-144), r 2, r 2, .ADDI)⟩,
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
   ⟨30, .compressed 0x84ae, .C_MV (r 9, r 11), .RTYPE (r 11, r 0, r 9, .ADD)⟩,
   ⟨32, .compressed 0x8932, .C_MV (r 18, r 12), .RTYPE (r 12, r 0, r 18, .ADD)⟩,
   ⟨34, .compressed 0x8526, .C_MV (r 10, r 9), .RTYPE (r 9, r 0, r 10, .ADD)⟩,
   ⟨36, .compressed 0x188c, .C_ADDI4SPN (c 3, 28), .ITYPE (112, r 2, r 11, .ADDI)⟩,
   ⟨38, .base 0x8abff0ef, .JAL ((-1878), r 1), .JAL ((-1878), r 1)⟩,
   ⟨42, .base 0x10050d63, .BTYPE (282, r 0, r 10, .BEQ), .BTYPE (282, r 0, r 10, .BEQ)⟩,
   ⟨46, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨50, .base 0x04828513, .ITYPE (72, r 5, r 10, .ADDI), .ITYPE (72, r 5, r 10, .ADDI)⟩,
   ⟨54, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨56, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨60, .base 0xa04fe0ef, .JAL ((-7676), r 1), .JAL ((-7676), r 1)⟩,
   ⟨64, .compressed 0x82aa, .C_MV (r 5, r 10), .RTYPE (r 10, r 0, r 5, .ADD)⟩,
   ⟨66, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨68, .base 0x10029063, .BTYPE (256, r 0, r 5, .BNE), .BTYPE (256, r 0, r 5, .BNE)⟩,
   ⟨72, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨74, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨76, .base 0xca5ff0ef, .JAL ((-860), r 1), .JAL ((-860), r 1)⟩,
   ⟨80, .compressed 0x89aa, .C_MV (r 19, r 10), .RTYPE (r 10, r 0, r 19, .ADD)⟩,
   ⟨82, .base 0x02098463, .BTYPE (40, r 0, r 19, .BEQ), .BTYPE (40, r 0, r 19, .BEQ)⟩,
   ⟨86, .base 0x0709b283, .LOAD (112, r 19, r 5, false, 8), .LOAD (112, r 19, r 5, false, 8)⟩,
   ⟨90, .base 0x0484b303, .LOAD (72, r 9, r 6, false, 8), .LOAD (72, r 9, r 6, false, 8)⟩,
   ⟨94, .base 0x0e62f363, .BTYPE (230, r 6, r 5, .BGEU), .BTYPE (230, r 6, r 5, .BGEU)⟩,
   ⟨98, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨100, .compressed 0x188c, .C_ADDI4SPN (c 3, 28), .ITYPE (112, r 2, r 11, .ADDI)⟩,
   ⟨102, .base 0x0699c603, .LOAD (105, r 19, r 12, true, 1), .LOAD (105, r 19, r 12, true, 1)⟩,
   ⟨106, .compressed 0x86ce, .C_MV (r 13, r 19), .RTYPE (r 19, r 0, r 13, .ADD)⟩,
   ⟨108, .base 0xe55ff0ef, .JAL ((-428), r 1), .JAL ((-428), r 1)⟩,
   ⟨112, .compressed 0x82aa, .C_MV (r 5, r 10), .RTYPE (r 10, r 0, r 5, .ADD)⟩,
   ⟨114, .compressed 0x854e, .C_MV (r 10, r 19), .RTYPE (r 19, r 0, r 10, .ADD)⟩,
   ⟨116, .base 0x0c028863, .BTYPE (208, r 0, r 5, .BEQ), .BTYPE (208, r 0, r 5, .BEQ)⟩,
   ⟨120, .compressed 0xa041, .C_J 64, .JAL (128, r 0)⟩,
   ⟨122, .base 0x008d3503, .LOAD (8, r 26, r 10, false, 8), .LOAD (8, r 26, r 10, false, 8)⟩,
   ⟨126, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨128, .base 0xc11ff0ef, .JAL ((-1008), r 1), .JAL ((-1008), r 1)⟩,
   ⟨132, .compressed 0x8a2a, .C_MV (r 20, r 10), .RTYPE (r 10, r 0, r 20, .ADD)⟩,
   ⟨134, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨136, .compressed 0x188c, .C_ADDI4SPN (c 3, 28), .ITYPE (112, r 2, r 11, .ADDI)⟩,
   ⟨138, .compressed 0x8652, .C_MV (r 12, r 20), .RTYPE (r 20, r 0, r 12, .ADD)⟩,
   ⟨140, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨142, .base 0xe33ff0ef, .JAL ((-462), r 1), .JAL ((-462), r 1)⟩,
   ⟨146, .compressed 0xc94d, .C_BEQZ (89, c 2), .BTYPE (178, r 0, r 10, .BEQ)⟩,
   ⟨148, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨150, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨152, .compressed 0x4605, .C_LI (1, r 12), .ITYPE (1, r 0, r 12, .ADDI)⟩,
   ⟨154, .base 0xcd7ff0ef, .JAL ((-810), r 1), .JAL ((-810), r 1)⟩,
   ⟨158, .compressed 0x89ae, .C_MV (r 19, r 11), .RTYPE (r 11, r 0, r 19, .ADD)⟩,
   ⟨160, .compressed 0x48c1, .C_LI (16, r 17), .ITYPE (16, r 0, r 17, .ADDI)⟩,
   ⟨162, .base 0x01157463, .BTYPE (8, r 17, r 10, .BGEU), .BTYPE (8, r 17, r 10, .BGEU)⟩,
   ⟨166, .compressed 0x4a85, .C_LI (1, r 21), .ITYPE (1, r 0, r 21, .ADDI)⟩,
   ⟨168, .compressed 0xa821, .C_J 12, .JAL (24, r 0)⟩,
   ⟨170, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨172, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨174, .compressed 0x4609, .C_LI (2, r 12), .ITYPE (2, r 0, r 12, .ADDI)⟩,
   ⟨176, .base 0xcc1ff0ef, .JAL ((-832), r 1), .JAL ((-832), r 1)⟩,
   ⟨180, .compressed 0x89ae, .C_MV (r 19, r 11), .RTYPE (r 11, r 0, r 19, .ADD)⟩,
   ⟨182, .compressed 0x48a9, .C_LI (10, r 17), .ITYPE (10, r 0, r 17, .ADDI)⟩,
   ⟨184, .base 0x01156363, .BTYPE (6, r 17, r 10, .BLTU), .BTYPE (6, r 17, r 10, .BLTU)⟩,
   ⟨188, .compressed 0x89b2, .C_MV (r 19, r 12), .RTYPE (r 12, r 0, r 19, .ADD)⟩,
   ⟨190, .compressed 0x4a89, .C_LI (2, r 21), .ITYPE (2, r 0, r 21, .ADDI)⟩,
   ⟨192, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨194, .base 0x08098163, .BTYPE (130, r 0, r 19, .BEQ), .BTYPE (130, r 0, r 19, .BEQ)⟩,
   ⟨198, .compressed 0x854e, .C_MV (r 10, r 19), .RTYPE (r 19, r 0, r 10, .ADD)⟩,
   ⟨200, .base 0x1c000593, .ITYPE (448, r 0, r 11, .ADDI), .ITYPE (448, r 0, r 11, .ADDI)⟩,
   ⟨204, .base 0x964fe0ef, .JAL ((-7836), r 1), .JAL ((-7836), r 1)⟩,
   ⟨208, .base 0x07598423, .STORE (104, r 21, r 19, 1), .STORE (104, r 21, r 19, 1)⟩,
   ⟨212, .base 0x074984a3, .STORE (105, r 20, r 19, 1), .STORE (105, r 20, r 19, 1)⟩,
   ⟨216, .base 0x018d3283, .LOAD (24, r 26, r 5, false, 8), .LOAD (24, r 26, r 5, false, 8)⟩,
   ⟨220, .base 0x0659bc23, .STORE (120, r 5, r 19, 8), .STORE (120, r 5, r 19, 8)⟩,
   ⟨224, .base 0x0859b023, .STORE (128, r 5, r 19, 8), .STORE (128, r 5, r 19, 8)⟩,
   ⟨228, .base 0x008d3303, .LOAD (8, r 26, r 6, false, 8), .LOAD (8, r 26, r 6, false, 8)⟩,
   ⟨232, .base 0x0a833383, .LOAD (168, r 6, r 7, false, 8), .LOAD (168, r 6, r 7, false, 8)⟩,
   ⟨236, .base 0x00039663, .BTYPE (12, r 0, r 7, .BNE), .BTYPE (12, r 0, r 7, .BNE)⟩,
   ⟨240, .base 0x3e828293, .ITYPE (1000, r 5, r 5, .ADDI), .ITYPE (1000, r 5, r 5, .ADDI)⟩,
   ⟨244, .base 0x0a533423, .STORE (168, r 5, r 6, 8), .STORE (168, r 5, r 6, 8)⟩,
   ⟨248, .compressed 0x854e, .C_MV (r 10, r 19), .RTYPE (r 19, r 0, r 10, .ADD)⟩,
   ⟨250, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨252, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨256, .base 0x910fe0ef, .JAL ((-7920), r 1), .JAL ((-7920), r 1)⟩,
   ⟨260, .base 0x02098513, .ITYPE (32, r 19, r 10, .ADDI), .ITYPE (32, r 19, r 10, .ADDI)⟩,
   ⟨264, .base 0x02048593, .ITYPE (32, r 9, r 11, .ADDI), .ITYPE (32, r 9, r 11, .ADDI)⟩,
   ⟨268, .base 0x02100613, .ITYPE (33, r 0, r 12, .ADDI), .ITYPE (33, r 0, r 12, .ADDI)⟩,
   ⟨272, .base 0x900fe0ef, .JAL ((-7936), r 1), .JAL ((-7936), r 1)⟩,
   ⟨276, .base 0x04898513, .ITYPE (72, r 19, r 10, .ADDI), .ITYPE (72, r 19, r 10, .ADDI)⟩,
   ⟨280, .compressed 0x188c, .C_ADDI4SPN (c 3, 28), .ITYPE (112, r 2, r 11, .ADDI)⟩,
   ⟨282, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨286, .base 0x8f2fe0ef, .JAL ((-7950), r 1), .JAL ((-7950), r 1)⟩,
   ⟨290, .base 0x0484b283, .LOAD (72, r 9, r 5, false, 8), .LOAD (72, r 9, r 5, false, 8)⟩,
   ⟨294, .base 0x0659b823, .STORE (112, r 5, r 19, 8), .STORE (112, r 5, r 19, 8)⟩,
   ⟨298, .base 0x01093603, .LOAD (16, r 18, r 12, false, 8), .LOAD (16, r 18, r 12, false, 8)⟩,
   ⟨302, .base 0x08c9b423, .STORE (136, r 12, r 19, 8), .STORE (136, r 12, r 19, 8)⟩,
   ⟨306, .base 0x00893283, .LOAD (8, r 18, r 5, false, 8), .LOAD (8, r 18, r 5, false, 8)⟩,
   ⟨310, .base 0x005905b3, .RTYPE (r 5, r 18, r 11, .ADD), .RTYPE (r 5, r 18, r 11, .ADD)⟩,
   ⟨314, .base 0x09098513, .ITYPE (144, r 19, r 10, .ADDI), .ITYPE (144, r 19, r 10, .ADDI)⟩,
   ⟨318, .base 0x8d2fe0ef, .JAL ((-7982), r 1), .JAL ((-7982), r 1)⟩,
   ⟨322, .compressed 0x854e, .C_MV (r 10, r 19), .RTYPE (r 19, r 0, r 10, .ADD)⟩,
   loadSite 324 0x6082 0 (r 1),
   loadSite 326 0x6422 1 (r 8),
   loadSite 328 0x64c2 2 (r 9),
   loadSite 330 0x6962 3 (r 18),
   loadSite 332 0x7982 4 (r 19),
   loadSite 334 0x7a22 5 (r 20),
   loadSite 336 0x7ac2 6 (r 21),
   loadSite 338 0x7b62 7 (r 22),
   loadSite 340 0x6b86 8 (r 23),
   loadSite 342 0x6c26 9 (r 24),
   loadSite 344 0x6cc6 10 (r 25),
   loadSite 346 0x6d66 11 (r 26),
   loadSite 348 0x7d86 12 (r 27),
   ⟨350, .compressed 0x6149, .C_ADDI16SP 9, .ITYPE (144, r 2, r 2, .ADDI)⟩,
   ⟨352, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | i => Discv5.NodeFind.RISCV64.expand i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => Discv5.NodeFind.RISCV64.executeScalar scalar
  | _ => Discv5.NodeFind.RISCV64.executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

end Discv5.NodeAdd.RISCV64
