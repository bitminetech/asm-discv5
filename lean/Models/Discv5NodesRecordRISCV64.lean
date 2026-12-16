import Models.Discv5NodesRecordImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.NodesRecord.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LogDistance.RISCV64 (Encoding Site)
open Discv5.Bucket.RISCV64 (storeSite loadSite)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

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
   ⟨30, .compressed 0x84ae, .C_MV (r 9, r 11), .RTYPE (r 11, r 0, r 9, .ADD)⟩,
   ⟨32, .compressed 0x8932, .C_MV (r 18, r 12), .RTYPE (r 12, r 0, r 18, .ADD)⟩,
   ⟨34, .compressed 0x89b6, .C_MV (r 19, r 13), .RTYPE (r 13, r 0, r 19, .ADD)⟩,
   ⟨36, .base 0x0004b283, .LOAD (0, r 9, r 5, false, 8), .LOAD (0, r 9, r 5, false, 8)⟩,
   ⟨40, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨42, .base 0x17129963, .BTYPE (370, r 17, r 5, .BNE), .BTYPE (370, r 17, r 5, .BNE)⟩,
   ⟨46, .base 0x0104b383, .LOAD (16, r 9, r 7, false, 8), .LOAD (16, r 9, r 7, false, 8)⟩,
   ⟨50, .compressed 0x4a85, .C_LI (1, r 21), .ITYPE (1, r 0, r 21, .ADDI)⟩,
   ⟨52, .base 0x03700893, .ITYPE (55, r 0, r 17, .ADDI), .ITYPE (55, r 0, r 17, .ADDI)⟩,
   ⟨56, .base 0x0078f863, .BTYPE (16, r 7, r 17, .BGEU), .BTYPE (16, r 7, r 17, .BGEU)⟩,
   ⟨60, .compressed 0x829e, .C_MV (r 5, r 7), .RTYPE (r 7, r 0, r 5, .ADD)⟩,
   ⟨62, .compressed 0x0a85, .C_ADDI (1, r 21), .ITYPE (1, r 21, r 21, .ADDI)⟩,
   ⟨64, .base 0x0082d293, .SHIFTIOP (8, r 5, r 5, .SRLI), .SHIFTIOP (8, r 5, r 5, .SRLI)⟩,
   ⟨68, .base 0xfe029de3, .BTYPE (-6, r 0, r 5, .BNE), .BTYPE (-6, r 0, r 5, .BNE)⟩,
   ⟨72, .base 0x01538b33, .RTYPE (r 21, r 7, r 22, .ADD), .RTYPE (r 21, r 7, r 22, .ADD)⟩,
   ⟨76, .base 0x12c00893, .ITYPE (300, r 0, r 17, .ADDI), .ITYPE (300, r 0, r 17, .ADDI)⟩,
   ⟨80, .base 0x1568e663, .BTYPE (332, r 22, r 17, .BLTU), .BTYPE (332, r 22, r 17, .BLTU)⟩,
   ⟨84, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨86, .base 0x9c088893, .ITYPE (-1600, r 17, r 17, .ADDI), .ITYPE (-1600, r 17, r 17, .ADDI)⟩,
   ⟨90, .base 0x011d0a33, .RTYPE (r 17, r 26, r 20, .ADD), .RTYPE (r 17, r 26, r 20, .ADD)⟩,
   ⟨94, .base 0x016a3823, .STORE (16, r 22, r 20, 8), .STORE (16, r 22, r 20, 8)⟩,
   ⟨98, .base 0x14800893, .ITYPE (328, r 0, r 17, .ADDI), .ITYPE (328, r 0, r 17, .ADDI)⟩,
   ⟨102, .base 0x011a3023, .STORE (0, r 17, r 20, 8), .STORE (0, r 17, r 20, 8)⟩,
   ⟨106, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨108, .base 0x011a3423, .STORE (8, r 17, r 20, 8), .STORE (8, r 17, r 20, 8)⟩,
   ⟨112, .compressed 0x648c, .C_LD (1, c 1, c 3), .LOAD (8, r 9, r 11, false, 8)⟩,
   ⟨114, .compressed 0x6889, .C_LUI (2, r 17), .UTYPE (2, r 17, .LUI)⟩,
   ⟨116, .base 0x4c088893, .ITYPE (1216, r 17, r 17, .ADDI), .ITYPE (1216, r 17, r 17, .ADDI)⟩,
   ⟨120, .compressed 0x95c6, .C_ADD (r 11, r 17), .RTYPE (r 17, r 11, r 11, .ADD)⟩,
   ⟨122, .compressed 0x95ea, .C_ADD (r 11, r 26), .RTYPE (r 26, r 11, r 11, .ADD)⟩,
   ⟨124, .base 0x415585b3, .RTYPE (r 21, r 11, r 11, .SUB), .RTYPE (r 21, r 11, r 11, .SUB)⟩,
   ⟨128, .base 0x018a0513, .ITYPE (24, r 20, r 10, .ADDI), .ITYPE (24, r 20, r 10, .ADDI)⟩,
   ⟨132, .compressed 0x865a, .C_MV (r 12, r 22), .RTYPE (r 22, r 0, r 12, .ADD)⟩,
   ⟨134, .base 0xc8bfc0ef, .JAL (-13174, r 1), .JAL (-13174, r 1)⟩,
   ⟨138, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨140, .base 0x4e088893, .ITYPE (1248, r 17, r 17, .ADDI), .ITYPE (1248, r 17, r 17, .ADDI)⟩,
   ⟨144, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨148, .compressed 0x4295, .C_LI (5, r 5), .ITYPE (5, r 0, r 5, .ADDI)⟩,
   ⟨150, .compressed 0x02ae, .C_SLLI (11, r 5), .SHIFTIOP (11, r 5, r 5, .SLLI)⟩,
   ⟨152, .base 0x0055b023, .STORE (0, r 5, r 11, 8), .STORE (0, r 5, r 11, 8)⟩,
   ⟨156, .compressed 0x8552, .C_MV (r 10, r 20), .RTYPE (r 20, r 0, r 10, .ADD)⟩,
   ⟨158, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨160, .base 0x8d888893, .ITYPE (-1832, r 17, r 17, .ADDI), .ITYPE (-1832, r 17, r 17, .ADDI)⟩,
   ⟨164, .base 0x011d0633, .RTYPE (r 17, r 26, r 12, .ADD), .RTYPE (r 17, r 26, r 12, .ADD)⟩,
   ⟨168, .base 0xfe9fc0ef, .JAL (-12312, r 1), .JAL (-12312, r 1)⟩,
   ⟨172, .base 0x0e051863, .BTYPE (240, r 0, r 10, .BNE), .BTYPE (240, r 0, r 10, .BNE)⟩,
   ⟨176, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨178, .base 0x8d888893, .ITYPE (-1832, r 17, r 17, .ADDI), .ITYPE (-1832, r 17, r 17, .ADDI)⟩,
   ⟨182, .base 0x011d0533, .RTYPE (r 17, r 26, r 10, .ADD), .RTYPE (r 17, r 26, r 10, .ADD)⟩,
   ⟨186, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨188, .base 0x3b888893, .ITYPE (952, r 17, r 17, .ADDI), .ITYPE (952, r 17, r 17, .ADDI)⟩,
   ⟨192, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨196, .base 0xb0cfe0ef, .JAL (-7412, r 1), .JAL (-7412, r 1)⟩,
   ⟨200, .compressed 0xc971, .C_BEQZ (106, c 2), .BTYPE (212, r 0, r 10, .BEQ)⟩,
   ⟨202, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨204, .base 0x3b888893, .ITYPE (952, r 17, r 17, .ADDI), .ITYPE (952, r 17, r 17, .ADDI)⟩,
   ⟨208, .base 0x011d02b3, .RTYPE (r 17, r 26, r 5, .ADD), .RTYPE (r 17, r 26, r 5, .ADD)⟩,
   ⟨212, .base 0x0002b283, .LOAD (0, r 5, r 5, false, 8), .LOAD (0, r 5, r 5, false, 8)⟩,
   ⟨216, .base 0x40000893, .ITYPE (1024, r 0, r 17, .ADDI), .ITYPE (1024, r 0, r 17, .ADDI)⟩,
   ⟨220, .base 0x0c58f063, .BTYPE (192, r 5, r 17, .BGEU), .BTYPE (192, r 5, r 17, .BGEU)⟩,
   ⟨224, .compressed 0x854a, .C_MV (r 10, r 18), .RTYPE (r 18, r 0, r 10, .ADD)⟩,
   ⟨226, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨228, .base 0x8d888893, .ITYPE (-1832, r 17, r 17, .ADDI), .ITYPE (-1832, r 17, r 17, .ADDI)⟩,
   ⟨232, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨236, .base 0xc85fc0ef, .JAL (-13180, r 1), .JAL (-13180, r 1)⟩,
   ⟨240, .base 0x08894303, .LOAD (136, r 18, r 6, true, 1), .LOAD (136, r 18, r 6, true, 1)⟩,
   ⟨244, .base 0x08c90393, .ITYPE (140, r 18, r 7, .ADDI), .ITYPE (140, r 18, r 7, .ADDI)⟩,
   ⟨248, .base 0x0a030263, .BTYPE (164, r 0, r 6, .BEQ), .BTYPE (164, r 0, r 6, .BEQ)⟩,
   ⟨252, .base 0x0003de03, .LOAD (0, r 7, r 28, true, 2), .LOAD (0, r 7, r 28, true, 2)⟩,
   ⟨256, .compressed 0x0389, .C_ADDI (2, r 7), .ITYPE (2, r 7, r 7, .ADDI)⟩,
   ⟨258, .base 0x00ae0463, .BTYPE (8, r 10, r 28, .BEQ), .BTYPE (8, r 10, r 28, .BEQ)⟩,
   ⟨262, .compressed 0x137d, .C_ADDI (-1, r 6), .ITYPE (-1, r 6, r 6, .ADDI)⟩,
   ⟨264, .compressed 0xbfc5, .C_J (-8), .JAL (-16, r 0)⟩,
   ⟨266, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨270, .base 0x04828513, .ITYPE (72, r 5, r 10, .ADDI), .ITYPE (72, r 5, r 10, .ADDI)⟩,
   ⟨274, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨276, .base 0x8d888893, .ITYPE (-1832, r 17, r 17, .ADDI), .ITYPE (-1832, r 17, r 17, .ADDI)⟩,
   ⟨280, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨284, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨288, .base 0xc21fc0ef, .JAL (-13280, r 1), .JAL (-13280, r 1)⟩,
   ⟨292, .compressed 0xed25, .C_BNEZ (60, c 2), .BTYPE (120, r 0, r 10, .BNE)⟩,
   ⟨294, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨296, .base 0x37088893, .ITYPE (880, r 17, r 17, .ADDI), .ITYPE (880, r 17, r 17, .ADDI)⟩,
   ⟨300, .base 0x011d0a33, .RTYPE (r 17, r 26, r 20, .ADD), .RTYPE (r 17, r 26, r 20, .ADD)⟩,
   ⟨304, .compressed 0x8552, .C_MV (r 10, r 20), .RTYPE (r 20, r 0, r 10, .ADD)⟩,
   ⟨306, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨308, .base 0x8d888893, .ITYPE (-1832, r 17, r 17, .ADDI), .ITYPE (-1832, r 17, r 17, .ADDI)⟩,
   ⟨312, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨316, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨320, .base 0xbd1fc0ef, .JAL (-13360, r 1), .JAL (-13360, r 1)⟩,
   ⟨324, .base 0x020a0513, .ITYPE (32, r 20, r 10, .ADDI), .ITYPE (32, r 20, r 10, .ADDI)⟩,
   ⟨328, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨330, .base 0x8f888893, .ITYPE (-1800, r 17, r 17, .ADDI), .ITYPE (-1800, r 17, r 17, .ADDI)⟩,
   ⟨334, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨338, .base 0x02100613, .ITYPE (33, r 0, r 12, .ADDI), .ITYPE (33, r 0, r 12, .ADDI)⟩,
   ⟨342, .base 0xbbbfc0ef, .JAL (-13382, r 1), .JAL (-13382, r 1)⟩,
   ⟨346, .base 0x02098463, .BTYPE (40, r 0, r 19, .BEQ), .BTYPE (40, r 0, r 19, .BEQ)⟩,
   ⟨350, .compressed 0x854e, .C_MV (r 10, r 19), .RTYPE (r 19, r 0, r 10, .ADD)⟩,
   ⟨352, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨354, .base 0xb1eff0ef, .JAL (-3298, r 1), .JAL (-3298, r 1)⟩,
   ⟨358, .compressed 0xed11, .C_BNEZ (14, c 2), .BTYPE (28, r 0, r 10, .BNE)⟩,
   ⟨360, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨362, .base 0xf87fe0ef, .JAL (-4218, r 1), .JAL (-4218, r 1)⟩,
   ⟨366, .base 0x0289b283, .LOAD (40, r 19, r 5, false, 8), .LOAD (40, r 19, r 5, false, 8)⟩,
   ⟨370, .compressed 0x0285, .C_ADDI (1, r 5), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   ⟨372, .base 0x0259b423, .STORE (40, r 5, r 19, 8), .STORE (40, r 5, r 19, 8)⟩,
   ⟨376, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨378, .compressed 0x85ce, .C_MV (r 11, r 19), .RTYPE (r 19, r 0, r 11, .ADD)⟩,
   ⟨380, .compressed 0x8652, .C_MV (r 12, r 20), .RTYPE (r 20, r 0, r 12, .ADD)⟩,
   ⟨382, .base 0xbb2ff0ef, .JAL (-3150, r 1), .JAL (-3150, r 1)⟩,
   ⟨386, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨388, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨390, .base 0x8d888893, .ITYPE (-1832, r 17, r 17, .ADDI), .ITYPE (-1832, r 17, r 17, .ADDI)⟩,
   ⟨394, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨398, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨400, .base 0x9c088893, .ITYPE (-1600, r 17, r 17, .ADDI), .ITYPE (-1600, r 17, r 17, .ADDI)⟩,
   ⟨404, .base 0x011d0633, .RTYPE (r 17, r 26, r 12, .ADD), .RTYPE (r 17, r 26, r 12, .ADD)⟩,
   ⟨408, .base 0x969fe0ef, .JAL (-5784, r 1), .JAL (-5784, r 1)⟩,
   loadSite 412 0x6082 0 (r 1),
   loadSite 414 0x6422 1 (r 8),
   loadSite 416 0x64c2 2 (r 9),
   loadSite 418 0x6962 3 (r 18),
   loadSite 420 0x7982 4 (r 19),
   loadSite 422 0x7a22 5 (r 20),
   loadSite 424 0x7ac2 6 (r 21),
   loadSite 426 0x7b62 7 (r 22),
   loadSite 428 0x6b86 8 (r 23),
   loadSite 430 0x6c26 9 (r 24),
   loadSite 432 0x6cc6 10 (r 25),
   loadSite 434 0x6d66 11 (r 26),
   loadSite 436 0x7d86 12 (r 27),
   ⟨438, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨440, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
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

end Discv5.NodesRecord.RISCV64
