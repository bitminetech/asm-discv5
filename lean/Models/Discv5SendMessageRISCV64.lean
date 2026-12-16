import Models.Discv5SendMessageImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.SendMessage.RISCV64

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
   ⟨34, .base 0x008d3a83, .LOAD (8, r 26, r 21, false, 8), .LOAD (8, r 26, r 21, false, 8)⟩,
   ⟨38, .base 0x4b0d0a13, .ITYPE (1200, r 26, r 20, .ADDI), .ITYPE (1200, r 26, r 20, .ADDI)⟩,
   ⟨42, .base 0x020a3023, .STORE (32, r 0, r 20, 8), .STORE (32, r 0, r 20, 8)⟩,
   ⟨46, .compressed 0x8556, .C_MV (r 10, r 21), .RTYPE (r 21, r 0, r 10, .ADD)⟩,
   ⟨48, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨50, .compressed 0x4641, .C_LI (16, r 12), .ITYPE (16, r 0, r 12, .ADDI)⟩,
   ⟨52, .base 0x9bcfe0ef, .JAL (-7748, r 1), .JAL (-7748, r 1)⟩,
   ⟨56, .base 0x028a0513, .ITYPE (40, r 20, r 10, .ADDI), .ITYPE (40, r 20, r 10, .ADDI)⟩,
   ⟨60, .base 0x048a8593, .ITYPE (72, r 21, r 11, .ADDI), .ITYPE (72, r 21, r 11, .ADDI)⟩,
   ⟨64, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨68, .base 0xf4dfd0ef, .JAL (-8372, r 1), .JAL (-8372, r 1)⟩,
   ⟨72, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨74, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨76, .compressed 0x864a, .C_MV (r 12, r 18), .RTYPE (r 18, r 0, r 12, .ADD)⟩,
   ⟨78, .base 0xe72ff0ef, .JAL (-2446, r 1), .JAL (-2446, r 1)⟩,
   ⟨82, .compressed 0x89aa, .C_MV (r 19, r 10), .RTYPE (r 10, r 0, r 19, .ADD)⟩,
   ⟨84, .base 0x04098063, .BTYPE (64, r 0, r 19, .BEQ), .BTYPE (64, r 0, r 19, .BEQ)⟩,
   ⟨88, .base 0x0689b283, .LOAD (104, r 19, r 5, false, 8), .LOAD (104, r 19, r 5, false, 8)⟩,
   ⟨92, .compressed 0x0285, .C_ADDI (1, r 5), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   ⟨94, .base 0x0659b423, .STORE (104, r 5, r 19, 8), .STORE (104, r 5, r 19, 8)⟩,
   ⟨98, .base 0x018d3303, .LOAD (24, r 26, r 6, false, 8), .LOAD (24, r 26, r 6, false, 8)⟩,
   ⟨102, .compressed 0x0305, .C_ADDI (1, r 6), .ITYPE (1, r 6, r 6, .ADDI)⟩,
   ⟨104, .base 0x0469b023, .STORE (64, r 6, r 19, 8), .STORE (64, r 6, r 19, 8)⟩,
   ⟨108, .base 0x010a0513, .ITYPE (16, r 20, r 10, .ADDI), .ITYPE (16, r 20, r 10, .ADDI)⟩,
   ⟨112, .compressed 0x8596, .C_MV (r 11, r 5), .RTYPE (r 5, r 0, r 11, .ADD)⟩,
   ⟨114, .compressed 0x4611, .C_LI (4, r 12), .ITYPE (4, r 0, r 12, .ADDI)⟩,
   ⟨116, .base 0xfddfd0ef, .JAL (-8228, r 1), .JAL (-8228, r 1)⟩,
   ⟨120, .compressed 0x8556, .C_MV (r 10, r 21), .RTYPE (r 21, r 0, r 10, .ADD)⟩,
   ⟨122, .base 0x014a0593, .ITYPE (20, r 20, r 11, .ADDI), .ITYPE (20, r 20, r 11, .ADDI)⟩,
   ⟨126, .compressed 0x4621, .C_LI (8, r 12), .ITYPE (8, r 0, r 12, .ADDI)⟩,
   ⟨128, .base 0x970fe0ef, .JAL (-7824, r 1), .JAL (-7824, r 1)⟩,
   ⟨132, .base 0x04898b93, .ITYPE (72, r 19, r 23, .ADDI), .ITYPE (72, r 19, r 23, .ADDI)⟩,
   ⟨136, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨138, .base 0x56088893, .ITYPE (1376, r 17, r 17, .ADDI), .ITYPE (1376, r 17, r 17, .ADDI)⟩,
   ⟨142, .base 0x011d0c33, .RTYPE (r 17, r 26, r 24, .ADD), .RTYPE (r 17, r 26, r 24, .ADD)⟩,
   ⟨146, .compressed 0xa899, .C_J 43, .JAL (86, r 0)⟩,
   ⟨148, .compressed 0x8556, .C_MV (r 10, r 21), .RTYPE (r 21, r 0, r 10, .ADD)⟩,
   ⟨150, .base 0x010a0593, .ITYPE (16, r 20, r 11, .ADDI), .ITYPE (16, r 20, r 11, .ADDI)⟩,
   ⟨154, .compressed 0x4631, .C_LI (12, r 12), .ITYPE (12, r 0, r 12, .ADDI)⟩,
   ⟨156, .base 0x954fe0ef, .JAL (-7852, r 1), .JAL (-7852, r 1)⟩,
   ⟨160, .compressed 0x8556, .C_MV (r 10, r 21), .RTYPE (r 21, r 0, r 10, .ADD)⟩,
   ⟨162, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨164, .base 0x30888893, .ITYPE (776, r 17, r 17, .ADDI), .ITYPE (776, r 17, r 17, .ADDI)⟩,
   ⟨168, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨172, .compressed 0x4641, .C_LI (16, r 12), .ITYPE (16, r 0, r 12, .ADDI)⟩,
   ⟨174, .base 0x942fe0ef, .JAL (-7870, r 1), .JAL (-7870, r 1)⟩,
   ⟨178, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨180, .base 0x32888893, .ITYPE (808, r 17, r 17, .ADDI), .ITYPE (808, r 17, r 17, .ADDI)⟩,
   ⟨184, .base 0x011d0b33, .RTYPE (r 17, r 26, r 22, .ADD), .RTYPE (r 17, r 26, r 22, .ADD)⟩,
   ⟨188, .compressed 0x4291, .C_LI (4, r 5), .ITYPE (4, r 0, r 5, .ADDI)⟩,
   ⟨190, .base 0x005b3823, .STORE (16, r 5, r 22, 8), .STORE (16, r 5, r 22, 8)⟩,
   ⟨194, .base 0x03000893, .ITYPE (48, r 0, r 17, .ADDI), .ITYPE (48, r 0, r 17, .ADDI)⟩,
   ⟨198, .base 0x011b3023, .STORE (0, r 17, r 22, 8), .STORE (0, r 17, r 22, 8)⟩,
   ⟨202, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨204, .base 0x011b3423, .STORE (8, r 17, r 22, 8), .STORE (8, r 17, r 22, 8)⟩,
   ⟨208, .compressed 0x8556, .C_MV (r 10, r 21), .RTYPE (r 21, r 0, r 10, .ADD)⟩,
   ⟨210, .base 0x018b0593, .ITYPE (24, r 22, r 11, .ADDI), .ITYPE (24, r 22, r 11, .ADDI)⟩,
   ⟨214, .compressed 0x4611, .C_LI (4, r 12), .ITYPE (4, r 0, r 12, .ADDI)⟩,
   ⟨216, .base 0x918fe0ef, .JAL (-7912, r 1), .JAL (-7912, r 1)⟩,
   ⟨220, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨222, .base 0x30888893, .ITYPE (776, r 17, r 17, .ADDI), .ITYPE (776, r 17, r 17, .ADDI)⟩,
   ⟨226, .base 0x011d0bb3, .RTYPE (r 17, r 26, r 23, .ADD), .RTYPE (r 17, r 26, r 23, .ADD)⟩,
   ⟨230, .compressed 0x8c5a, .C_MV (r 24, r 22), .RTYPE (r 22, r 0, r 24, .ADD)⟩,
   ⟨232, .compressed 0x6889, .C_LUI (2, r 17), .UTYPE (2, r 17, .LUI)⟩,
   ⟨234, .base 0xa7888893, .ITYPE (-1416, r 17, r 17, .ADDI), .ITYPE (-1416, r 17, r 17, .ADDI)⟩,
   ⟨238, .base 0x011d0733, .RTYPE (r 17, r 26, r 14, .ADD), .RTYPE (r 17, r 26, r 14, .ADD)⟩,
   ⟨242, .base 0x00073823, .STORE (16, r 0, r 14, 8), .STORE (16, r 0, r 14, 8)⟩,
   ⟨246, .base 0x51800893, .ITYPE (1304, r 0, r 17, .ADDI), .ITYPE (1304, r 0, r 17, .ADDI)⟩,
   ⟨250, .base 0x01173023, .STORE (0, r 17, r 14, 8), .STORE (0, r 17, r 14, 8)⟩,
   ⟨254, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨256, .base 0x01173423, .STORE (8, r 17, r 14, 8), .STORE (8, r 17, r 14, 8)⟩,
   ⟨260, .compressed 0x8552, .C_MV (r 10, r 20), .RTYPE (r 20, r 0, r 10, .ADD)⟩,
   ⟨262, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨264, .compressed 0x865e, .C_MV (r 12, r 23), .RTYPE (r 23, r 0, r 12, .ADD)⟩,
   ⟨266, .compressed 0x86e2, .C_MV (r 13, r 24), .RTYPE (r 24, r 0, r 13, .ADD)⟩,
   ⟨268, .base 0xb15fe0ef, .JAL (-5356, r 1), .JAL (-5356, r 1)⟩,
   ⟨272, .compressed 0xe509, .C_BNEZ (5, c 2), .BTYPE (10, r 0, r 10, .BNE)⟩,
   ⟨274, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨276, .compressed 0x85ca, .C_MV (r 11, r 18), .RTYPE (r 18, r 0, r 11, .ADD)⟩,
   ⟨278, .base 0xcbaff0ef, .JAL (-2886, r 1), .JAL (-2886, r 1)⟩,
   ⟨282, .base 0x010a0513, .ITYPE (16, r 20, r 10, .ADDI), .ITYPE (16, r 20, r 10, .ADDI)⟩,
   loadSite 286 0x6082 0 (r 1),
   loadSite 288 0x6422 1 (r 8),
   loadSite 290 0x64c2 2 (r 9),
   loadSite 292 0x6962 3 (r 18),
   loadSite 294 0x7982 4 (r 19),
   loadSite 296 0x7a22 5 (r 20),
   loadSite 298 0x7ac2 6 (r 21),
   loadSite 300 0x7b62 7 (r 22),
   loadSite 302 0x6b86 8 (r 23),
   loadSite 304 0x6c26 9 (r 24),
   loadSite 306 0x6cc6 10 (r 25),
   loadSite 308 0x6d66 11 (r 26),
   loadSite 310 0x7d86 12 (r 27),
   ⟨312, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨314, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

end Discv5.SendMessage.RISCV64
