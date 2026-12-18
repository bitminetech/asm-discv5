import Models.Discv5HandleMessageImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.HandleMessage.RISCV64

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
   ⟨30, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨32, .base 0x56088893, .ITYPE (1376, r 17, r 17, .ADDI), .ITYPE (1376, r 17, r 17, .ADDI)⟩,
   ⟨36, .base 0x011d04b3, .RTYPE (r 17, r 26, r 9, .ADD), .RTYPE (r 17, r 26, r 9, .ADD)⟩,
   ⟨40, .base 0x0104b903, .LOAD (16, r 9, r 18, false, 8), .LOAD (16, r 9, r 18, false, 8)⟩,
   ⟨44, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨46, .base 0x0f196763, .BTYPE (238, r 17, r 18, .BLTU), .BTYPE (238, r 17, r 18, .BLTU)⟩,
   ⟨50, .base 0x0084b283, .LOAD (8, r 9, r 5, false, 8), .LOAD (8, r 9, r 5, false, 8)⟩,
   ⟨54, .compressed 0x9496, .C_ADD (r 9, r 5), .RTYPE (r 5, r 9, r 9, .ADD)⟩,
   ⟨56, .base 0x0004ca03, .LOAD (0, r 9, r 20, true, 1), .LOAD (0, r 9, r 20, true, 1)⟩,
   ⟨60, .compressed 0x6889, .C_LUI (2, r 17), .UTYPE (2, r 17, .LUI)⟩,
   ⟨62, .base 0x4a888893, .ITYPE (1192, r 17, r 17, .ADDI), .ITYPE (1192, r 17, r 17, .ADDI)⟩,
   ⟨66, .base 0x011d09b3, .RTYPE (r 17, r 26, r 19, .ADD), .RTYPE (r 17, r 26, r 19, .ADD)⟩,
   ⟨70, .base 0xfff90293, .ITYPE (-1, r 18, r 5, .ADDI), .ITYPE (-1, r 18, r 5, .ADDI)⟩,
   ⟨74, .base 0x0059b823, .STORE (16, r 5, r 19, 8), .STORE (16, r 5, r 19, 8)⟩,
   ⟨78, .base 0x51800893, .ITYPE (1304, r 0, r 17, .ADDI), .ITYPE (1304, r 0, r 17, .ADDI)⟩,
   ⟨82, .base 0x0119b023, .STORE (0, r 17, r 19, 8), .STORE (0, r 17, r 19, 8)⟩,
   ⟨86, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨88, .base 0x0119b423, .STORE (8, r 17, r 19, 8), .STORE (8, r 17, r 19, 8)⟩,
   ⟨92, .base 0x01898513, .ITYPE (24, r 19, r 10, .ADDI), .ITYPE (24, r 19, r 10, .ADDI)⟩,
   ⟨96, .base 0x00148593, .ITYPE (1, r 9, r 11, .ADDI), .ITYPE (1, r 9, r 11, .ADDI)⟩,
   ⟨100, .base 0xfff90613, .ITYPE (-1, r 18, r 12, .ADDI), .ITYPE (-1, r 18, r 12, .ADDI)⟩,
   ⟨104, .base 0xb98fd0ef, .JAL (-11368, r 1), .JAL (-11368, r 1)⟩,
   ⟨108, .compressed 0x6899, .C_LUI (6, r 17), .UTYPE (6, r 17, .LUI)⟩,
   ⟨110, .base 0xce088893, .ITYPE (-800, r 17, r 17, .ADDI), .ITYPE (-800, r 17, r 17, .ADDI)⟩,
   ⟨114, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨118, .compressed 0x62a9, .C_LUI (10, r 5), .UTYPE (10, r 5, .LUI)⟩,
   ⟨120, .compressed 0x02e1, .C_ADDI (24, r 5), .ITYPE (24, r 5, r 5, .ADDI)⟩,
   ⟨122, .base 0x0055b023, .STORE (0, r 5, r 11, 8), .STORE (0, r 5, r 11, 8)⟩,
   ⟨126, .compressed 0x854e, .C_MV (r 10, r 19), .RTYPE (r 19, r 0, r 10, .ADD)⟩,
   ⟨128, .base 0x000000ef, .JAL (0, r 1), .JAL (0, r 1)⟩,
   ⟨132, .compressed 0xed41, .C_BNEZ (76, c 2), .BTYPE (152, r 0, r 10, .BNE)⟩,
   ⟨134, .compressed 0x6899, .C_LUI (6, r 17), .UTYPE (6, r 17, .LUI)⟩,
   ⟨136, .base 0xce088893, .ITYPE (-800, r 17, r 17, .ADDI), .ITYPE (-800, r 17, r 17, .ADDI)⟩,
   ⟨140, .base 0x011d02b3, .RTYPE (r 17, r 26, r 5, .ADD), .RTYPE (r 17, r 26, r 5, .ADD)⟩,
   ⟨144, .base 0x0082b303, .LOAD (8, r 5, r 6, false, 8), .LOAD (8, r 5, r 6, false, 8)⟩,
   ⟨148, .compressed 0x929a, .C_ADD (r 5, r 6), .RTYPE (r 6, r 5, r 5, .ADD)⟩,
   ⟨150, .base 0x0002b303, .LOAD (0, r 5, r 6, false, 8), .LOAD (0, r 5, r 6, false, 8)⟩,
   ⟨154, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨156, .base 0x09131063, .BTYPE (128, r 17, r 6, .BNE), .BTYPE (128, r 17, r 6, .BNE)⟩,
   ⟨160, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨162, .compressed 0x4581, .C_LI (0, r 11), .ITYPE (0, r 0, r 11, .ADDI)⟩,
   ⟨164, .base 0xecdff0ef, .JAL (-308, r 1), .JAL (-308, r 1)⟩,
   ⟨168, .compressed 0xc935, .C_BEQZ (58, c 2), .BTYPE (116, r 0, r 10, .BEQ)⟩,
   ⟨170, .compressed 0x8aaa, .C_MV (r 21, r 10), .RTYPE (r 10, r 0, r 21, .ADD)⟩,
   ⟨172, .base 0x000ab283, .LOAD (0, r 21, r 5, false, 8), .LOAD (0, r 21, r 5, false, 8)⟩,
   ⟨176, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨178, .base 0x07129563, .BTYPE (106, r 17, r 5, .BNE), .BTYPE (106, r 17, r 5, .BNE)⟩,
   ⟨182, .base 0x010ab903, .LOAD (16, r 21, r 18, false, 8), .LOAD (16, r 21, r 18, false, 8)⟩,
   ⟨186, .compressed 0x48a1, .C_LI (8, r 17), .ITYPE (8, r 0, r 17, .ADDI)⟩,
   ⟨188, .base 0x0728e063, .BTYPE (96, r 18, r 17, .BLTU), .BTYPE (96, r 18, r 17, .BLTU)⟩,
   ⟨192, .base 0x052d3423, .STORE (72, r 18, r 26, 8), .STORE (72, r 18, r 26, 8)⟩,
   ⟨196, .base 0x040d3023, .STORE (64, r 0, r 26, 8), .STORE (64, r 0, r 26, 8)⟩,
   ⟨200, .base 0x040d0513, .ITYPE (64, r 26, r 10, .ADDI), .ITYPE (64, r 26, r 10, .ADDI)⟩,
   ⟨204, .base 0x008ab583, .LOAD (8, r 21, r 11, false, 8), .LOAD (8, r 21, r 11, false, 8)⟩,
   ⟨208, .compressed 0x6889, .C_LUI (2, r 17), .UTYPE (2, r 17, .LUI)⟩,
   ⟨210, .base 0x4c088893, .ITYPE (1216, r 17, r 17, .ADDI), .ITYPE (1216, r 17, r 17, .ADDI)⟩,
   ⟨214, .compressed 0x95c6, .C_ADD (r 11, r 17), .RTYPE (r 17, r 11, r 11, .ADD)⟩,
   ⟨216, .compressed 0x95ea, .C_ADD (r 11, r 26), .RTYPE (r 26, r 11, r 11, .ADD)⟩,
   ⟨218, .compressed 0x864a, .C_MV (r 12, r 18), .RTYPE (r 18, r 0, r 12, .ADD)⟩,
   ⟨220, .base 0xb24fd0ef, .JAL (-11484, r 1), .JAL (-11484, r 1)⟩,
   ⟨224, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨226, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨228, .base 0x011a1563, .BTYPE (10, r 17, r 20, .BNE), .BTYPE (10, r 17, r 20, .BNE)⟩,
   ⟨232, .base 0x108000ef, .JAL (264, r 1), .JAL (264, r 1)⟩,
   ⟨236, .compressed 0xa805, .C_J 24, .JAL (48, r 0)⟩,
   ⟨238, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨240, .base 0x011a1563, .BTYPE (10, r 17, r 20, .BNE), .BTYPE (10, r 17, r 20, .BNE)⟩,
   ⟨244, .base 0x1ec000ef, .JAL (492, r 1), .JAL (492, r 1)⟩,
   ⟨248, .compressed 0xa015, .C_J 18, .JAL (36, r 0)⟩,
   ⟨250, .compressed 0x488d, .C_LI (3, r 17), .ITYPE (3, r 0, r 17, .ADDI)⟩,
   ⟨252, .base 0x011a1563, .BTYPE (10, r 17, r 20, .BNE), .BTYPE (10, r 17, r 20, .BNE)⟩,
   ⟨256, .base 0x460000ef, .JAL (1120, r 1), .JAL (1120, r 1)⟩,
   ⟨260, .compressed 0xa821, .C_J 12, .JAL (24, r 0)⟩,
   ⟨262, .compressed 0x4891, .C_LI (4, r 17), .ITYPE (4, r 0, r 17, .ADDI)⟩,
   ⟨264, .base 0x011a1563, .BTYPE (10, r 17, r 20, .BNE), .BTYPE (10, r 17, r 20, .BNE)⟩,
   ⟨268, .base 0x7a4000ef, .JAL (1956, r 1), .JAL (1956, r 1)⟩,
   ⟨272, .compressed 0xa031, .C_J 6, .JAL (12, r 0)⟩,
   ⟨274, .compressed 0x4895, .C_LI (5, r 17), .ITYPE (5, r 0, r 17, .ADDI)⟩,
   ⟨276, .base 0x011a1463, .BTYPE (8, r 17, r 20, .BNE), .BTYPE (8, r 17, r 20, .BNE)⟩,
   ⟨280, .base 0x168000ef, .JAL (360, r 1), .JAL (360, r 1)⟩,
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
  | .C_J imm => some (execute_C_J imm)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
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

end Discv5.HandleMessage.RISCV64
