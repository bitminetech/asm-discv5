import Models.Discv5RequestEndImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.RequestEnd.RISCV64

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
   ⟨30, .compressed 0x84ae, .C_MV (r 9, r 11), .RTYPE (r 11, r 0, r 9, .ADD)⟩,
   ⟨32, .compressed 0x8932, .C_MV (r 18, r 12), .RTYPE (r 12, r 0, r 18, .ADD)⟩,
   ⟨34, .base 0x06048e23, .STORE (124, r 0, r 9, 1), .STORE (124, r 0, r 9, 1)⟩,
   ⟨38, .base 0x07e4c983, .LOAD (126, r 9, r 19, true, 1), .LOAD (126, r 9, r 19, true, 1)⟩,
   ⟨42, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨44, .base 0x05199763, .BTYPE (78, r 17, r 19, .BNE), .BTYPE (78, r 17, r 19, .BNE)⟩,
   ⟨48, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨50, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨52, .base 0xc2cff0ef, .JAL (-3028, r 1), .JAL (-3028, r 1)⟩,
   ⟨56, .compressed 0xc551, .C_BEQZ (70, c 2), .BTYPE (140, r 0, r 10, .BEQ)⟩,
   ⟨58, .compressed 0x8a2a, .C_MV (r 20, r 10), .RTYPE (r 10, r 0, r 20, .ADD)⟩,
   ⟨60, .base 0x060a0623, .STORE (108, r 0, r 20, 1), .STORE (108, r 0, r 20, 1)⟩,
   ⟨64, .base 0x00090863, .BTYPE (16, r 0, r 18, .BEQ), .BTYPE (16, r 0, r 18, .BEQ)⟩,
   ⟨68, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨70, .base 0x065a0523, .STORE (106, r 5, r 20, 1), .STORE (106, r 5, r 20, 1)⟩,
   ⟨74, .base 0x060a05a3, .STORE (107, r 0, r 20, 1), .STORE (107, r 0, r 20, 1)⟩,
   ⟨78, .compressed 0xa89d, .C_J 59, .JAL (118, r 0)⟩,
   ⟨80, .base 0x06ba4283, .LOAD (107, r 20, r 5, true, 1), .LOAD (107, r 20, r 5, true, 1)⟩,
   ⟨84, .compressed 0x0285, .C_ADDI (1, r 5), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   ⟨86, .base 0x065a05a3, .STORE (107, r 5, r 20, 1), .STORE (107, r 5, r 20, 1)⟩,
   ⟨90, .base 0x018d3303, .LOAD (24, r 26, r 6, false, 8), .LOAD (24, r 26, r 6, false, 8)⟩,
   ⟨94, .base 0x086a3023, .STORE (128, r 6, r 20, 8), .STORE (128, r 6, r 20, 8)⟩,
   ⟨98, .base 0x06aa4303, .LOAD (106, r 20, r 6, true, 1), .LOAD (106, r 20, r 6, true, 1)⟩,
   ⟨102, .base 0x00030563, .BTYPE (10, r 0, r 6, .BEQ), .BTYPE (10, r 0, r 6, .BEQ)⟩,
   ⟨106, .compressed 0x488d, .C_LI (3, r 17), .ITYPE (3, r 0, r 17, .ADDI)⟩,
   ⟨108, .base 0x0512ec63, .BTYPE (88, r 17, r 5, .BLTU), .BTYPE (88, r 17, r 5, .BLTU)⟩,
   ⟨112, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨114, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨116, .base 0x86dff0ef, .JAL (-1940, r 1), .JAL (-1940, r 1)⟩,
   ⟨120, .compressed 0xa0b1, .C_J 38, .JAL (76, r 0)⟩,
   ⟨122, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨124, .base 0x05199463, .BTYPE (72, r 17, r 19, .BNE), .BTYPE (72, r 17, r 19, .BNE)⟩,
   ⟨128, .base 0x07f4c283, .LOAD (127, r 9, r 5, true, 1), .LOAD (127, r 9, r 5, true, 1)⟩,
   ⟨132, .base 0x73800313, .ITYPE (1848, r 0, r 6, .ADDI), .ITYPE (1848, r 0, r 6, .ADDI)⟩,
   ⟨136, .base 0x026282b3, .MUL (r 6, r 5, r 5, lowProduct), .MUL (r 6, r 5, r 5, lowProduct)⟩,
   ⟨140, .base 0x008d3303, .LOAD (8, r 26, r 6, false, 8), .LOAD (8, r 26, r 6, false, 8)⟩,
   ⟨144, .base 0x0003a8b7, .UTYPE (58, r 17, .LUI), .UTYPE (58, r 17, .LUI)⟩,
   ⟨148, .base 0x1b088893, .ITYPE (432, r 17, r 17, .ADDI), .ITYPE (432, r 17, r 17, .ADDI)⟩,
   ⟨152, .compressed 0x9346, .C_ADD (r 6, r 17), .RTYPE (r 17, r 6, r 6, .ADD)⟩,
   ⟨154, .base 0x00530a33, .RTYPE (r 5, r 6, r 20, .ADD), .RTYPE (r 5, r 6, r 20, .ADD)⟩,
   ⟨158, .base 0x020a3283, .LOAD (32, r 20, r 5, false, 8), .LOAD (32, r 20, r 5, false, 8)⟩,
   ⟨162, .base 0x02028163, .BTYPE (34, r 0, r 5, .BEQ), .BTYPE (34, r 0, r 5, .BEQ)⟩,
   ⟨166, .compressed 0x8552, .C_MV (r 10, r 20), .RTYPE (r 20, r 0, r 10, .ADD)⟩,
   ⟨168, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨170, .base 0x046000ef, .JAL (70, r 1), .JAL (70, r 1)⟩,
   ⟨174, .compressed 0xc519, .C_BEQZ (7, c 2), .BTYPE (14, r 0, r 10, .BEQ)⟩,
   ⟨176, .compressed 0x428d, .C_LI (3, r 5), .ITYPE (3, r 0, r 5, .ADDI)⟩,
   ⟨178, .base 0x00090363, .BTYPE (6, r 0, r 18, .BEQ), .BTYPE (6, r 0, r 18, .BEQ)⟩,
   ⟨182, .compressed 0x4289, .C_LI (2, r 5), .ITYPE (2, r 0, r 5, .ADDI)⟩,
   ⟨184, .base 0x06553423, .STORE (104, r 5, r 10, 8), .STORE (104, r 5, r 10, 8)⟩,
   ⟨188, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨190, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨192, .base 0x260000ef, .JAL (608, r 1), .JAL (608, r 1)⟩,
   loadSite 196 0x6082 0 (r 1),
   loadSite 198 0x6422 1 (r 8),
   loadSite 200 0x64c2 2 (r 9),
   loadSite 202 0x6962 3 (r 18),
   loadSite 204 0x7982 4 (r 19),
   loadSite 206 0x7a22 5 (r 20),
   loadSite 208 0x7ac2 6 (r 21),
   loadSite 210 0x7b62 7 (r 22),
   loadSite 212 0x6b86 8 (r 23),
   loadSite 214 0x6c26 9 (r 24),
   loadSite 216 0x6cc6 10 (r 25),
   loadSite 218 0x6d66 11 (r 26),
   loadSite 220 0x7d86 12 (r 27),
   ⟨222, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨224, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

end Discv5.RequestEnd.RISCV64
