import Models.Discv5OnPongImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.OnPong.RISCV64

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
   ⟨36, .base 0x0f129663, .BTYPE (236, r 17, r 5, .BNE), .BTYPE (236, r 17, r 5, .BNE)⟩,
   ⟨40, .compressed 0x4585, .C_LI (1, r 11), .ITYPE (1, r 0, r 11, .ADDI)⟩,
   ⟨42, .base 0xc67ff0ef, .JAL (-922, r 1), .JAL (-922, r 1)⟩,
   ⟨46, .compressed 0x85aa, .C_MV (r 11, r 10), .RTYPE (r 10, r 0, r 11, .ADD)⟩,
   ⟨48, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨50, .base 0xc9fff0ef, .JAL (-866, r 1), .JAL (-866, r 1)⟩,
   ⟨54, .base 0x0c058d63, .BTYPE (218, r 0, r 11, .BEQ), .BTYPE (218, r 0, r 11, .BEQ)⟩,
   ⟨58, .compressed 0x892a, .C_MV (r 18, r 10), .RTYPE (r 10, r 0, r 18, .ADD)⟩,
   ⟨60, .base 0x040d0513, .ITYPE (64, r 26, r 10, .ADDI), .ITYPE (64, r 26, r 10, .ADDI)⟩,
   ⟨64, .compressed 0x45a1, .C_LI (8, r 11), .ITYPE (8, r 0, r 11, .ADDI)⟩,
   ⟨66, .base 0x97efd0ef, .JAL (-11906, r 1), .JAL (-11906, r 1)⟩,
   ⟨70, .compressed 0x862a, .C_MV (r 12, r 10), .RTYPE (r 10, r 0, r 12, .ADD)⟩,
   ⟨72, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨74, .base 0x0b0d0593, .ITYPE (176, r 26, r 11, .ADDI), .ITYPE (176, r 26, r 11, .ADDI)⟩,
   ⟨78, .compressed 0x4685, .C_LI (1, r 13), .ITYPE (1, r 0, r 13, .ADDI)⟩,
   ⟨80, .base 0xab1fe0ef, .JAL (-5456, r 1), .JAL (-5456, r 1)⟩,
   ⟨84, .compressed 0xcd55, .C_BEQZ (94, c 2), .BTYPE (188, r 0, r 10, .BEQ)⟩,
   ⟨86, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨88, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨90, .compressed 0x4589, .C_LI (2, r 11), .ITYPE (2, r 0, r 11, .ADDI)⟩,
   ⟨92, .base 0xc35ff0ef, .JAL (-972, r 1), .JAL (-972, r 1)⟩,
   ⟨96, .compressed 0xc149, .C_BEQZ (65, c 2), .BTYPE (130, r 0, r 10, .BEQ)⟩,
   ⟨98, .compressed 0x8aaa, .C_MV (r 21, r 10), .RTYPE (r 10, r 0, r 21, .ADD)⟩,
   ⟨100, .base 0x000ab283, .LOAD (0, r 21, r 5, false, 8), .LOAD (0, r 21, r 5, false, 8)⟩,
   ⟨104, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨106, .base 0x07129c63, .BTYPE (120, r 17, r 5, .BNE), .BTYPE (120, r 17, r 5, .BNE)⟩,
   ⟨110, .base 0x010abb03, .LOAD (16, r 21, r 22, false, 8), .LOAD (16, r 21, r 22, false, 8)⟩,
   ⟨114, .compressed 0x4891, .C_LI (4, r 17), .ITYPE (4, r 0, r 17, .ADDI)⟩,
   ⟨116, .base 0x011b0563, .BTYPE (10, r 17, r 22, .BEQ), .BTYPE (10, r 17, r 22, .BEQ)⟩,
   ⟨120, .compressed 0x48c1, .C_LI (16, r 17), .ITYPE (16, r 0, r 17, .ADDI)⟩,
   ⟨122, .base 0x071b1463, .BTYPE (104, r 17, r 22, .BNE), .BTYPE (104, r 17, r 22, .BNE)⟩,
   ⟨126, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨128, .compressed 0x458d, .C_LI (3, r 11), .ITYPE (3, r 0, r 11, .ADDI)⟩,
   ⟨130, .base 0xc0fff0ef, .JAL (-1010, r 1), .JAL (-1010, r 1)⟩,
   ⟨134, .compressed 0x85aa, .C_MV (r 11, r 10), .RTYPE (r 10, r 0, r 11, .ADD)⟩,
   ⟨136, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨138, .base 0xc47ff0ef, .JAL (-954, r 1), .JAL (-954, r 1)⟩,
   ⟨142, .compressed 0xc9b1, .C_BEQZ (42, c 3), .BTYPE (84, r 0, r 11, .BEQ)⟩,
   ⟨144, .compressed 0x8baa, .C_MV (r 23, r 10), .RTYPE (r 10, r 0, r 23, .ADD)⟩,
   ⟨146, .compressed 0x68c1, .C_LUI (16, r 17), .UTYPE (16, r 17, .LUI)⟩,
   ⟨148, .base 0x051bf763, .BTYPE (78, r 17, r 23, .BGEU), .BTYPE (78, r 17, r 23, .BGEU)⟩,
   ⟨152, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨154, .compressed 0x4591, .C_LI (4, r 11), .ITYPE (4, r 0, r 11, .ADDI)⟩,
   ⟨156, .base 0x05000613, .ITYPE (80, r 0, r 12, .ADDI), .ITYPE (80, r 0, r 12, .ADDI)⟩,
   ⟨160, .base 0xe40fe0ef, .JAL (-6592, r 1), .JAL (-6592, r 1)⟩,
   ⟨164, .compressed 0xcd1d, .C_BEQZ (31, c 2), .BTYPE (62, r 0, r 10, .BEQ)⟩,
   ⟨166, .compressed 0x8a2a, .C_MV (r 20, r 10), .RTYPE (r 10, r 0, r 20, .ADD)⟩,
   ⟨168, .base 0x017a3823, .STORE (16, r 23, r 20, 8), .STORE (16, r 23, r 20, 8)⟩,
   ⟨172, .compressed 0x4291, .C_LI (4, r 5), .ITYPE (4, r 0, r 5, .ADDI)⟩,
   ⟨174, .compressed 0x4891, .C_LI (4, r 17), .ITYPE (4, r 0, r 17, .ADDI)⟩,
   ⟨176, .base 0x011b0363, .BTYPE (6, r 17, r 22, .BEQ), .BTYPE (6, r 17, r 22, .BEQ)⟩,
   ⟨180, .compressed 0x4299, .C_LI (6, r 5), .ITYPE (6, r 0, r 5, .ADDI)⟩,
   ⟨182, .base 0x005a3c23, .STORE (24, r 5, r 20, 8), .STORE (24, r 5, r 20, 8)⟩,
   ⟨186, .base 0x020a0513, .ITYPE (32, r 20, r 10, .ADDI), .ITYPE (32, r 20, r 10, .ADDI)⟩,
   ⟨190, .base 0x008ab583, .LOAD (8, r 21, r 11, false, 8), .LOAD (8, r 21, r 11, false, 8)⟩,
   ⟨194, .compressed 0x6889, .C_LUI (2, r 17), .UTYPE (2, r 17, .LUI)⟩,
   ⟨196, .base 0x4c088893, .ITYPE (1216, r 17, r 17, .ADDI), .ITYPE (1216, r 17, r 17, .ADDI)⟩,
   ⟨200, .compressed 0x95c6, .C_ADD (r 11, r 17), .RTYPE (r 17, r 11, r 11, .ADD)⟩,
   ⟨202, .compressed 0x95ea, .C_ADD (r 11, r 26), .RTYPE (r 26, r 11, r 11, .ADD)⟩,
   ⟨204, .compressed 0x865a, .C_MV (r 12, r 22), .RTYPE (r 22, r 0, r 12, .ADD)⟩,
   ⟨206, .base 0x852fd0ef, .JAL (-12206, r 1), .JAL (-12206, r 1)⟩,
   ⟨210, .base 0x030a0513, .ITYPE (48, r 20, r 10, .ADDI), .ITYPE (48, r 20, r 10, .ADDI)⟩,
   ⟨214, .base 0x0b0d0593, .ITYPE (176, r 26, r 11, .ADDI), .ITYPE (176, r 26, r 11, .ADDI)⟩,
   ⟨218, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨222, .base 0x842fd0ef, .JAL (-12222, r 1), .JAL (-12222, r 1)⟩,
   ⟨226, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨228, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨230, .compressed 0x4605, .C_LI (1, r 12), .ITYPE (1, r 0, r 12, .ADDI)⟩,
   ⟨232, .base 0xeb8ff0ef, .JAL (-2376, r 1), .JAL (-2376, r 1)⟩,
   ⟨236, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨238, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨240, .base 0xb11fe0ef, .JAL (-5360, r 1), .JAL (-5360, r 1)⟩,
   ⟨244, .compressed 0xcd11, .C_BEQZ (14, c 2), .BTYPE (28, r 0, r 10, .BEQ)⟩,
   ⟨246, .compressed 0x89aa, .C_MV (r 19, r 10), .RTYPE (r 10, r 0, r 19, .ADD)⟩,
   ⟨248, .base 0x0709b283, .LOAD (112, r 19, r 5, false, 8), .LOAD (112, r 19, r 5, false, 8)⟩,
   ⟨252, .base 0x0122fa63, .BTYPE (20, r 18, r 5, .BGEU), .BTYPE (20, r 18, r 5, .BGEU)⟩,
   ⟨256, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨258, .compressed 0x85ce, .C_MV (r 11, r 19), .RTYPE (r 19, r 0, r 11, .ADD)⟩,
   ⟨260, .base 0x30300613, .ITYPE (771, r 0, r 12, .ADDI), .ITYPE (771, r 0, r 12, .ADDI)⟩,
   ⟨264, .compressed 0x4685, .C_LI (1, r 13), .ITYPE (1, r 0, r 13, .ADDI)⟩,
   ⟨266, .compressed 0x4701, .C_LI (0, r 14), .ITYPE (0, r 0, r 14, .ADDI)⟩,
   ⟨268, .base 0xda4ff0ef, .JAL (-2652, r 1), .JAL (-2652, r 1)⟩,
   loadSite 272 0x6082 0 (r 1),
   loadSite 274 0x6422 1 (r 8),
   loadSite 276 0x64c2 2 (r 9),
   loadSite 278 0x6962 3 (r 18),
   loadSite 280 0x7982 4 (r 19),
   loadSite 282 0x7a22 5 (r 20),
   loadSite 284 0x7ac2 6 (r 21),
   loadSite 286 0x7b62 7 (r 22),
   loadSite 288 0x6b86 8 (r 23),
   loadSite 290 0x6c26 9 (r 24),
   loadSite 292 0x6cc6 10 (r 25),
   loadSite 294 0x6d66 11 (r 26),
   loadSite 296 0x7d86 12 (r 27),
   ⟨298, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨300, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

end Discv5.OnPong.RISCV64
