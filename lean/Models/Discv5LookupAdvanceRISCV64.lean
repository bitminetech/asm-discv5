import Models.Discv5LookupAdvanceImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.LookupAdvance.RISCV64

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
   ⟨32, .base 0x0204b283, .LOAD (32, r 9, r 5, false, 8), .LOAD (32, r 9, r 5, false, 8)⟩,
   ⟨36, .base 0x0a028a63, .BTYPE (180, r 0, r 5, .BEQ), .BTYPE (180, r 0, r 5, .BEQ)⟩,
   ⟨40, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨44, .base 0x0003a8b7, .UTYPE (58, r 17, .LUI), .UTYPE (58, r 17, .LUI)⟩,
   ⟨48, .base 0x1b088893, .ITYPE (432, r 17, r 17, .ADDI), .ITYPE (432, r 17, r 17, .ADDI)⟩,
   ⟨52, .compressed 0x92c6, .C_ADD (r 5, r 17), .RTYPE (r 17, r 5, r 5, .ADD)⟩,
   ⟨54, .base 0x405482b3, .RTYPE (r 5, r 9, r 5, .SUB), .RTYPE (r 5, r 9, r 5, .SUB)⟩,
   ⟨58, .base 0x73800313, .ITYPE (1848, r 0, r 6, .ADDI), .ITYPE (1848, r 0, r 6, .ADDI)⟩,
   ⟨62, .base 0x0262db33, .DIV (r 6, r 5, r 22, true), .DIV (r 6, r 5, r 22, true)⟩,
   ⟨66, .compressed 0x4901, .C_LI (0, r 18), .ITYPE (0, r 0, r 18, .ADDI)⟩,
   ⟨68, .compressed 0x4981, .C_LI (0, r 19), .ITYPE (0, r 0, r 19, .ADDI)⟩,
   ⟨70, .base 0x0304b283, .LOAD (48, r 9, r 5, false, 8), .LOAD (48, r 9, r 5, false, 8)⟩,
   ⟨74, .base 0x0259f163, .BTYPE (34, r 5, r 19, .BGEU), .BTYPE (34, r 5, r 19, .BGEU)⟩,
   ⟨78, .base 0x07000893, .ITYPE (112, r 0, r 17, .ADDI), .ITYPE (112, r 0, r 17, .ADDI)⟩,
   ⟨82, .base 0x03198a33, .MUL (r 17, r 19, r 20, lowProduct), .MUL (r 17, r 19, r 20, lowProduct)⟩,
   ⟨86, .compressed 0x9a26, .C_ADD (r 20, r 9), .RTYPE (r 9, r 20, r 20, .ADD)⟩,
   ⟨88, .base 0x038a0a13, .ITYPE (56, r 20, r 20, .ADDI), .ITYPE (56, r 20, r 20, .ADDI)⟩,
   ⟨92, .base 0x068a3303, .LOAD (104, r 20, r 6, false, 8), .LOAD (104, r 20, r 6, false, 8)⟩,
   ⟨96, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨98, .base 0x01131363, .BTYPE (6, r 17, r 6, .BNE), .BTYPE (6, r 17, r 6, .BNE)⟩,
   ⟨102, .compressed 0x0905, .C_ADDI (1, r 18), .ITYPE (1, r 18, r 18, .ADDI)⟩,
   ⟨104, .compressed 0x0985, .C_ADDI (1, r 19), .ITYPE (1, r 19, r 19, .ADDI)⟩,
   ⟨106, .compressed 0xbff1, .C_J (-18), .JAL (-36, r 0)⟩,
   ⟨108, .compressed 0x4981, .C_LI (0, r 19), .ITYPE (0, r 0, r 19, .ADDI)⟩,
   ⟨110, .compressed 0x4a81, .C_LI (0, r 21), .ITYPE (0, r 0, r 21, .ADDI)⟩,
   ⟨112, .base 0x0304b283, .LOAD (48, r 9, r 5, false, 8), .LOAD (48, r 9, r 5, false, 8)⟩,
   ⟨116, .base 0x0459f763, .BTYPE (78, r 5, r 19, .BGEU), .BTYPE (78, r 5, r 19, .BGEU)⟩,
   ⟨120, .base 0x07000893, .ITYPE (112, r 0, r 17, .ADDI), .ITYPE (112, r 0, r 17, .ADDI)⟩,
   ⟨124, .base 0x03198a33, .MUL (r 17, r 19, r 20, lowProduct), .MUL (r 17, r 19, r 20, lowProduct)⟩,
   ⟨128, .compressed 0x9a26, .C_ADD (r 20, r 9), .RTYPE (r 9, r 20, r 20, .ADD)⟩,
   ⟨130, .base 0x038a0a13, .ITYPE (56, r 20, r 20, .ADDI), .ITYPE (56, r 20, r 20, .ADDI)⟩,
   ⟨134, .base 0x068a3303, .LOAD (104, r 20, r 6, false, 8), .LOAD (104, r 20, r 6, false, 8)⟩,
   ⟨138, .base 0x02031a63, .BTYPE (52, r 0, r 6, .BNE), .BTYPE (52, r 0, r 6, .BNE)⟩,
   ⟨142, .compressed 0x488d, .C_LI (3, r 17), .ITYPE (3, r 0, r 17, .ADDI)⟩,
   ⟨144, .base 0x03197663, .BTYPE (44, r 17, r 18, .BGEU), .BTYPE (44, r 17, r 18, .BGEU)⟩,
   ⟨148, .compressed 0x8526, .C_MV (r 10, r 9), .RTYPE (r 9, r 0, r 10, .ADD)⟩,
   ⟨150, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨152, .base 0xed9ff0ef, .JAL (-296, r 1), .JAL (-296, r 1)⟩,
   ⟨156, .compressed 0x86ae, .C_MV (r 13, r 11), .RTYPE (r 11, r 0, r 13, .ADD)⟩,
   ⟨158, .compressed 0x872a, .C_MV (r 14, r 10), .RTYPE (r 10, r 0, r 14, .ADD)⟩,
   ⟨160, .base 0x010b1613, .SHIFTIOP (16, r 22, r 12, .SLLI), .SHIFTIOP (16, r 22, r 12, .SLLI)⟩,
   ⟨164, .base 0x10366613, .ITYPE (259, r 12, r 12, .ORI), .ITYPE (259, r 12, r 12, .ORI)⟩,
   ⟨168, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨170, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨172, .base 0xb45ff0ef, .JAL (-1212, r 1), .JAL (-1212, r 1)⟩,
   ⟨176, .compressed 0xc511, .C_BEQZ (6, c 2), .BTYPE (12, r 0, r 10, .BEQ)⟩,
   ⟨178, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨180, .base 0x065a3423, .STORE (104, r 5, r 20, 8), .STORE (104, r 5, r 20, 8)⟩,
   ⟨184, .compressed 0x0905, .C_ADDI (1, r 18), .ITYPE (1, r 18, r 18, .ADDI)⟩,
   ⟨186, .compressed 0xa011, .C_J 2, .JAL (4, r 0)⟩,
   ⟨188, .compressed 0x0a85, .C_ADDI (1, r 21), .ITYPE (1, r 21, r 21, .ADDI)⟩,
   ⟨190, .compressed 0x0985, .C_ADDI (1, r 19), .ITYPE (1, r 19, r 19, .ADDI)⟩,
   ⟨192, .compressed 0xbf45, .C_J (-40), .JAL (-80, r 0)⟩,
   ⟨194, .base 0x015962b3, .RTYPE (r 21, r 18, r 5, .OR), .RTYPE (r 21, r 18, r 5, .OR)⟩,
   ⟨198, .base 0x00029963, .BTYPE (18, r 0, r 5, .BNE), .BTYPE (18, r 0, r 5, .BNE)⟩,
   ⟨202, .base 0x0204b023, .STORE (32, r 0, r 9, 8), .STORE (32, r 0, r 9, 8)⟩,
   ⟨206, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨208, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨210, .compressed 0x7490, .C_LD (5, c 1, c 4), .LOAD (40, r 9, r 12, false, 8)⟩,
   ⟨212, .base 0x9fdff0ef, .JAL (-1540, r 1), .JAL (-1540, r 1)⟩,
   loadSite 216 0x6082 0 (r 1),
   loadSite 218 0x6422 1 (r 8),
   loadSite 220 0x64c2 2 (r 9),
   loadSite 222 0x6962 3 (r 18),
   loadSite 224 0x7982 4 (r 19),
   loadSite 226 0x7a22 5 (r 20),
   loadSite 228 0x7ac2 6 (r 21),
   loadSite 230 0x7b62 7 (r 22),
   loadSite 232 0x6b86 8 (r 23),
   loadSite 234 0x6c26 9 (r 24),
   loadSite 236 0x6cc6 10 (r 25),
   loadSite 238 0x6d66 11 (r 26),
   loadSite 240 0x7d86 12 (r 27),
   ⟨242, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨244, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

end Discv5.LookupAdvance.RISCV64
