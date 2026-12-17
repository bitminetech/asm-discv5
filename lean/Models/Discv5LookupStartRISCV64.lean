import Models.Discv5LookupStartImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.LookupStart.RISCV64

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
   ⟨32, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨36, .base 0x0003a8b7, .UTYPE (58, r 17, .LUI), .UTYPE (58, r 17, .LUI)⟩,
   ⟨40, .base 0x1b088893, .ITYPE (432, r 17, r 17, .ADDI), .ITYPE (432, r 17, r 17, .ADDI)⟩,
   ⟨44, .base 0x01128933, .RTYPE (r 17, r 5, r 18, .ADD), .RTYPE (r 17, r 5, r 18, .ADD)⟩,
   ⟨48, .compressed 0x4991, .C_LI (4, r 19), .ITYPE (4, r 0, r 19, .ADDI)⟩,
   ⟨50, .base 0x02093283, .LOAD (32, r 18, r 5, false, 8), .LOAD (32, r 18, r 5, false, 8)⟩,
   ⟨54, .base 0x00028d63, .BTYPE (26, r 0, r 5, .BEQ), .BTYPE (26, r 0, r 5, .BEQ)⟩,
   ⟨58, .base 0x73890913, .ITYPE (1848, r 18, r 18, .ADDI), .ITYPE (1848, r 18, r 18, .ADDI)⟩,
   ⟨62, .compressed 0x19fd, .C_ADDI ((-1), r 19), .ITYPE ((-1), r 19, r 19, .ADDI)⟩,
   ⟨64, .base 0xfe0999e3, .BTYPE (-14, r 0, r 19, .BNE), .BTYPE (-14, r 0, r 19, .BNE)⟩,
   ⟨68, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨70, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨72, .compressed 0x4601, .C_LI (0, r 12), .ITYPE (0, r 0, r 12, .ADDI)⟩,
   ⟨74, .base 0x987ff0ef, .JAL (-1658, r 1), .JAL (-1658, r 1)⟩,
   ⟨78, .compressed 0xa899, .C_J 43, .JAL (86, r 0)⟩,
   ⟨80, .compressed 0x854a, .C_MV (r 10, r 18), .RTYPE (r 18, r 0, r 10, .ADD)⟩,
   ⟨82, .base 0x73800593, .ITYPE (1848, r 0, r 11, .ADDI), .ITYPE (1848, r 0, r 11, .ADDI)⟩,
   ⟨86, .base 0xd2afd0ef, .JAL (-10966, r 1), .JAL (-10966, r 1)⟩,
   ⟨90, .compressed 0x854a, .C_MV (r 10, r 18), .RTYPE (r 18, r 0, r 10, .ADD)⟩,
   ⟨92, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨94, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨98, .base 0xcfefd0ef, .JAL (-11010, r 1), .JAL (-11010, r 1)⟩,
   ⟨102, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨104, .base 0x02593023, .STORE (32, r 5, r 18, 8), .STORE (32, r 5, r 18, 8)⟩,
   ⟨108, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨112, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨114, .base 0x83088893, .ITYPE ((-2000), r 17, r 17, .ADDI), .ITYPE ((-2000), r 17, r 17, .ADDI)⟩,
   ⟨118, .base 0x01128a33, .RTYPE (r 17, r 5, r 20, .ADD), .RTYPE (r 17, r 5, r 20, .ADD)⟩,
   ⟨122, .base 0x1ba00a93, .ITYPE (442, r 0, r 21, .ADDI), .ITYPE (442, r 0, r 21, .ADDI)⟩,
   ⟨126, .base 0x068a4283, .LOAD (104, r 20, r 5, true, 1), .LOAD (104, r 20, r 5, true, 1)⟩,
   ⟨130, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨132, .base 0x01129763, .BTYPE (14, r 17, r 5, .BNE), .BTYPE (14, r 17, r 5, .BNE)⟩,
   ⟨136, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨138, .compressed 0x85ca, .C_MV (r 11, r 18), .RTYPE (r 18, r 0, r 11, .ADD)⟩,
   ⟨140, .compressed 0x8652, .C_MV (r 12, r 20), .RTYPE (r 20, r 0, r 12, .ADD)⟩,
   ⟨142, .base 0xcf3ff0ef, .JAL (-782, r 1), .JAL (-782, r 1)⟩,
   ⟨146, .base 0x1c0a0a13, .ITYPE (448, r 20, r 20, .ADDI), .ITYPE (448, r 20, r 20, .ADDI)⟩,
   ⟨150, .compressed 0x1afd, .C_ADDI ((-1), r 21), .ITYPE ((-1), r 21, r 21, .ADDI)⟩,
   ⟨152, .base 0xfe0a93e3, .BTYPE (-26, r 0, r 21, .BNE), .BTYPE (-26, r 0, r 21, .BNE)⟩,
   ⟨156, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨158, .compressed 0x85ca, .C_MV (r 11, r 18), .RTYPE (r 18, r 0, r 11, .ADD)⟩,
   ⟨160, .base 0xe61ff0ef, .JAL (-416, r 1), .JAL (-416, r 1)⟩,
   loadSite 164 0x6082 0 (r 1),
   loadSite 166 0x6422 1 (r 8),
   loadSite 168 0x64c2 2 (r 9),
   loadSite 170 0x6962 3 (r 18),
   loadSite 172 0x7982 4 (r 19),
   loadSite 174 0x7a22 5 (r 20),
   loadSite 176 0x7ac2 6 (r 21),
   loadSite 178 0x7b62 7 (r 22),
   loadSite 180 0x6b86 8 (r 23),
   loadSite 182 0x6c26 9 (r 24),
   loadSite 184 0x6cc6 10 (r 25),
   loadSite 186 0x6d66 11 (r 26),
   loadSite 188 0x7d86 12 (r 27),
   ⟨190, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨192, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

end Discv5.LookupStart.RISCV64
