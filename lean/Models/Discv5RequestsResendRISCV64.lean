import Models.Discv5RequestsResendImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.RequestsResend.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LogDistance.RISCV64 (Encoding Site)
open Discv5.Bucket.RISCV64 (storeSite loadSite)

private abbrev r : BitVec 5 → regidx := .Regidx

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
   ⟨36, .base 0x000398b7, .UTYPE (57, r 17, .LUI), .UTYPE (57, r 17, .LUI)⟩,
   ⟨40, .base 0xeb088893, .ITYPE (-336, r 17, r 17, .ADDI), .ITYPE (-336, r 17, r 17, .ADDI)⟩,
   ⟨44, .base 0x01128933, .RTYPE (r 17, r 5, r 18, .ADD), .RTYPE (r 17, r 5, r 18, .ADD)⟩,
   ⟨48, .base 0x02000993, .ITYPE (32, r 0, r 19, .ADDI), .ITYPE (32, r 0, r 19, .ADDI)⟩,
   ⟨52, .base 0x04990d63, .BTYPE (90, r 9, r 18, .BEQ), .BTYPE (90, r 9, r 18, .BEQ)⟩,
   ⟨56, .base 0x07c94283, .LOAD (124, r 18, r 5, true, 1), .LOAD (124, r 18, r 5, true, 1)⟩,
   ⟨60, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨62, .base 0x05129863, .BTYPE (80, r 17, r 5, .BNE), .BTYPE (80, r 17, r 5, .BNE)⟩,
   ⟨66, .compressed 0x854a, .C_MV (r 10, r 18), .RTYPE (r 18, r 0, r 10, .ADD)⟩,
   ⟨68, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨70, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨74, .base 0xf16fc0ef, .JAL (-14570, r 1), .JAL (-14570, r 1)⟩,
   ⟨78, .compressed 0xc121, .C_BEQZ (32, .Cregidx 2), .BTYPE (64, r 0, r 10, .BEQ)⟩,
   ⟨80, .base 0x04890513, .ITYPE (72, r 18, r 10, .ADDI), .ITYPE (72, r 18, r 10, .ADDI)⟩,
   ⟨84, .base 0x04848593, .ITYPE (72, r 9, r 11, .ADDI), .ITYPE (72, r 9, r 11, .ADDI)⟩,
   ⟨88, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨92, .base 0xf04fc0ef, .JAL (-14588, r 1), .JAL (-14588, r 1)⟩,
   ⟨96, .compressed 0xc51d, .C_BEQZ (23, .Cregidx 2), .BTYPE (46, r 0, r 10, .BEQ)⟩,
   ⟨98, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨100, .compressed 0x85ca, .C_MV (r 11, r 18), .RTYPE (r 18, r 0, r 11, .ADD)⟩,
   ⟨102, .base 0xb9bfe0ef, .JAL (-5222, r 1), .JAL (-5222, r 1)⟩,
   ⟨106, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨108, .compressed 0x85ca, .C_MV (r 11, r 18), .RTYPE (r 18, r 0, r 11, .ADD)⟩,
   ⟨110, .base 0x04890613, .ITYPE (72, r 18, r 12, .ADDI), .ITYPE (72, r 18, r 12, .ADDI)⟩,
   ⟨114, .base 0xf2efe0ef, .JAL (-6354, r 1), .JAL (-6354, r 1)⟩,
   ⟨118, .compressed 0x85aa, .C_MV (r 11, r 10), .RTYPE (r 10, r 0, r 11, .ADD)⟩,
   ⟨120, .base 0x07090513, .ITYPE (112, r 18, r 10, .ADDI), .ITYPE (112, r 18, r 10, .ADDI)⟩,
   ⟨124, .compressed 0x4631, .C_LI (12, r 12), .ITYPE (12, r 0, r 12, .ADDI)⟩,
   ⟨126, .base 0xeb2fc0ef, .JAL (-14670, r 1), .JAL (-14670, r 1)⟩,
   ⟨130, .base 0x018d3283, .LOAD (24, r 26, r 5, false, 8), .LOAD (24, r 26, r 5, false, 8)⟩,
   ⟨134, .base 0x3e828293, .ITYPE (1000, r 5, r 5, .ADDI), .ITYPE (1000, r 5, r 5, .ADDI)⟩,
   ⟨138, .base 0x08593023, .STORE (128, r 5, r 18, 8), .STORE (128, r 5, r 18, 8)⟩,
   ⟨142, .base 0x09890913, .ITYPE (152, r 18, r 18, .ADDI), .ITYPE (152, r 18, r 18, .ADDI)⟩,
   ⟨146, .compressed 0x19fd, .C_ADDI (-1, r 19), .ITYPE (-1, r 19, r 19, .ADDI)⟩,
   ⟨148, .base 0xfa0990e3, .BTYPE (-96, r 0, r 19, .BNE), .BTYPE (-96, r 0, r 19, .BNE)⟩,
   loadSite 152 0x6082 0 (r 1),
   loadSite 154 0x6422 1 (r 8),
   loadSite 156 0x64c2 2 (r 9),
   loadSite 158 0x6962 3 (r 18),
   loadSite 160 0x7982 4 (r 19),
   loadSite 162 0x7a22 5 (r 20),
   loadSite 164 0x7ac2 6 (r 21),
   loadSite 166 0x7b62 7 (r 22),
   loadSite 168 0x6b86 8 (r 23),
   loadSite 170 0x6c26 9 (r 24),
   loadSite 172 0x6cc6 10 (r 25),
   loadSite 174 0x6d66 11 (r 26),
   loadSite 176 0x7d86 12 (r 27),
   ⟨178, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨180, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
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

end Discv5.RequestsResend.RISCV64
