import Models.Discv5NodesPackImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.NodesPack.RISCV64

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
   ⟨32, .compressed 0x8932, .C_MV (r 18, r 12), .RTYPE (r 12, r 0, r 18, .ADD)⟩,
   ⟨34, .compressed 0x89b6, .C_MV (r 19, r 13), .RTYPE (r 13, r 0, r 19, .ADD)⟩,
   ⟨36, .compressed 0x4a01, .C_LI (0, r 20), .ITYPE (0, r 0, r 20, .ADDI)⟩,
   ⟨38, .compressed 0x4a81, .C_LI (0, r 21), .ITYPE (0, r 0, r 21, .ADDI)⟩,
   ⟨40, .compressed 0x8b52, .C_MV (r 22, r 20), .RTYPE (r 20, r 0, r 22, .ADD)⟩,
   ⟨42, .compressed 0x4b81, .C_LI (0, r 23), .ITYPE (0, r 0, r 23, .ADDI)⟩,
   ⟨44, .base 0x029a7763, .BTYPE (46, r 9, r 20, .BGEU), .BTYPE (46, r 9, r 20, .BGEU)⟩,
   ⟨48, .base 0x003a1293, .SHIFTIOP (3, r 20, r 5, .SLLI), .SHIFTIOP (3, r 20, r 5, .SLLI)⟩,
   ⟨52, .compressed 0x92ea, .C_ADD (r 5, r 26), .RTYPE (r 26, r 5, r 5, .ADD)⟩,
   ⟨54, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨56, .base 0x46088893, .ITYPE (1120, r 17, r 17, .ADDI), .ITYPE (1120, r 17, r 17, .ADDI)⟩,
   ⟨60, .compressed 0x9896, .C_ADD (r 17, r 5), .RTYPE (r 5, r 17, r 17, .ADD)⟩,
   ⟨62, .base 0x0008b583, .LOAD (0, r 17, r 11, false, 8), .LOAD (0, r 17, r 11, false, 8)⟩,
   ⟨66, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨68, .base 0xf0dff0ef, .JAL (-244, r 1), .JAL (-244, r 1)⟩,
   ⟨72, .base 0x00bb82b3, .RTYPE (r 11, r 23, r 5, .ADD), .RTYPE (r 11, r 23, r 5, .ADD)⟩,
   ⟨76, .base 0x3e800893, .ITYPE (1000, r 0, r 17, .ADDI), .ITYPE (1000, r 0, r 17, .ADDI)⟩,
   ⟨80, .base 0x0058e563, .BTYPE (10, r 5, r 17, .BLTU), .BTYPE (10, r 5, r 17, .BLTU)⟩,
   ⟨84, .compressed 0x8b96, .C_MV (r 23, r 5), .RTYPE (r 5, r 0, r 23, .ADD)⟩,
   ⟨86, .compressed 0x0a05, .C_ADDI (1, r 20), .ITYPE (1, r 20, r 20, .ADDI)⟩,
   ⟨88, .compressed 0xbfd1, .C_J (-22), .JAL (-44, r 0)⟩,
   ⟨90, .compressed 0x0a85, .C_ADDI (1, r 21), .ITYPE (1, r 21, r 21, .ADDI)⟩,
   ⟨92, .base 0x00090963, .BTYPE (18, r 0, r 18, .BEQ), .BTYPE (18, r 0, r 18, .BEQ)⟩,
   ⟨96, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨98, .compressed 0x85da, .C_MV (r 11, r 22), .RTYPE (r 22, r 0, r 11, .ADD)⟩,
   ⟨100, .compressed 0x8652, .C_MV (r 12, r 20), .RTYPE (r 20, r 0, r 12, .ADD)⟩,
   ⟨102, .compressed 0x86ce, .C_MV (r 13, r 19), .RTYPE (r 19, r 0, r 13, .ADD)⟩,
   ⟨104, .compressed 0x875e, .C_MV (r 14, r 23), .RTYPE (r 23, r 0, r 14, .ADD)⟩,
   ⟨106, .base 0xf07ff0ef, .JAL (-250, r 1), .JAL (-250, r 1)⟩,
   ⟨110, .base 0xfa9a6de3, .BTYPE (-70, r 9, r 20, .BLTU), .BTYPE (-70, r 9, r 20, .BLTU)⟩,
   ⟨114, .compressed 0x8556, .C_MV (r 10, r 21), .RTYPE (r 21, r 0, r 10, .ADD)⟩,
   loadSite 116 0x6082 0 (r 1),
   loadSite 118 0x6422 1 (r 8),
   loadSite 120 0x64c2 2 (r 9),
   loadSite 122 0x6962 3 (r 18),
   loadSite 124 0x7982 4 (r 19),
   loadSite 126 0x7a22 5 (r 20),
   loadSite 128 0x7ac2 6 (r 21),
   loadSite 130 0x7b62 7 (r 22),
   loadSite 132 0x6b86 8 (r 23),
   loadSite 134 0x6c26 9 (r 24),
   loadSite 136 0x6cc6 10 (r 25),
   loadSite 138 0x6d66 11 (r 26),
   loadSite 140 0x7d86 12 (r 27),
   ⟨142, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨144, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

end Discv5.NodesPack.RISCV64
