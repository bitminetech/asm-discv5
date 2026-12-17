import Models.Discv5NodesSendImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.NodesSend.RISCV64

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
   ⟨36, .compressed 0x8a3a, .C_MV (r 20, r 14), .RTYPE (r 14, r 0, r 20, .ADD)⟩,
   ⟨38, .base 0xd3bff0ef, .JAL (-710, r 1), .JAL (-710, r 1)⟩,
   ⟨42, .compressed 0x85ce, .C_MV (r 11, r 19), .RTYPE (r 19, r 0, r 11, .ADD)⟩,
   ⟨44, .base 0x944fd0ef, .JAL (-11964, r 1), .JAL (-11964, r 1)⟩,
   ⟨48, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨50, .base 0x0c000613, .ITYPE (192, r 0, r 12, .ADDI), .ITYPE (192, r 0, r 12, .ADDI)⟩,
   ⟨54, .base 0x87afd0ef, .JAL (-12166, r 1), .JAL (-12166, r 1)⟩,
   ⟨58, .compressed 0x8aaa, .C_MV (r 21, r 10), .RTYPE (r 10, r 0, r 21, .ADD)⟩,
   ⟨60, .base 0x0324f663, .BTYPE (44, r 18, r 9, .BGEU), .BTYPE (44, r 18, r 9, .BGEU)⟩,
   ⟨64, .base 0x00349293, .SHIFTIOP (3, r 9, r 5, .SLLI), .SHIFTIOP (3, r 9, r 5, .SLLI)⟩,
   ⟨68, .compressed 0x92ea, .C_ADD (r 5, r 26), .RTYPE (r 26, r 5, r 5, .ADD)⟩,
   ⟨70, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨72, .base 0x46088893, .ITYPE (1120, r 17, r 17, .ADDI), .ITYPE (1120, r 17, r 17, .ADDI)⟩,
   ⟨76, .compressed 0x9896, .C_ADD (r 17, r 5), .RTYPE (r 5, r 17, r 17, .ADD)⟩,
   ⟨78, .base 0x0008b583, .LOAD (0, r 17, r 11, false, 8), .LOAD (0, r 17, r 11, false, 8)⟩,
   ⟨82, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨84, .base 0xf8dff0ef, .JAL (-116, r 1), .JAL (-116, r 1)⟩,
   ⟨88, .compressed 0x862e, .C_MV (r 12, r 11), .RTYPE (r 11, r 0, r 12, .ADD)⟩,
   ⟨90, .compressed 0x85aa, .C_MV (r 11, r 10), .RTYPE (r 10, r 0, r 11, .ADD)⟩,
   ⟨92, .compressed 0x8556, .C_MV (r 10, r 21), .RTYPE (r 21, r 0, r 10, .ADD)⟩,
   ⟨94, .base 0xf73fc0ef, .JAL (-12430, r 1), .JAL (-12430, r 1)⟩,
   ⟨98, .compressed 0x8aaa, .C_MV (r 21, r 10), .RTYPE (r 10, r 0, r 21, .ADD)⟩,
   ⟨100, .compressed 0x0485, .C_ADDI (1, r 9), .ITYPE (1, r 9, r 9, .ADDI)⟩,
   ⟨102, .compressed 0xbfd9, .C_J (-21), .JAL (-42, r 0)⟩,
   ⟨104, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨106, .compressed 0x4591, .C_LI (4, r 11), .ITYPE (4, r 0, r 11, .ADDI)⟩,
   ⟨108, .compressed 0x8656, .C_MV (r 12, r 21), .RTYPE (r 21, r 0, r 12, .ADD)⟩,
   ⟨110, .base 0xca3ff0ef, .JAL (-862, r 1), .JAL (-862, r 1)⟩,
   loadSite 114 0x6082 0 (r 1),
   loadSite 116 0x6422 1 (r 8),
   loadSite 118 0x64c2 2 (r 9),
   loadSite 120 0x6962 3 (r 18),
   loadSite 122 0x7982 4 (r 19),
   loadSite 124 0x7a22 5 (r 20),
   loadSite 126 0x7ac2 6 (r 21),
   loadSite 128 0x7b62 7 (r 22),
   loadSite 130 0x6b86 8 (r 23),
   loadSite 132 0x6c26 9 (r 24),
   loadSite 134 0x6cc6 10 (r 25),
   loadSite 136 0x6d66 11 (r 26),
   loadSite 138 0x7d86 12 (r 27),
   ⟨140, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨142, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

end Discv5.NodesSend.RISCV64
