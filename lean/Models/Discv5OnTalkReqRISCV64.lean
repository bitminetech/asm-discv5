import Models.Discv5OnTalkReqImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.OnTalkReq.RISCV64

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
   ⟨30, .base 0xef3ff0ef, .JAL (-270, r 1), .JAL (-270, r 1)⟩,
   ⟨34, .base 0x08000293, .ITYPE (128, r 0, r 5, .ADDI), .ITYPE (128, r 0, r 5, .ADDI)⟩,
   ⟨38, .base 0x00550023, .STORE (0, r 5, r 10, 1), .STORE (0, r 5, r 10, 1)⟩,
   ⟨42, .base 0x00150613, .ITYPE (1, r 10, r 12, .ADDI), .ITYPE (1, r 10, r 12, .ADDI)⟩,
   ⟨46, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨48, .compressed 0x4599, .C_LI (6, r 11), .ITYPE (6, r 0, r 11, .ADDI)⟩,
   ⟨50, .base 0xe8fff0ef, .JAL (-370, r 1), .JAL (-370, r 1)⟩,
   loadSite 54 0x6082 0 (r 1),
   loadSite 56 0x6422 1 (r 8),
   loadSite 58 0x64c2 2 (r 9),
   loadSite 60 0x6962 3 (r 18),
   loadSite 62 0x7982 4 (r 19),
   loadSite 64 0x7a22 5 (r 20),
   loadSite 66 0x7ac2 6 (r 21),
   loadSite 68 0x7b62 7 (r 22),
   loadSite 70 0x6b86 8 (r 23),
   loadSite 72 0x6c26 9 (r 24),
   loadSite 74 0x6cc6 10 (r 25),
   loadSite 76 0x6d66 11 (r 26),
   loadSite 78 0x7d86 12 (r 27),
   ⟨80, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨82, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def execute (i : instruction) : SailM ExecutionResult :=
  match Discv5.NodeFind.RISCV64.expand i with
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

end Discv5.OnTalkReq.RISCV64
