import Models.Discv5OnPingImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.OnPing.RISCV64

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
   ⟨30, .compressed 0x4585, .C_LI (1, r 11), .ITYPE (1, r 0, r 11, .ADDI)⟩,
   ⟨32, .base 0xd61ff0ef, .JAL (-672, r 1), .JAL (-672, r 1)⟩,
   ⟨36, .compressed 0x85aa, .C_MV (r 11, r 10), .RTYPE (r 10, r 0, r 11, .ADD)⟩,
   ⟨38, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨40, .base 0xd99ff0ef, .JAL (-616, r 1), .JAL (-616, r 1)⟩,
   ⟨44, .compressed 0xc1a1, .C_BEQZ (32, .Cregidx 3), .BTYPE (64, r 0, r 11, .BEQ)⟩,
   ⟨46, .base 0x020d0913, .ITYPE (32, r 26, r 18, .ADDI), .ITYPE (32, r 26, r 18, .ADDI)⟩,
   ⟨50, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨52, .base 0xf6dff0ef, .JAL (-148, r 1), .JAL (-148, r 1)⟩,
   ⟨56, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨60, .base 0x0682b583, .LOAD (104, r 5, r 11, false, 8), .LOAD (104, r 5, r 11, false, 8)⟩,
   ⟨64, .base 0xb70fd0ef, .JAL (-11408, r 1), .JAL (-11408, r 1)⟩,
   ⟨68, .base 0x01090593, .ITYPE (16, r 18, r 11, .ADDI), .ITYPE (16, r 18, r 11, .ADDI)⟩,
   ⟨72, .base 0x00893283, .LOAD (8, r 18, r 5, false, 8), .LOAD (8, r 18, r 5, false, 8)⟩,
   ⟨76, .compressed 0x4611, .C_LI (4, r 12), .ITYPE (4, r 0, r 12, .ADDI)⟩,
   ⟨78, .compressed 0x4891, .C_LI (4, r 17), .ITYPE (4, r 0, r 17, .ADDI)⟩,
   ⟨80, .base 0x01128363, .BTYPE (6, r 17, r 5, .BEQ), .BTYPE (6, r 17, r 5, .BEQ)⟩,
   ⟨84, .compressed 0x4641, .C_LI (16, r 12), .ITYPE (16, r 0, r 12, .ADDI)⟩,
   ⟨86, .base 0xaeafd0ef, .JAL (-11542, r 1), .JAL (-11542, r 1)⟩,
   ⟨90, .base 0x00093583, .LOAD (0, r 18, r 11, false, 8), .LOAD (0, r 18, r 11, false, 8)⟩,
   ⟨94, .base 0xb52fd0ef, .JAL (-11438, r 1), .JAL (-11438, r 1)⟩,
   ⟨98, .compressed 0x862a, .C_MV (r 12, r 10), .RTYPE (r 10, r 0, r 12, .ADD)⟩,
   ⟨100, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨102, .compressed 0x4589, .C_LI (2, r 11), .ITYPE (2, r 0, r 11, .ADDI)⟩,
   ⟨104, .base 0xee9ff0ef, .JAL (-280, r 1), .JAL (-280, r 1)⟩,
   loadSite 108 0x6082 0 (r 1),
   loadSite 110 0x6422 1 (r 8),
   loadSite 112 0x64c2 2 (r 9),
   loadSite 114 0x6962 3 (r 18),
   loadSite 116 0x7982 4 (r 19),
   loadSite 118 0x7a22 5 (r 20),
   loadSite 120 0x7ac2 6 (r 21),
   loadSite 122 0x7b62 7 (r 22),
   loadSite 124 0x6b86 8 (r 23),
   loadSite 126 0x6c26 9 (r 24),
   loadSite 128 0x6cc6 10 (r 25),
   loadSite 130 0x6d66 11 (r 26),
   loadSite 132 0x7d86 12 (r 27),
   ⟨134, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨136, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

end Discv5.OnPing.RISCV64
