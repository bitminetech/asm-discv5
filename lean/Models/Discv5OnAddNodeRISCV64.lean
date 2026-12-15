import Models.Discv5OnAddNodeImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.OnAddNode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LogDistance.RISCV64 (Encoding Site)
open Discv5.Bucket.RISCV64 (storeSite loadSite)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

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
   ⟨32, .base 0x0104b903, .LOAD (16, r 9, r 18, false, 8), .LOAD (16, r 9, r 18, false, 8)⟩,
   ⟨36, .base 0x12c00893, .ITYPE (300, r 0, r 17, .ADDI), .ITYPE (300, r 0, r 17, .ADDI)⟩,
   ⟨40, .base 0x0728e263, .BTYPE (100, r 18, r 17, .BLTU), .BTYPE (100, r 18, r 17, .BLTU)⟩,
   ⟨44, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨46, .base 0x9c088893, .ITYPE (-1600, r 17, r 17, .ADDI), .ITYPE (-1600, r 17, r 17, .ADDI)⟩,
   ⟨50, .base 0x011d09b3, .RTYPE (r 17, r 26, r 19, .ADD), .RTYPE (r 17, r 26, r 19, .ADD)⟩,
   ⟨54, .base 0x0129b823, .STORE (16, r 18, r 19, 8), .STORE (16, r 18, r 19, 8)⟩,
   ⟨58, .base 0x14800893, .ITYPE (328, r 0, r 17, .ADDI), .ITYPE (328, r 0, r 17, .ADDI)⟩,
   ⟨62, .base 0x0119b023, .STORE (0, r 17, r 19, 8), .STORE (0, r 17, r 19, 8)⟩,
   ⟨66, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨68, .base 0x0119b423, .STORE (8, r 17, r 19, 8), .STORE (8, r 17, r 19, 8)⟩,
   ⟨72, .base 0x01898513, .ITYPE (24, r 19, r 10, .ADDI), .ITYPE (24, r 19, r 10, .ADDI)⟩,
   ⟨76, .base 0x01848593, .ITYPE (24, r 9, r 11, .ADDI), .ITYPE (24, r 9, r 11, .ADDI)⟩,
   ⟨80, .compressed 0x864a, .C_MV (r 12, r 18), .RTYPE (r 18, r 0, r 12, .ADD)⟩,
   ⟨82, .base 0xb9efc0ef, .JAL (-15458, r 1), .JAL (-15458, r 1)⟩,
   ⟨86, .compressed 0x688d, .C_LUI (3, r 17), .UTYPE (3, r 17, .LUI)⟩,
   ⟨88, .base 0x4e088893, .ITYPE (1248, r 17, r 17, .ADDI), .ITYPE (1248, r 17, r 17, .ADDI)⟩,
   ⟨92, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨96, .compressed 0x4295, .C_LI (5, r 5), .ITYPE (5, r 0, r 5, .ADDI)⟩,
   ⟨98, .compressed 0x02ae, .C_SLLI (11, r 5), .SHIFTIOP (11, r 5, r 5, .SLLI)⟩,
   ⟨100, .base 0x0055b023, .STORE (0, r 5, r 11, 8), .STORE (0, r 5, r 11, 8)⟩,
   ⟨104, .compressed 0x854e, .C_MV (r 10, r 19), .RTYPE (r 19, r 0, r 10, .ADD)⟩,
   ⟨106, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨108, .base 0x8d888893, .ITYPE (-1832, r 17, r 17, .ADDI), .ITYPE (-1832, r 17, r 17, .ADDI)⟩,
   ⟨112, .base 0x011d0633, .RTYPE (r 17, r 26, r 12, .ADD), .RTYPE (r 17, r 26, r 12, .ADD)⟩,
   ⟨116, .base 0xefcfc0ef, .JAL (-14596, r 1), .JAL (-14596, r 1)⟩,
   ⟨120, .compressed 0xe911, .C_BNEZ (10, c 2), .BTYPE (20, r 0, r 10, .BNE)⟩,
   ⟨122, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨124, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨126, .base 0x8d888893, .ITYPE (-1832, r 17, r 17, .ADDI), .ITYPE (-1832, r 17, r 17, .ADDI)⟩,
   ⟨130, .base 0x011d05b3, .RTYPE (r 17, r 26, r 11, .ADD), .RTYPE (r 17, r 26, r 11, .ADD)⟩,
   ⟨134, .compressed 0x864e, .C_MV (r 12, r 19), .RTYPE (r 19, r 0, r 12, .ADD)⟩,
   ⟨136, .base 0x958fe0ef, .JAL (-7848, r 1), .JAL (-7848, r 1)⟩,
   loadSite 140 0x6082 0 (r 1),
   loadSite 142 0x6422 1 (r 8),
   loadSite 144 0x64c2 2 (r 9),
   loadSite 146 0x6962 3 (r 18),
   loadSite 148 0x7982 4 (r 19),
   loadSite 150 0x7a22 5 (r 20),
   loadSite 152 0x7ac2 6 (r 21),
   loadSite 154 0x7b62 7 (r 22),
   loadSite 156 0x6b86 8 (r 23),
   loadSite 158 0x6c26 9 (r 24),
   loadSite 160 0x6cc6 10 (r 25),
   loadSite 162 0x6d66 11 (r 26),
   loadSite 164 0x7d86 12 (r 27),
   ⟨166, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨168, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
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

end Discv5.OnAddNode.RISCV64
