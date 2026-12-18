import Models.Discv5OnMessagePacketImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.OnMessagePacket.RISCV64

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
   ⟨30, .base 0x0b0d0493, .ITYPE (176, r 26, r 9, .ADDI), .ITYPE (176, r 26, r 9, .ADDI)⟩,
   ⟨34, .base 0x020d0913, .ITYPE (32, r 26, r 18, .ADDI), .ITYPE (32, r 26, r 18, .ADDI)⟩,
   ⟨38, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨40, .compressed 0x864a, .C_MV (r 12, r 18), .RTYPE (r 18, r 0, r 12, .ADD)⟩,
   ⟨42, .base 0x8f6fe0ef, .JAL (-7946, r 1), .JAL (-7946, r 1)⟩,
   ⟨46, .compressed 0xcd05, .C_BEQZ (28, c 2), .BTYPE (56, r 0, r 10, .BEQ)⟩,
   ⟨48, .compressed 0x89aa, .C_MV (r 19, r 10), .RTYPE (r 10, r 0, r 19, .ADD)⟩,
   ⟨50, .base 0x088d0513, .ITYPE (136, r 26, r 10, .ADDI), .ITYPE (136, r 26, r 10, .ADDI)⟩,
   ⟨54, .base 0x05898593, .ITYPE (88, r 19, r 11, .ADDI), .ITYPE (88, r 19, r 11, .ADDI)⟩,
   ⟨58, .compressed 0x6889, .C_LUI (2, r 17), .UTYPE (2, r 17, .LUI)⟩,
   ⟨60, .base 0xf9088893, .ITYPE (-112, r 17, r 17, .ADDI), .ITYPE (-112, r 17, r 17, .ADDI)⟩,
   ⟨64, .base 0x011d0633, .RTYPE (r 17, r 26, r 12, .ADD), .RTYPE (r 17, r 26, r 12, .ADD)⟩,
   ⟨68, .compressed 0x6885, .C_LUI (1, r 17), .UTYPE (1, r 17, .LUI)⟩,
   ⟨70, .base 0x56088893, .ITYPE (1376, r 17, r 17, .ADDI), .ITYPE (1376, r 17, r 17, .ADDI)⟩,
   ⟨74, .base 0x011d06b3, .RTYPE (r 17, r 26, r 13, .ADD), .RTYPE (r 17, r 26, r 13, .ADD)⟩,
   ⟨78, .base 0xd82fd0ef, .JAL (-10878, r 1), .JAL (-10878, r 1)⟩,
   ⟨82, .compressed 0xe911, .C_BNEZ (10, c 2), .BTYPE (20, r 0, r 10, .BNE)⟩,
   ⟨84, .base 0x018d3283, .LOAD (24, r 26, r 5, false, 8), .LOAD (24, r 26, r 5, false, 8)⟩,
   ⟨88, .compressed 0x0285, .C_ADDI (1, r 5), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   ⟨90, .base 0x0459b023, .STORE (64, r 5, r 19, 8), .STORE (64, r 5, r 19, 8)⟩,
   ⟨94, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨96, .base 0xd90ff0ef, .JAL (-2672, r 1), .JAL (-2672, r 1)⟩,
   ⟨100, .compressed 0xa80d, .C_J 25, .JAL (50, r 0)⟩,
   ⟨102, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨104, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨106, .compressed 0x864a, .C_MV (r 12, r 18), .RTYPE (r 18, r 0, r 12, .ADD)⟩,
   ⟨108, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨110, .base 0xa12fe0ef, .JAL (-7662, r 1), .JAL (-7662, r 1)⟩,
   ⟨114, .compressed 0x89aa, .C_MV (r 19, r 10), .RTYPE (r 10, r 0, r 19, .ADD)⟩,
   ⟨116, .base 0x00099d63, .BTYPE (26, r 0, r 19, .BNE), .BTYPE (26, r 0, r 19, .BNE)⟩,
   ⟨120, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨122, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨124, .compressed 0x864a, .C_MV (r 12, r 18), .RTYPE (r 18, r 0, r 12, .ADD)⟩,
   ⟨126, .compressed 0x4685, .C_LI (1, r 13), .ITYPE (1, r 0, r 13, .ADDI)⟩,
   ⟨128, .base 0xa00fe0ef, .JAL (-7680, r 1), .JAL (-7680, r 1)⟩,
   ⟨132, .compressed 0x89aa, .C_MV (r 19, r 10), .RTYPE (r 10, r 0, r 19, .ADD)⟩,
   ⟨134, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨136, .compressed 0x85ce, .C_MV (r 11, r 19), .RTYPE (r 19, r 0, r 11, .ADD)⟩,
   ⟨138, .base 0xb17fe0ef, .JAL (-5354, r 1), .JAL (-5354, r 1)⟩,
   ⟨142, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨144, .compressed 0x85ce, .C_MV (r 11, r 19), .RTYPE (r 19, r 0, r 11, .ADD)⟩,
   ⟨146, .base 0xbeffe0ef, .JAL (-5138, r 1), .JAL (-5138, r 1)⟩,
   loadSite 150 0x6082 0 (r 1),
   loadSite 152 0x6422 1 (r 8),
   loadSite 154 0x64c2 2 (r 9),
   loadSite 156 0x6962 3 (r 18),
   loadSite 158 0x7982 4 (r 19),
   loadSite 160 0x7a22 5 (r 20),
   loadSite 162 0x7ac2 6 (r 21),
   loadSite 164 0x7b62 7 (r 22),
   loadSite 166 0x6b86 8 (r 23),
   loadSite 168 0x6c26 9 (r 24),
   loadSite 170 0x6cc6 10 (r 25),
   loadSite 172 0x6d66 11 (r 26),
   loadSite 174 0x7d86 12 (r 27),
   ⟨176, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨178, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_J imm => some (execute_C_J imm)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
  | i => Discv5.NodeFind.RISCV64.expand i

abbrev executeScalar := Discv5.NodeFind.RISCV64.executeScalar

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

end Discv5.OnMessagePacket.RISCV64
