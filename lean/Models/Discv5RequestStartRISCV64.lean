import Models.Discv5RequestStartImage
import Models.Discv5NodeFindRISCV64

namespace Discv5.RequestStart.RISCV64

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
   ⟨38, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨42, .base 0x000398b7, .UTYPE (57, r 17, .LUI), .UTYPE (57, r 17, .LUI)⟩,
   ⟨46, .base 0xeb088893, .ITYPE (-336, r 17, r 17, .ADDI), .ITYPE (-336, r 17, r 17, .ADDI)⟩,
   ⟨50, .base 0x01128ab3, .RTYPE (r 17, r 5, r 21, .ADD), .RTYPE (r 17, r 5, r 21, .ADD)⟩,
   ⟨54, .base 0x02000b13, .ITYPE (32, r 0, r 22, .ADDI), .ITYPE (32, r 0, r 22, .ADDI)⟩,
   ⟨58, .base 0x07cac283, .LOAD (124, r 21, r 5, true, 1), .LOAD (124, r 21, r 5, true, 1)⟩,
   ⟨62, .base 0x00028963, .BTYPE (18, r 0, r 5, .BEQ), .BTYPE (18, r 0, r 5, .BEQ)⟩,
   ⟨66, .base 0x098a8a93, .ITYPE (152, r 21, r 21, .ADDI), .ITYPE (152, r 21, r 21, .ADDI)⟩,
   ⟨70, .compressed 0x1b7d, .C_ADDI (-1, r 22), .ITYPE (-1, r 22, r 22, .ADDI)⟩,
   ⟨72, .base 0xfe0b19e3, .BTYPE (-14, r 0, r 22, .BNE), .BTYPE (-14, r 0, r 22, .BNE)⟩,
   ⟨76, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨78, .compressed 0xa049, .C_J (65), .JAL (130, r 0)⟩,
   ⟨80, .compressed 0x8556, .C_MV (r 10, r 21), .RTYPE (r 21, r 0, r 10, .ADD)⟩,
   ⟨82, .base 0x09800593, .ITYPE (152, r 0, r 11, .ADDI), .ITYPE (152, r 0, r 11, .ADDI)⟩,
   ⟨86, .base 0xa3bfd0ef, .JAL (-9670, r 1), .JAL (-9670, r 1)⟩,
   ⟨90, .compressed 0x8556, .C_MV (r 10, r 21), .RTYPE (r 21, r 0, r 10, .ADD)⟩,
   ⟨92, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨94, .base 0x06800613, .ITYPE (104, r 0, r 12, .ADDI), .ITYPE (104, r 0, r 12, .ADDI)⟩,
   ⟨98, .base 0xa0ffd0ef, .JAL (-9714, r 1), .JAL (-9714, r 1)⟩,
   ⟨102, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨106, .base 0x0b02b303, .LOAD (176, r 5, r 6, false, 8), .LOAD (176, r 5, r 6, false, 8)⟩,
   ⟨110, .compressed 0x0305, .C_ADDI (1, r 6), .ITYPE (1, r 6, r 6, .ADDI)⟩,
   ⟨112, .base 0x0a62b823, .STORE (176, r 6, r 5, 8), .STORE (176, r 6, r 5, 8)⟩,
   ⟨116, .base 0x066ab423, .STORE (104, r 6, r 21, 8), .STORE (104, r 6, r 21, 8)⟩,
   ⟨120, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨122, .base 0x065a8e23, .STORE (124, r 5, r 21, 1), .STORE (124, r 5, r 21, 1)⟩,
   ⟨126, .base 0x072a8ea3, .STORE (125, r 18, r 21, 1), .STORE (125, r 18, r 21, 1)⟩,
   ⟨130, .base 0x00895293, .SHIFTIOP (8, r 18, r 5, .SRLI), .SHIFTIOP (8, r 18, r 5, .SRLI)⟩,
   ⟨134, .base 0x065a8f23, .STORE (126, r 5, r 21, 1), .STORE (126, r 5, r 21, 1)⟩,
   ⟨138, .base 0x01095293, .SHIFTIOP (16, r 18, r 5, .SRLI), .SHIFTIOP (16, r 18, r 5, .SRLI)⟩,
   ⟨142, .base 0x065a8fa3, .STORE (127, r 5, r 21, 1), .STORE (127, r 5, r 21, 1)⟩,
   ⟨146, .base 0x018d3283, .LOAD (24, r 26, r 5, false, 8), .LOAD (24, r 26, r 5, false, 8)⟩,
   ⟨150, .base 0x3e828293, .ITYPE (1000, r 5, r 5, .ADDI), .ITYPE (1000, r 5, r 5, .ADDI)⟩,
   ⟨154, .base 0x085ab023, .STORE (128, r 5, r 21, 8), .STORE (128, r 5, r 21, 8)⟩,
   ⟨158, .base 0x093a8423, .STORE (136, r 19, r 21, 1), .STORE (136, r 19, r 21, 1)⟩,
   ⟨162, .base 0x094aa623, .STORE (140, r 20, r 21, 4), .STORE (140, r 20, r 21, 4)⟩,
   ⟨166, .base 0x020a5293, .SHIFTIOP (32, r 20, r 5, .SRLI), .SHIFTIOP (32, r 20, r 5, .SRLI)⟩,
   ⟨170, .base 0x085a9823, .STORE (144, r 5, r 21, 2), .STORE (144, r 5, r 21, 2)⟩,
   ⟨174, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨176, .compressed 0x85d6, .C_MV (r 11, r 21), .RTYPE (r 21, r 0, r 11, .ADD)⟩,
   ⟨178, .base 0xe8fff0ef, .JAL (-370, r 1), .JAL (-370, r 1)⟩,
   ⟨182, .compressed 0x856a, .C_MV (r 10, r 26), .RTYPE (r 26, r 0, r 10, .ADD)⟩,
   ⟨184, .compressed 0x85d6, .C_MV (r 11, r 21), .RTYPE (r 21, r 0, r 11, .ADD)⟩,
   ⟨186, .base 0x048a8613, .ITYPE (72, r 21, r 12, .ADDI), .ITYPE (72, r 21, r 12, .ADDI)⟩,
   ⟨190, .base 0xa23ff0ef, .JAL (-1502, r 1), .JAL (-1502, r 1)⟩,
   ⟨194, .compressed 0x85aa, .C_MV (r 11, r 10), .RTYPE (r 10, r 0, r 11, .ADD)⟩,
   ⟨196, .base 0x070a8513, .ITYPE (112, r 21, r 10, .ADDI), .ITYPE (112, r 21, r 10, .ADDI)⟩,
   ⟨200, .compressed 0x4631, .C_LI (12, r 12), .ITYPE (12, r 0, r 12, .ADDI)⟩,
   ⟨202, .base 0x9a7fd0ef, .JAL (-9818, r 1), .JAL (-9818, r 1)⟩,
   ⟨206, .compressed 0x8556, .C_MV (r 10, r 21), .RTYPE (r 21, r 0, r 10, .ADD)⟩,
   loadSite 208 0x6082 0 (r 1),
   loadSite 210 0x6422 1 (r 8),
   loadSite 212 0x64c2 2 (r 9),
   loadSite 214 0x6962 3 (r 18),
   loadSite 216 0x7982 4 (r 19),
   loadSite 218 0x7a22 5 (r 20),
   loadSite 220 0x7ac2 6 (r 21),
   loadSite 222 0x7b62 7 (r 22),
   loadSite 224 0x6b86 8 (r 23),
   loadSite 226 0x6c26 9 (r 24),
   loadSite 228 0x6cc6 10 (r 25),
   loadSite 230 0x6d66 11 (r 26),
   loadSite 232 0x7d86 12 (r 27),
   ⟨234, .compressed 0x6165, .C_ADDI16SP 7, .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨236, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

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

end Discv5.RequestStart.RISCV64
