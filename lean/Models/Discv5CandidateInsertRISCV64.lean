import Models.Discv5CandidateFindRISCV64
import Reference.Discv5CandidateInsert

noncomputable section

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open Discv5.CandidateFind.RISCV64 (lowProduct executeScalar expand)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Linked Linux RV64 instruction bytes, including both relaxed calls to copy. -/
def image : List UInt8 :=
  [0x59, 0x71, 0x06, 0xe0, 0x22, 0xe4, 0x26, 0xe8, 0x4a, 0xec, 0x4e, 0xf0,
   0x52, 0xf4, 0x56, 0xf8, 0x5a, 0xfc, 0xde, 0xe0, 0xe2, 0xe4, 0xe6, 0xe8,
   0xea, 0xec, 0xee, 0xf0, 0x2a, 0x8d, 0xae, 0x84, 0x32, 0x89, 0x83, 0x32,
   0x8d, 0x00, 0x13, 0x85, 0x82, 0x04, 0xca, 0x85, 0x13, 0x06, 0x00, 0x02,
   0xef, 0xd0, 0x0f, 0xfe, 0x59, 0xe9, 0x26, 0x85, 0xca, 0x85, 0xef, 0xf0,
   0x7f, 0xf1, 0x51, 0xe5, 0x03, 0xba, 0x04, 0x03, 0x81, 0x49, 0x63, 0xf0,
   0x49, 0x03, 0x93, 0x08, 0x00, 0x07, 0xb3, 0x85, 0x19, 0x03, 0xa6, 0x95,
   0x93, 0x85, 0x85, 0x03, 0x4a, 0x85, 0x26, 0x86, 0xef, 0xf0, 0x5f, 0xf6,
   0x19, 0xe1, 0x85, 0x09, 0xcd, 0xb7, 0xc1, 0x48, 0x63, 0xf1, 0x19, 0x07,
   0xc1, 0x48, 0x63, 0x63, 0x1a, 0x01, 0x3d, 0x4a, 0x63, 0xf1, 0x49, 0x03,
   0x7d, 0x1a, 0x93, 0x08, 0x00, 0x07, 0xb3, 0x05, 0x1a, 0x03, 0xa6, 0x95,
   0x93, 0x85, 0x85, 0x03, 0x13, 0x85, 0x05, 0x07, 0x13, 0x06, 0x00, 0x07,
   0xef, 0xd0, 0x0f, 0xf5, 0xc5, 0xb7, 0x93, 0x08, 0x00, 0x07, 0xb3, 0x8a,
   0x19, 0x03, 0xa6, 0x9a, 0x93, 0x8a, 0x8a, 0x03, 0x56, 0x85, 0xca, 0x85,
   0x13, 0x06, 0x80, 0x06, 0xef, 0xd0, 0x4f, 0xf3, 0x23, 0xb4, 0x0a, 0x06,
   0x83, 0xb2, 0x04, 0x03, 0x85, 0x02, 0xc1, 0x48, 0x63, 0xf3, 0x58, 0x00,
   0xc1, 0x42, 0x23, 0xb8, 0x54, 0x02, 0x05, 0x45, 0x11, 0xa0, 0x01, 0x45,
   0x82, 0x60, 0x22, 0x64, 0xc2, 0x64, 0x62, 0x69, 0x82, 0x79, 0x22, 0x7a,
   0xc2, 0x7a, 0x62, 0x7b, 0x86, 0x6b, 0x26, 0x6c, 0xc6, 0x6c, 0x66, 0x6d,
   0x86, 0x7d, 0x65, 0x61, 0x82, 0x80]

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
   ⟨34, .base 0x008d3283, .LOAD (8, r 26, r 5, false, 8), .LOAD (8, r 26, r 5, false, 8)⟩,
   ⟨38, .base 0x04828513, .ITYPE (72, r 5, r 10, .ADDI), .ITYPE (72, r 5, r 10, .ADDI)⟩,
   ⟨42, .compressed 0x85ca, .C_MV (r 11, r 18), .RTYPE (r 18, r 0, r 11, .ADD)⟩,
   ⟨44, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨48, .base 0xfe0fd0ef, .JAL (-10272, r 1), .JAL (-10272, r 1)⟩,
   ⟨52, .compressed 0xe959, .C_BNEZ (75, c 2), .BTYPE (150, r 0, r 10, .BNE)⟩,
   ⟨54, .compressed 0x8526, .C_MV (r 10, r 9), .RTYPE (r 9, r 0, r 10, .ADD)⟩,
   ⟨56, .compressed 0x85ca, .C_MV (r 11, r 18), .RTYPE (r 18, r 0, r 11, .ADD)⟩,
   ⟨58, .base 0xf17ff0ef, .JAL (-234, r 1), .JAL (-234, r 1)⟩,
   ⟨62, .compressed 0xe551, .C_BNEZ (70, c 2), .BTYPE (140, r 0, r 10, .BNE)⟩,
   ⟨64, .base 0x0304ba03, .LOAD (48, r 9, r 20, false, 8), .LOAD (48, r 9, r 20, false, 8)⟩,
   ⟨68, .compressed 0x4981, .C_LI (0, r 19), .ITYPE (0, r 0, r 19, .ADDI)⟩,
   ⟨70, .base 0x0349f063, .BTYPE (32, r 20, r 19, .BGEU), .BTYPE (32, r 20, r 19, .BGEU)⟩,
   ⟨74, .base 0x07000893, .ITYPE (112, r 0, r 17, .ADDI), .ITYPE (112, r 0, r 17, .ADDI)⟩,
   ⟨78, .base 0x031985b3, .MUL (r 17, r 19, r 11, lowProduct), .MUL (r 17, r 19, r 11, lowProduct)⟩,
   ⟨82, .compressed 0x95a6, .C_ADD (r 11, r 9), .RTYPE (r 9, r 11, r 11, .ADD)⟩,
   ⟨84, .base 0x03858593, .ITYPE (56, r 11, r 11, .ADDI), .ITYPE (56, r 11, r 11, .ADDI)⟩,
   ⟨88, .compressed 0x854a, .C_MV (r 10, r 18), .RTYPE (r 18, r 0, r 10, .ADD)⟩,
   ⟨90, .compressed 0x8626, .C_MV (r 12, r 9), .RTYPE (r 9, r 0, r 12, .ADD)⟩,
   ⟨92, .base 0xf65ff0ef, .JAL (-156, r 1), .JAL (-156, r 1)⟩,
   ⟨96, .compressed 0xe119, .C_BNEZ (3, c 2), .BTYPE (6, r 0, r 10, .BNE)⟩,
   ⟨98, .compressed 0x0985, .C_ADDI (1, r 19), .ITYPE (1, r 19, r 19, .ADDI)⟩,
   ⟨100, .compressed 0xb7cd, .C_J (-15), .JAL (-30, r 0)⟩,
   ⟨102, .compressed 0x48c1, .C_LI (16, r 17), .ITYPE (16, r 0, r 17, .ADDI)⟩,
   ⟨104, .base 0x0719f163, .BTYPE (98, r 17, r 19, .BGEU), .BTYPE (98, r 17, r 19, .BGEU)⟩,
   ⟨108, .compressed 0x48c1, .C_LI (16, r 17), .ITYPE (16, r 0, r 17, .ADDI)⟩,
   ⟨110, .base 0x011a6363, .BTYPE (6, r 17, r 20, .BLTU), .BTYPE (6, r 17, r 20, .BLTU)⟩,
   ⟨114, .compressed 0x4a3d, .C_LI (15, r 20), .ITYPE (15, r 0, r 20, .ADDI)⟩,
   ⟨116, .base 0x0349f163, .BTYPE (34, r 20, r 19, .BGEU), .BTYPE (34, r 20, r 19, .BGEU)⟩,
   ⟨120, .compressed 0x1a7d, .C_ADDI (-1, r 20), .ITYPE (-1, r 20, r 20, .ADDI)⟩,
   ⟨122, .base 0x07000893, .ITYPE (112, r 0, r 17, .ADDI), .ITYPE (112, r 0, r 17, .ADDI)⟩,
   ⟨126, .base 0x031a05b3, .MUL (r 17, r 20, r 11, lowProduct), .MUL (r 17, r 20, r 11, lowProduct)⟩,
   ⟨130, .compressed 0x95a6, .C_ADD (r 11, r 9), .RTYPE (r 9, r 11, r 11, .ADD)⟩,
   ⟨132, .base 0x03858593, .ITYPE (56, r 11, r 11, .ADDI), .ITYPE (56, r 11, r 11, .ADDI)⟩,
   ⟨136, .base 0x07058513, .ITYPE (112, r 11, r 10, .ADDI), .ITYPE (112, r 11, r 10, .ADDI)⟩,
   ⟨140, .base 0x07000613, .ITYPE (112, r 0, r 12, .ADDI), .ITYPE (112, r 0, r 12, .ADDI)⟩,
   ⟨144, .base 0xf50fd0ef, .JAL (-10416, r 1), .JAL (-10416, r 1)⟩,
   ⟨148, .compressed 0xb7c5, .C_J (-16), .JAL (-32, r 0)⟩,
   ⟨150, .base 0x07000893, .ITYPE (112, r 0, r 17, .ADDI), .ITYPE (112, r 0, r 17, .ADDI)⟩,
   ⟨154, .base 0x03198ab3, .MUL (r 17, r 19, r 21, lowProduct), .MUL (r 17, r 19, r 21, lowProduct)⟩,
   ⟨158, .compressed 0x9aa6, .C_ADD (r 21, r 9), .RTYPE (r 9, r 21, r 21, .ADD)⟩,
   ⟨160, .base 0x038a8a93, .ITYPE (56, r 21, r 21, .ADDI), .ITYPE (56, r 21, r 21, .ADDI)⟩,
   ⟨164, .compressed 0x8556, .C_MV (r 10, r 21), .RTYPE (r 21, r 0, r 10, .ADD)⟩,
   ⟨166, .compressed 0x85ca, .C_MV (r 11, r 18), .RTYPE (r 18, r 0, r 11, .ADD)⟩,
   ⟨168, .base 0x06800613, .ITYPE (104, r 0, r 12, .ADDI), .ITYPE (104, r 0, r 12, .ADDI)⟩,
   ⟨172, .base 0xf34fd0ef, .JAL (-10444, r 1), .JAL (-10444, r 1)⟩,
   ⟨176, .base 0x060ab423, .STORE (104, r 0, r 21, 8), .STORE (104, r 0, r 21, 8)⟩,
   ⟨180, .base 0x0304b283, .LOAD (48, r 9, r 5, false, 8), .LOAD (48, r 9, r 5, false, 8)⟩,
   ⟨184, .compressed 0x0285, .C_ADDI (1, r 5), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   ⟨186, .compressed 0x48c1, .C_LI (16, r 17), .ITYPE (16, r 0, r 17, .ADDI)⟩,
   ⟨188, .base 0x0058f363, .BTYPE (6, r 5, r 17, .BGEU), .BTYPE (6, r 5, r 17, .BGEU)⟩,
   ⟨192, .compressed 0x42c1, .C_LI (16, r 5), .ITYPE (16, r 0, r 5, .ADDI)⟩,
   ⟨194, .base 0x0254b823, .STORE (48, r 5, r 9, 8), .STORE (48, r 5, r 9, 8)⟩,
   ⟨198, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨200, .compressed 0xa011, .C_J (2), .JAL (4, r 0)⟩,
   ⟨202, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   loadSite 204 0x6082 0 (r 1),
   loadSite 206 0x6422 1 (r 8),
   loadSite 208 0x64c2 2 (r 9),
   loadSite 210 0x6962 3 (r 18),
   loadSite 212 0x7982 4 (r 19),
   loadSite 214 0x7a22 5 (r 20),
   loadSite 216 0x7ac2 6 (r 21),
   loadSite 218 0x7b62 7 (r 22),
   loadSite 220 0x6b86 8 (r 23),
   loadSite 222 0x6c26 9 (r 24),
   loadSite 224 0x6cc6 10 (r 25),
   loadSite 226 0x6d66 11 (r 26),
   loadSite 228 0x7d86 12 (r 27),
   ⟨230, .compressed 0x6165, .C_ADDI16SP (7), .ITYPE (112, r 2, r 2, .ADDI)⟩,
   ⟨232, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

abbrev SiteIndex := Fin 88

def siteAt (index : SiteIndex) : Site := sites[index.val]'index.isLt

def sitePC (base : Address) (index : SiteIndex) : Address := base + BitVec.ofNat 64 (siteAt index).offset

def executableExtent : Nat := 236

inductive Callee where
  | equal | find | closer | copy
  deriving DecidableEq, Repr

def Callee.targetDelta : Callee → Address
  | .equal => -10224
  | .find => -176
  | .closer => -64
  | .copy => -10272

def calls : List (Nat × Callee) :=
  [(48, .equal), (58, .find), (92, .closer), (144, .copy), (172, .copy)]

abbrev execute := Discv5.CandidateFind.RISCV64.execute
abbrev retireDecoded := Discv5.CandidateFind.RISCV64.retireDecoded

end Discv5.CandidateInsert.RISCV64
