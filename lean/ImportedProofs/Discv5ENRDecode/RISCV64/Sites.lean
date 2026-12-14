import ImportedProofs.Discv5ENRDecode.RISCV64.Image

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D
open Discv5.LogDistance.RISCV64 (Site)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

private def lowProduct : mul_op := ⟨.Low, .Signed, .Signed⟩

def parserEdge : LinkedImage → Site
  | .runner => ⟨98, .base (parserWord .runner), .JAL (38766, r 1), .JAL (38766, r 1)⟩
  | .node => ⟨98, .base (parserWord .node), .JAL (39950, r 1), .JAL (39950, r 1)⟩

def decompressEdge : LinkedImage → Site
  | .runner => ⟨854, .base (decompressWord .runner), .JAL (26842, r 1), .JAL (26842, r 1)⟩
  | .node => ⟨854, .base (decompressWord .node), .JAL (28026, r 1), .JAL (28026, r 1)⟩

def verifyEdge : LinkedImage → Site
  | .runner => ⟨986, .base (verifyWord .runner), .JAL (31334, r 1), .JAL (31334, r 1)⟩
  | .node => ⟨986, .base (verifyWord .node), .JAL (32518, r 1), .JAL (32518, r 1)⟩

def sites0 : List Site :=
  [⟨0, .compressed 0x7119, .C_ADDI16SP (-8), .ITYPE (-128, r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xe422, .C_SDSP (1, r 8), .STORE (8, r 8, r 2, 8)⟩,
   ⟨6, .compressed 0xe826, .C_SDSP (2, r 9), .STORE (16, r 9, r 2, 8)⟩,
   ⟨8, .compressed 0xec4a, .C_SDSP (3, r 18), .STORE (24, r 18, r 2, 8)⟩,
   ⟨10, .compressed 0xf04e, .C_SDSP (4, r 19), .STORE (32, r 19, r 2, 8)⟩,
   ⟨12, .compressed 0xf452, .C_SDSP (5, r 20), .STORE (40, r 20, r 2, 8)⟩,
   ⟨14, .compressed 0xf856, .C_SDSP (6, r 21), .STORE (48, r 21, r 2, 8)⟩,
   ⟨16, .compressed 0xfc5a, .C_SDSP (7, r 22), .STORE (56, r 22, r 2, 8)⟩,
   ⟨18, .compressed 0xe0de, .C_SDSP (8, r 23), .STORE (64, r 23, r 2, 8)⟩,
   ⟨20, .compressed 0xe4e2, .C_SDSP (9, r 24), .STORE (72, r 24, r 2, 8)⟩,
   ⟨22, .compressed 0xe8e6, .C_SDSP (10, r 25), .STORE (80, r 25, r 2, 8)⟩,
   ⟨24, .compressed 0xecea, .C_SDSP (11, r 26), .STORE (88, r 26, r 2, 8)⟩,
   ⟨26, .compressed 0xf0ee, .C_SDSP (12, r 27), .STORE (96, r 27, r 2, 8)⟩,
   ⟨28, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨30, .compressed 0x892e, .C_MV (r 18, r 11), .RTYPE (r 11, r 0, r 18, .ADD)⟩]

def sites1 : List Site :=
  [⟨32, .compressed 0x89b2, .C_MV (r 19, r 12), .RTYPE (r 12, r 0, r 19, .ADD)⟩,
   ⟨34, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨36, .base 0x00093283, .LOAD (0, r 18, r 5, false, 8), .LOAD (0, r 18, r 5, false, 8)⟩,
   ⟨40, .compressed 0x4895, .C_LI (5, r 17), .ITYPE (5, r 0, r 17, .ADDI)⟩,
   ⟨42, .compressed 0x08ae, .C_SLLI (11, r 17), .SHIFTIOP (11, r 17, r 17, .SLLI)⟩,
   ⟨44, .base 0x3d12e163, .BTYPE (962, r 17, r 5, .BLTU), .BTYPE (962, r 17, r 5, .BLTU)⟩,
   ⟨48, .compressed 0x854e, .C_MV (r 10, r 19), .RTYPE (r 19, r 0, r 10, .ADD)⟩,
   ⟨50, .compressed 0x6585, .C_LUI (1, r 11), .UTYPE (1, r 11, .LUI)⟩,
   ⟨52, .base 0xc8858593, .ITYPE (-888, r 11, r 11, .ADDI), .ITYPE (-888, r 11, r 11, .ADDI)⟩,
   ⟨56, .base 0xc69ff0ef, .JAL (-920, r 1), .JAL (-920, r 1)⟩,
   ⟨60, .base 0x0104b283, .LOAD (16, r 9, r 5, false, 8), .LOAD (16, r 9, r 5, false, 8)⟩,
   ⟨64, .base 0x3a028663, .BTYPE (940, r 0, r 5, .BEQ), .BTYPE (940, r 0, r 5, .BEQ)⟩,
   ⟨68, .base 0x12c00893, .ITYPE (300, r 0, r 17, .ADDI), .ITYPE (300, r 0, r 17, .ADDI)⟩,
   ⟨72, .base 0x3a58e263, .BTYPE (932, r 5, r 17, .BLTU), .BTYPE (932, r 5, r 17, .BLTU)⟩,
   ⟨76, .base 0x0084ba03, .LOAD (8, r 9, r 20, false, 8), .LOAD (8, r 9, r 20, false, 8)⟩,
   ⟨80, .compressed 0x9a26, .C_ADD (r 20, r 9), .RTYPE (r 9, r 20, r 20, .ADD)⟩]

def sites2 (linked : LinkedImage) : List Site :=
  [⟨82, .base 0x1e090593, .ITYPE (480, r 18, r 11, .ADDI), .ITYPE (480, r 18, r 11, .ADDI)⟩,
   ⟨86, .compressed 0x6289, .C_LUI (2, r 5), .UTYPE (2, r 5, .LUI)⟩,
   ⟨88, .base 0x59828293, .ITYPE (1432, r 5, r 5, .ADDI), .ITYPE (1432, r 5, r 5, .ADDI)⟩,
   ⟨92, .base 0x0055b023, .STORE (0, r 5, r 11, 8), .STORE (0, r 5, r 11, 8)⟩,
   ⟨96, .compressed 0x8526, .C_MV (r 10, r 9), .RTYPE (r 9, r 0, r 10, .ADD)⟩,
   parserEdge linked,
   ⟨102, .base 0x38051363, .BTYPE (902, r 0, r 10, .BNE), .BTYPE (902, r 0, r 10, .BNE)⟩,
   ⟨106, .base 0x1e090313, .ITYPE (480, r 18, r 6, .ADDI), .ITYPE (480, r 18, r 6, .ADDI)⟩,
   ⟨110, .base 0x00833383, .LOAD (8, r 6, r 7, false, 8), .LOAD (8, r 6, r 7, false, 8)⟩,
   ⟨114, .base 0x00730ab3, .RTYPE (r 7, r 6, r 21, .ADD), .RTYPE (r 7, r 6, r 21, .ADD)⟩,
   ⟨118, .base 0x01033b03, .LOAD (16, r 6, r 22, false, 8), .LOAD (16, r 6, r 22, false, 8)⟩,
   ⟨122, .base 0x000ab283, .LOAD (0, r 21, r 5, false, 8), .LOAD (0, r 21, r 5, false, 8)⟩,
   ⟨126, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨128, .base 0x37129663, .BTYPE (876, r 17, r 5, .BNE), .BTYPE (876, r 17, r 5, .BNE)⟩,
   ⟨132, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨134, .base 0x3768f363, .BTYPE (870, r 22, r 17, .BGEU), .BTYPE (870, r 22, r 17, .BGEU)⟩]

def sites3 : List Site :=
  [⟨138, .base 0x020a8e13, .ITYPE (32, r 21, r 28, .ADDI), .ITYPE (32, r 21, r 28, .ADDI)⟩,
   ⟨142, .base 0x000e3283, .LOAD (0, r 28, r 5, false, 8), .LOAD (0, r 28, r 5, false, 8)⟩,
   ⟨146, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨148, .base 0x35129c63, .BTYPE (856, r 17, r 5, .BNE), .BTYPE (856, r 17, r 5, .BNE)⟩,
   ⟨152, .base 0x010e3283, .LOAD (16, r 28, r 5, false, 8), .LOAD (16, r 28, r 5, false, 8)⟩,
   ⟨156, .base 0x04000893, .ITYPE (64, r 0, r 17, .ADDI), .ITYPE (64, r 0, r 17, .ADDI)⟩,
   ⟨160, .base 0x35129663, .BTYPE (844, r 17, r 5, .BNE), .BTYPE (844, r 17, r 5, .BNE)⟩,
   ⟨164, .compressed 0xfcf2, .C_SDSP (15, r 28), .STORE (120, r 28, r 2, 8)⟩,
   ⟨166, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨168, .base 0x3568f263, .BTYPE (836, r 22, r 17, .BGEU), .BTYPE (836, r 22, r 17, .BGEU)⟩,
   ⟨172, .base 0x040a8e13, .ITYPE (64, r 21, r 28, .ADDI), .ITYPE (64, r 21, r 28, .ADDI)⟩,
   ⟨176, .base 0x000e3283, .LOAD (0, r 28, r 5, false, 8), .LOAD (0, r 28, r 5, false, 8)⟩,
   ⟨180, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨182, .base 0x33129b63, .BTYPE (822, r 17, r 5, .BNE), .BTYPE (822, r 17, r 5, .BNE)⟩,
   ⟨186, .base 0x008e3303, .LOAD (8, r 28, r 6, false, 8), .LOAD (8, r 28, r 6, false, 8)⟩,
   ⟨190, .compressed 0x9352, .C_ADD (r 6, r 20), .RTYPE (r 20, r 6, r 6, .ADD)⟩]

def sites4 : List Site :=
  [⟨192, .base 0x010e3383, .LOAD (16, r 28, r 7, false, 8), .LOAD (16, r 28, r 7, false, 8)⟩,
   ⟨196, .compressed 0x42a1, .C_LI (8, r 5), .ITYPE (8, r 0, r 5, .ADDI)⟩,
   ⟨198, .base 0x3272e363, .BTYPE (806, r 7, r 5, .BLTU), .BTYPE (806, r 7, r 5, .BLTU)⟩,
   ⟨202, .base 0x00038663, .BTYPE (12, r 0, r 7, .BEQ), .BTYPE (12, r 0, r 7, .BEQ)⟩,
   ⟨206, .base 0x00034283, .LOAD (0, r 6, r 5, true, 1), .LOAD (0, r 6, r 5, true, 1)⟩,
   ⟨210, .base 0x30028d63, .BTYPE (794, r 0, r 5, .BEQ), .BTYPE (794, r 0, r 5, .BEQ)⟩,
   ⟨214, .compressed 0x851a, .C_MV (r 10, r 6), .RTYPE (r 6, r 0, r 10, .ADD)⟩,
   ⟨216, .compressed 0x859e, .C_MV (r 11, r 7), .RTYPE (r 7, r 0, r 11, .ADD)⟩,
   ⟨218, .base 0xc47ff0ef, .JAL (-954, r 1), .JAL (-954, r 1)⟩,
   ⟨222, .base 0x04a9b423, .STORE (72, r 10, r 19, 8), .STORE (72, r 10, r 19, 8)⟩,
   ⟨226, .compressed 0x4b8d, .C_LI (3, r 23), .ITYPE (3, r 0, r 23, .ADDI)⟩,
   ⟨228, .compressed 0x4c01, .C_LI (0, r 24), .ITYPE (0, r 0, r 24, .ADDI)⟩,
   ⟨230, .compressed 0x4c81, .C_LI (0, r 25), .ITYPE (0, r 0, r 25, .ADDI)⟩,
   ⟨232, .compressed 0x4d01, .C_LI (0, r 26), .ITYPE (0, r 0, r 26, .ADDI)⟩,
   ⟨234, .base 0x256bfd63, .BTYPE (602, r 22, r 23, .BGEU), .BTYPE (602, r 22, r 23, .BGEU)⟩,
   ⟨238, .base 0x005b9e13, .SHIFTIOP (5, r 23, r 28, .SLLI), .SHIFTIOP (5, r 23, r 28, .SLLI)⟩]

def sites5 : List Site :=
  [⟨242, .compressed 0x9e56, .C_ADD (r 28, r 21), .RTYPE (r 21, r 28, r 28, .ADD)⟩,
   ⟨244, .base 0x000e3283, .LOAD (0, r 28, r 5, false, 8), .LOAD (0, r 28, r 5, false, 8)⟩,
   ⟨248, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨250, .base 0x2f129963, .BTYPE (754, r 17, r 5, .BNE), .BTYPE (754, r 17, r 5, .BNE)⟩,
   ⟨254, .base 0x008e3f03, .LOAD (8, r 28, r 30, false, 8), .LOAD (8, r 28, r 30, false, 8)⟩,
   ⟨258, .compressed 0x9f52, .C_ADD (r 30, r 20), .RTYPE (r 20, r 30, r 30, .ADD)⟩,
   ⟨260, .base 0x010e3f83, .LOAD (16, r 28, r 31, false, 8), .LOAD (16, r 28, r 31, false, 8)⟩,
   ⟨264, .base 0x020c0963, .BTYPE (50, r 0, r 24, .BEQ), .BTYPE (50, r 0, r 24, .BEQ)⟩,
   ⟨268, .compressed 0x77c6, .C_LDSP (14, r 15), .LOAD (112, r 2, r 15, false, 8)⟩,
   ⟨270, .compressed 0x4281, .C_LI (0, r 5), .ITYPE (0, r 0, r 5, .ADDI)⟩,
   ⟨272, .base 0x00f2e563, .BTYPE (10, r 15, r 5, .BLTU), .BTYPE (10, r 15, r 5, .BLTU)⟩,
   ⟨276, .base 0x03f7e363, .BTYPE (38, r 31, r 15, .BLTU), .BTYPE (38, r 31, r 15, .BLTU)⟩,
   ⟨280, .compressed 0xacd1, .C_J (362), .JAL (724, r 0)⟩,
   ⟨282, .base 0x2df2f963, .BTYPE (722, r 31, r 5, .BGEU), .BTYPE (722, r 31, r 5, .BGEU)⟩,
   ⟨286, .base 0x005c0333, .RTYPE (r 5, r 24, r 6, .ADD), .RTYPE (r 5, r 24, r 6, .ADD)⟩,
   ⟨290, .base 0x00034303, .LOAD (0, r 6, r 6, true, 1), .LOAD (0, r 6, r 6, true, 1)⟩]

def sites6 : List Site :=
  [⟨294, .base 0x005f03b3, .RTYPE (r 5, r 30, r 7, .ADD), .RTYPE (r 5, r 30, r 7, .ADD)⟩,
   ⟨298, .base 0x0003c383, .LOAD (0, r 7, r 7, true, 1), .LOAD (0, r 7, r 7, true, 1)⟩,
   ⟨302, .base 0x00736663, .BTYPE (12, r 7, r 6, .BLTU), .BTYPE (12, r 7, r 6, .BLTU)⟩,
   ⟨306, .base 0x2a63ed63, .BTYPE (698, r 6, r 7, .BLTU), .BTYPE (698, r 6, r 7, .BLTU)⟩,
   ⟨310, .compressed 0x0285, .C_ADDI (1, r 5), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   ⟨312, .compressed 0xbfe1, .C_J (-20), .JAL (-40, r 0)⟩,
   ⟨314, .compressed 0x8c7a, .C_MV (r 24, r 30), .RTYPE (r 30, r 0, r 24, .ADD)⟩,
   ⟨316, .compressed 0xf8fe, .C_SDSP (14, r 31), .STORE (112, r 31, r 2, 8)⟩,
   ⟨318, .base 0x08000893, .ITYPE (128, r 0, r 17, .ADDI), .ITYPE (128, r 0, r 17, .ADDI)⟩,
   ⟨322, .base 0x2b1cf563, .BTYPE (682, r 17, r 25, .BGEU), .BTYPE (682, r 17, r 25, .BGEU)⟩,
   ⟨326, .base 0x001b8e93, .ITYPE (1, r 23, r 29, .ADDI), .ITYPE (1, r 23, r 29, .ADDI)⟩,
   ⟨330, .base 0x2b6ef163, .BTYPE (674, r 22, r 29, .BGEU), .BTYPE (674, r 22, r 29, .BGEU)⟩,
   ⟨334, .base 0x005e9e13, .SHIFTIOP (5, r 29, r 28, .SLLI), .SHIFTIOP (5, r 29, r 28, .SLLI)⟩,
   ⟨338, .compressed 0x9e56, .C_ADD (r 28, r 21), .RTYPE (r 21, r 28, r 28, .ADD)⟩,
   ⟨340, .compressed 0x42e1, .C_LI (24, r 5), .ITYPE (24, r 0, r 5, .ADDI)⟩,
   ⟨342, .base 0x025c82b3, .MUL (r 5, r 25, r 5, lowProduct), .MUL (r 5, r 25, r 5, lowProduct)⟩]

def sites7 : List Site :=
  [⟨346, .base 0x08898813, .ITYPE (136, r 19, r 16, .ADDI), .ITYPE (136, r 19, r 16, .ADDI)⟩,
   ⟨350, .compressed 0x9816, .C_ADD (r 16, r 5), .RTYPE (r 5, r 16, r 16, .ADD)⟩,
   ⟨352, .base 0x414f02b3, .RTYPE (r 20, r 30, r 5, .SUB), .RTYPE (r 20, r 30, r 5, .SUB)⟩,
   ⟨356, .base 0x00582023, .STORE (0, r 5, r 16, 4), .STORE (0, r 5, r 16, 4)⟩,
   ⟨360, .base 0x01f82223, .STORE (4, r 31, r 16, 4), .STORE (4, r 31, r 16, 4)⟩,
   ⟨364, .base 0x000e3283, .LOAD (0, r 28, r 5, false, 8), .LOAD (0, r 28, r 5, false, 8)⟩,
   ⟨368, .base 0x00582823, .STORE (16, r 5, r 16, 4), .STORE (16, r 5, r 16, 4)⟩,
   ⟨372, .base 0x008e3303, .LOAD (8, r 28, r 6, false, 8), .LOAD (8, r 28, r 6, false, 8)⟩,
   ⟨376, .base 0x010e3383, .LOAD (16, r 28, r 7, false, 8), .LOAD (16, r 28, r 7, false, 8)⟩,
   ⟨380, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨382, .base 0x03128363, .BTYPE (38, r 17, r 5, .BEQ), .BTYPE (38, r 17, r 5, .BEQ)⟩,
   ⟨386, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨388, .base 0x03700893, .ITYPE (55, r 0, r 17, .ADDI), .ITYPE (55, r 0, r 17, .ADDI)⟩,
   ⟨392, .base 0x0078f663, .BTYPE (12, r 7, r 17, .BGEU), .BTYPE (12, r 7, r 17, .BGEU)⟩,
   ⟨396, .compressed 0x871e, .C_MV (r 14, r 7), .RTYPE (r 7, r 0, r 14, .ADD)⟩,
   ⟨398, .compressed 0x0285, .C_ADDI (1, r 5), .ITYPE (1, r 5, r 5, .ADDI)⟩]

def sites8 : List Site :=
  [⟨400, .compressed 0x8321, .C_SRLI (8, c 6), .SHIFTIOP (8, r 14, r 14, .SRLI)⟩,
   ⟨402, .compressed 0xff75, .C_BNEZ (-2, c 6), .BTYPE (-4, r 0, r 14, .BNE)⟩,
   ⟨404, .base 0x40530333, .RTYPE (r 5, r 6, r 6, .SUB), .RTYPE (r 5, r 6, r 6, .SUB)⟩,
   ⟨408, .compressed 0x9396, .C_ADD (r 7, r 5), .RTYPE (r 5, r 7, r 7, .ADD)⟩,
   ⟨410, .base 0x00682423, .STORE (8, r 6, r 16, 4), .STORE (8, r 6, r 16, 4)⟩,
   ⟨414, .base 0x00782623, .STORE (12, r 7, r 16, 4), .STORE (12, r 7, r 16, 4)⟩,
   ⟨418, .compressed 0xa271, .C_J (198), .JAL (396, r 0)⟩,
   ⟨420, .base 0x00682423, .STORE (8, r 6, r 16, 4), .STORE (8, r 6, r 16, 4)⟩,
   ⟨424, .base 0x00782623, .STORE (12, r 7, r 16, 4), .STORE (12, r 7, r 16, 4)⟩,
   ⟨428, .compressed 0x9352, .C_ADD (r 6, r 20), .RTYPE (r 20, r 6, r 6, .ADD)⟩,
   ⟨430, .base 0x00000797, .UTYPE (0, r 15, .AUIPC), .UTYPE (0, r 15, .AUIPC)⟩,
   ⟨434, .base 0x26278793, .ITYPE (610, r 15, r 15, .ADDI), .ITYPE (610, r 15, r 15, .ADDI)⟩,
   ⟨438, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨440, .base 0x071f9163, .BTYPE (98, r 17, r 31, .BNE), .BTYPE (98, r 17, r 31, .BNE)⟩,
   ⟨444, .base 0x000f4283, .LOAD (0, r 30, r 5, true, 1), .LOAD (0, r 30, r 5, true, 1)⟩,
   ⟨448, .base 0x001f4703, .LOAD (1, r 30, r 14, true, 1), .LOAD (1, r 30, r 14, true, 1)⟩]

def sites9 : List Site :=
  [⟨452, .compressed 0x0722, .C_SLLI (8, r 14), .SHIFTIOP (8, r 14, r 14, .SLLI)⟩,
   ⟨454, .base 0x00e2e2b3, .RTYPE (r 14, r 5, r 5, .OR), .RTYPE (r 14, r 5, r 5, .OR)⟩,
   ⟨458, .base 0x0007d703, .LOAD (0, r 15, r 14, true, 2), .LOAD (0, r 15, r 14, true, 2)⟩,
   ⟨462, .base 0x02e29263, .BTYPE (36, r 14, r 5, .BNE), .BTYPE (36, r 14, r 5, .BNE)⟩,
   ⟨466, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨468, .base 0x21139c63, .BTYPE (536, r 17, r 7, .BNE), .BTYPE (536, r 17, r 7, .BNE)⟩,
   ⟨472, .base 0x00034683, .LOAD (0, r 6, r 13, true, 1), .LOAD (0, r 6, r 13, true, 1)⟩,
   ⟨476, .base 0x00134703, .LOAD (1, r 6, r 14, true, 1), .LOAD (1, r 6, r 14, true, 1)⟩,
   ⟨480, .compressed 0x0722, .C_SLLI (8, r 14), .SHIFTIOP (8, r 14, r 14, .SLLI)⟩,
   ⟨482, .compressed 0x8ed9, .C_OR (c 5, c 6), .RTYPE (r 14, r 13, r 13, .OR)⟩,
   ⟨484, .base 0x0027d703, .LOAD (2, r 15, r 14, true, 2), .LOAD (2, r 15, r 14, true, 2)⟩,
   ⟨488, .base 0x20e69263, .BTYPE (516, r 14, r 13, .BNE), .BTYPE (516, r 14, r 13, .BNE)⟩,
   ⟨492, .base 0x001d6d13, .ITYPE (1, r 26, r 26, .ORI), .ITYPE (1, r 26, r 26, .ORI)⟩,
   ⟨496, .compressed 0xaa3d, .C_J (159), .JAL (318, r 0)⟩,
   ⟨498, .base 0x0047d703, .LOAD (4, r 15, r 14, true, 2), .LOAD (4, r 15, r 14, true, 2)⟩,
   ⟨502, .base 0x12e29c63, .BTYPE (312, r 14, r 5, .BNE), .BTYPE (312, r 14, r 5, .BNE)⟩]

def sites10 : List Site :=
  [⟨506, .compressed 0x4891, .C_LI (4, r 17), .ITYPE (4, r 0, r 17, .ADDI)⟩,
   ⟨508, .base 0x13139963, .BTYPE (306, r 17, r 7, .BNE), .BTYPE (306, r 17, r 7, .BNE)⟩,
   ⟨512, .base 0x05098513, .ITYPE (80, r 19, r 10, .ADDI), .ITYPE (80, r 19, r 10, .ADDI)⟩,
   ⟨516, .compressed 0x859a, .C_MV (r 11, r 6), .RTYPE (r 6, r 0, r 11, .ADD)⟩,
   ⟨518, .compressed 0x4611, .C_LI (4, r 12), .ITYPE (4, r 0, r 12, .ADDI)⟩,
   ⟨520, .base 0xa79ff0ef, .JAL (-1416, r 1), .JAL (-1416, r 1)⟩,
   ⟨524, .base 0x0789b683, .LOAD (120, r 19, r 13, false, 8), .LOAD (120, r 19, r 13, false, 8)⟩,
   ⟨528, .base 0x0016e693, .ITYPE (1, r 13, r 13, .ORI), .ITYPE (1, r 13, r 13, .ORI)⟩,
   ⟨532, .base 0x06d9bc23, .STORE (120, r 13, r 19, 8), .STORE (120, r 13, r 19, 8)⟩,
   ⟨536, .compressed 0xaa19, .C_J (139), .JAL (278, r 0)⟩,
   ⟨538, .compressed 0x488d, .C_LI (3, r 17), .ITYPE (3, r 0, r 17, .ADDI)⟩,
   ⟨540, .base 0x071f9c63, .BTYPE (120, r 17, r 31, .BNE), .BTYPE (120, r 17, r 31, .BNE)⟩,
   ⟨544, .base 0x000f4283, .LOAD (0, r 30, r 5, true, 1), .LOAD (0, r 30, r 5, true, 1)⟩,
   ⟨548, .base 0x001f4703, .LOAD (1, r 30, r 14, true, 1), .LOAD (1, r 30, r 14, true, 1)⟩,
   ⟨552, .compressed 0x0722, .C_SLLI (8, r 14), .SHIFTIOP (8, r 14, r 14, .SLLI)⟩,
   ⟨554, .base 0x00e2e2b3, .RTYPE (r 14, r 5, r 5, .OR), .RTYPE (r 14, r 5, r 5, .OR)⟩]

def sites11 : List Site :=
  [⟨558, .base 0x002f4703, .LOAD (2, r 30, r 14, true, 1), .LOAD (2, r 30, r 14, true, 1)⟩,
   ⟨562, .compressed 0x0742, .C_SLLI (16, r 14), .SHIFTIOP (16, r 14, r 14, .SLLI)⟩,
   ⟨564, .base 0x00e2e2b3, .RTYPE (r 14, r 5, r 5, .OR), .RTYPE (r 14, r 5, r 5, .OR)⟩,
   ⟨568, .base 0x0087e703, .LOAD (8, r 15, r 14, true, 4), .LOAD (8, r 15, r 14, true, 4)⟩,
   ⟨572, .base 0x02e29863, .BTYPE (48, r 14, r 5, .BNE), .BTYPE (48, r 14, r 5, .BNE)⟩,
   ⟨576, .compressed 0x4289, .C_LI (2, r 5), .ITYPE (2, r 0, r 5, .ADDI)⟩,
   ⟨578, .base 0x0e72e663, .BTYPE (236, r 7, r 5, .BLTU), .BTYPE (236, r 7, r 5, .BLTU)⟩,
   ⟨582, .base 0x00038663, .BTYPE (12, r 0, r 7, .BEQ), .BTYPE (12, r 0, r 7, .BEQ)⟩,
   ⟨586, .base 0x00034283, .LOAD (0, r 6, r 5, true, 1), .LOAD (0, r 6, r 5, true, 1)⟩,
   ⟨590, .base 0x0e028063, .BTYPE (224, r 0, r 5, .BEQ), .BTYPE (224, r 0, r 5, .BEQ)⟩,
   ⟨594, .compressed 0x851a, .C_MV (r 10, r 6), .RTYPE (r 6, r 0, r 10, .ADD)⟩,
   ⟨596, .compressed 0x859e, .C_MV (r 11, r 7), .RTYPE (r 7, r 0, r 11, .ADD)⟩,
   ⟨598, .base 0xacbff0ef, .JAL (-1334, r 1), .JAL (-1334, r 1)⟩,
   ⟨602, .base 0x04a9bc23, .STORE (88, r 10, r 19, 8), .STORE (88, r 10, r 19, 8)⟩,
   ⟨606, .base 0x0789b683, .LOAD (120, r 19, r 13, false, 8), .LOAD (120, r 19, r 13, false, 8)⟩,
   ⟨610, .base 0x0026e693, .ITYPE (2, r 13, r 13, .ORI), .ITYPE (2, r 13, r 13, .ORI)⟩]

def sites12 : List Site :=
  [⟨614, .base 0x06d9bc23, .STORE (120, r 13, r 19, 8), .STORE (120, r 13, r 19, 8)⟩,
   ⟨618, .compressed 0xa0d1, .C_J (98), .JAL (196, r 0)⟩,
   ⟨620, .base 0x00c7e703, .LOAD (12, r 15, r 14, true, 4), .LOAD (12, r 15, r 14, true, 4)⟩,
   ⟨624, .base 0x0ae29f63, .BTYPE (190, r 14, r 5, .BNE), .BTYPE (190, r 14, r 5, .BNE)⟩,
   ⟨628, .compressed 0x48c1, .C_LI (16, r 17), .ITYPE (16, r 0, r 17, .ADDI)⟩,
   ⟨630, .base 0x0b139c63, .BTYPE (184, r 17, r 7, .BNE), .BTYPE (184, r 17, r 7, .BNE)⟩,
   ⟨634, .base 0x06098513, .ITYPE (96, r 19, r 10, .ADDI), .ITYPE (96, r 19, r 10, .ADDI)⟩,
   ⟨638, .compressed 0x859a, .C_MV (r 11, r 6), .RTYPE (r 6, r 0, r 11, .ADD)⟩,
   ⟨640, .compressed 0x4641, .C_LI (16, r 12), .ITYPE (16, r 0, r 12, .ADDI)⟩,
   ⟨642, .base 0x9ffff0ef, .JAL (-1538, r 1), .JAL (-1538, r 1)⟩,
   ⟨646, .base 0x0789b683, .LOAD (120, r 19, r 13, false, 8), .LOAD (120, r 19, r 13, false, 8)⟩,
   ⟨650, .base 0x0046e693, .ITYPE (4, r 13, r 13, .ORI), .ITYPE (4, r 13, r 13, .ORI)⟩,
   ⟨654, .base 0x06d9bc23, .STORE (120, r 13, r 19, 8), .STORE (120, r 13, r 19, 8)⟩,
   ⟨658, .compressed 0xa871, .C_J (78), .JAL (156, r 0)⟩,
   ⟨660, .compressed 0x4891, .C_LI (4, r 17), .ITYPE (4, r 0, r 17, .ADDI)⟩,
   ⟨662, .base 0x051f9d63, .BTYPE (90, r 17, r 31, .BNE), .BTYPE (90, r 17, r 31, .BNE)⟩]

def sites13 : List Site :=
  [⟨666, .base 0x000f4283, .LOAD (0, r 30, r 5, true, 1), .LOAD (0, r 30, r 5, true, 1)⟩,
   ⟨670, .base 0x001f4703, .LOAD (1, r 30, r 14, true, 1), .LOAD (1, r 30, r 14, true, 1)⟩,
   ⟨674, .compressed 0x0722, .C_SLLI (8, r 14), .SHIFTIOP (8, r 14, r 14, .SLLI)⟩,
   ⟨676, .base 0x00e2e2b3, .RTYPE (r 14, r 5, r 5, .OR), .RTYPE (r 14, r 5, r 5, .OR)⟩,
   ⟨680, .base 0x002f4703, .LOAD (2, r 30, r 14, true, 1), .LOAD (2, r 30, r 14, true, 1)⟩,
   ⟨684, .compressed 0x0742, .C_SLLI (16, r 14), .SHIFTIOP (16, r 14, r 14, .SLLI)⟩,
   ⟨686, .base 0x00e2e2b3, .RTYPE (r 14, r 5, r 5, .OR), .RTYPE (r 14, r 5, r 5, .OR)⟩,
   ⟨690, .base 0x003f4703, .LOAD (3, r 30, r 14, true, 1), .LOAD (3, r 30, r 14, true, 1)⟩,
   ⟨694, .compressed 0x0762, .C_SLLI (24, r 14), .SHIFTIOP (24, r 14, r 14, .SLLI)⟩,
   ⟨696, .base 0x00e2e2b3, .RTYPE (r 14, r 5, r 5, .OR), .RTYPE (r 14, r 5, r 5, .OR)⟩,
   ⟨700, .base 0x0107e703, .LOAD (16, r 15, r 14, true, 4), .LOAD (16, r 15, r 14, true, 4)⟩,
   ⟨704, .base 0x06e29763, .BTYPE (110, r 14, r 5, .BNE), .BTYPE (110, r 14, r 5, .BNE)⟩,
   ⟨708, .compressed 0x4289, .C_LI (2, r 5), .ITYPE (2, r 0, r 5, .ADDI)⟩,
   ⟨710, .base 0x0672e463, .BTYPE (104, r 7, r 5, .BLTU), .BTYPE (104, r 7, r 5, .BLTU)⟩,
   ⟨714, .base 0x00038663, .BTYPE (12, r 0, r 7, .BEQ), .BTYPE (12, r 0, r 7, .BEQ)⟩,
   ⟨718, .base 0x00034283, .LOAD (0, r 6, r 5, true, 1), .LOAD (0, r 6, r 5, true, 1)⟩]

def sites14 : List Site :=
  [⟨722, .base 0x04028e63, .BTYPE (92, r 0, r 5, .BEQ), .BTYPE (92, r 0, r 5, .BEQ)⟩,
   ⟨726, .compressed 0x851a, .C_MV (r 10, r 6), .RTYPE (r 6, r 0, r 10, .ADD)⟩,
   ⟨728, .compressed 0x859e, .C_MV (r 11, r 7), .RTYPE (r 7, r 0, r 11, .ADD)⟩,
   ⟨730, .base 0xa47ff0ef, .JAL (-1466, r 1), .JAL (-1466, r 1)⟩,
   ⟨734, .base 0x06a9b823, .STORE (112, r 10, r 19, 8), .STORE (112, r 10, r 19, 8)⟩,
   ⟨738, .base 0x0789b683, .LOAD (120, r 19, r 13, false, 8), .LOAD (120, r 19, r 13, false, 8)⟩,
   ⟨742, .base 0x0086e693, .ITYPE (8, r 13, r 13, .ORI), .ITYPE (8, r 13, r 13, .ORI)⟩,
   ⟨746, .base 0x06d9bc23, .STORE (120, r 13, r 19, 8), .STORE (120, r 13, r 19, 8)⟩,
   ⟨750, .compressed 0xa081, .C_J (32), .JAL (64, r 0)⟩,
   ⟨752, .compressed 0x48a5, .C_LI (9, r 17), .ITYPE (9, r 0, r 17, .ADDI)⟩,
   ⟨754, .base 0x031f9e63, .BTYPE (60, r 17, r 31, .BNE), .BTYPE (60, r 17, r 31, .BNE)⟩,
   ⟨758, .compressed 0x4281, .C_LI (0, r 5), .ITYPE (0, r 0, r 5, .ADDI)⟩,
   ⟨760, .base 0x005f06b3, .RTYPE (r 5, r 30, r 13, .ADD), .RTYPE (r 5, r 30, r 13, .ADD)⟩,
   ⟨764, .base 0x0006c683, .LOAD (0, r 13, r 13, true, 1), .LOAD (0, r 13, r 13, true, 1)⟩,
   ⟨768, .base 0x00578733, .RTYPE (r 5, r 15, r 14, .ADD), .RTYPE (r 5, r 15, r 14, .ADD)⟩,
   ⟨772, .base 0x01874703, .LOAD (24, r 14, r 14, true, 1), .LOAD (24, r 14, r 14, true, 1)⟩]

def sites15 : List Site :=
  [⟨776, .base 0x02e69363, .BTYPE (38, r 14, r 13, .BNE), .BTYPE (38, r 14, r 13, .BNE)⟩,
   ⟨780, .compressed 0x0285, .C_ADDI (1, r 5), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   ⟨782, .compressed 0x48a5, .C_LI (9, r 17), .ITYPE (9, r 0, r 17, .ADDI)⟩,
   ⟨784, .base 0xff12e4e3, .BTYPE (-24, r 17, r 5, .BLTU), .BTYPE (-24, r 17, r 5, .BLTU)⟩,
   ⟨788, .base 0x02100893, .ITYPE (33, r 0, r 17, .ADDI), .ITYPE (33, r 0, r 17, .ADDI)⟩,
   ⟨792, .base 0x0d139a63, .BTYPE (212, r 17, r 7, .BNE), .BTYPE (212, r 17, r 7, .BNE)⟩,
   ⟨796, .base 0x02098513, .ITYPE (32, r 19, r 10, .ADDI), .ITYPE (32, r 19, r 10, .ADDI)⟩,
   ⟨800, .compressed 0x859a, .C_MV (r 11, r 6), .RTYPE (r 6, r 0, r 11, .ADD)⟩,
   ⟨802, .base 0x02100613, .ITYPE (33, r 0, r 12, .ADDI), .ITYPE (33, r 0, r 12, .ADDI)⟩,
   ⟨806, .base 0x95bff0ef, .JAL (-1702, r 1), .JAL (-1702, r 1)⟩,
   ⟨810, .base 0x002d6d13, .ITYPE (2, r 26, r 26, .ORI), .ITYPE (2, r 26, r 26, .ORI)⟩,
   ⟨814, .compressed 0x0c85, .C_ADDI (1, r 25), .ITYPE (1, r 25, r 25, .ADDI)⟩,
   ⟨816, .base 0x001b8e93, .ITYPE (1, r 23, r 29, .ADDI), .ITYPE (1, r 23, r 29, .ADDI)⟩,
   ⟨820, .base 0x005e9e13, .SHIFTIOP (5, r 29, r 28, .SLLI), .SHIFTIOP (5, r 29, r 28, .SLLI)⟩,
   ⟨824, .compressed 0x9e56, .C_ADD (r 28, r 21), .RTYPE (r 21, r 28, r 28, .ADD)⟩,
   ⟨826, .base 0x018e3283, .LOAD (24, r 28, r 5, false, 8), .LOAD (24, r 28, r 5, false, 8)⟩]

def sites16 (linked : LinkedImage) : List Site :=
  [⟨830, .base 0x005e8bb3, .RTYPE (r 5, r 29, r 23, .ADD), .RTYPE (r 5, r 29, r 23, .ADD)⟩,
   ⟨834, .compressed 0xb365, .C_J (-300), .JAL (-600, r 0)⟩,
   ⟨836, .compressed 0x488d, .C_LI (3, r 17), .ITYPE (3, r 0, r 17, .ADDI)⟩,
   ⟨838, .base 0x0b1d1363, .BTYPE (166, r 17, r 26, .BNE), .BTYPE (166, r 17, r 26, .BNE)⟩,
   ⟨842, .base 0x0999b023, .STORE (128, r 25, r 19, 8), .STORE (128, r 25, r 19, 8)⟩,
   ⟨846, .base 0x02098513, .ITYPE (32, r 19, r 10, .ADDI), .ITYPE (32, r 19, r 10, .ADDI)⟩,
   ⟨850, .base 0x17890593, .ITYPE (376, r 18, r 11, .ADDI), .ITYPE (376, r 18, r 11, .ADDI)⟩,
   decompressEdge linked,
   ⟨858, .compressed 0xe949, .C_BNEZ (73, c 2), .BTYPE (146, r 0, r 10, .BNE)⟩,
   ⟨860, .base 0x17890513, .ITYPE (376, r 18, r 10, .ADDI), .ITYPE (376, r 18, r 10, .ADDI)⟩,
   ⟨864, .base 0x04000593, .ITYPE (64, r 0, r 11, .ADDI), .ITYPE (64, r 0, r 11, .ADDI)⟩,
   ⟨868, .compressed 0x864e, .C_MV (r 12, r 19), .RTYPE (r 19, r 0, r 12, .ADD)⟩,
   ⟨870, .compressed 0x4685, .C_LI (1, r 13), .ITYPE (1, r 0, r 13, .ADDI)⟩,
   ⟨872, .base 0xb09ff0ef, .JAL (-1272, r 1), .JAL (-1272, r 1)⟩,
   ⟨876, .compressed 0x7e66, .C_LDSP (15, r 28), .LOAD (120, r 2, r 28, false, 8)⟩,
   ⟨878, .base 0x008e3283, .LOAD (8, r 28, r 5, false, 8), .LOAD (8, r 28, r 5, false, 8)⟩]

def sites17 : List Site :=
  [⟨882, .base 0x005a05b3, .RTYPE (r 5, r 20, r 11, .ADD), .RTYPE (r 5, r 20, r 11, .ADD)⟩,
   ⟨886, .base 0x00890513, .ITYPE (8, r 18, r 10, .ADDI), .ITYPE (8, r 18, r 10, .ADDI)⟩,
   ⟨890, .base 0x04000613, .ITYPE (64, r 0, r 12, .ADDI), .ITYPE (64, r 0, r 12, .ADDI)⟩,
   ⟨894, .base 0x903ff0ef, .JAL (-1790, r 1), .JAL (-1790, r 1)⟩,
   ⟨898, .compressed 0x7e66, .C_LDSP (15, r 28), .LOAD (120, r 2, r 28, false, 8)⟩,
   ⟨900, .base 0x008e3b83, .LOAD (8, r 28, r 23, false, 8), .LOAD (8, r 28, r 23, false, 8)⟩,
   ⟨904, .base 0x040b8b93, .ITYPE (64, r 23, r 23, .ADDI), .ITYPE (64, r 23, r 23, .ADDI)⟩,
   ⟨908, .base 0x008ab283, .LOAD (8, r 21, r 5, false, 8), .LOAD (8, r 21, r 5, false, 8)⟩,
   ⟨912, .base 0x010ab303, .LOAD (16, r 21, r 6, false, 8), .LOAD (16, r 21, r 6, false, 8)⟩,
   ⟨916, .base 0x00628c33, .RTYPE (r 6, r 5, r 24, .ADD), .RTYPE (r 6, r 5, r 24, .ADD)⟩,
   ⟨920, .base 0x417c0c33, .RTYPE (r 23, r 24, r 24, .SUB), .RTYPE (r 23, r 24, r 24, .SUB)⟩,
   ⟨924, .base 0x04890513, .ITYPE (72, r 18, r 10, .ADDI), .ITYPE (72, r 18, r 10, .ADDI)⟩,
   ⟨928, .compressed 0x85e2, .C_MV (r 11, r 24), .RTYPE (r 24, r 0, r 11, .ADD)⟩,
   ⟨930, .base 0x0c000613, .ITYPE (192, r 0, r 12, .ADDI), .ITYPE (192, r 0, r 12, .ADDI)⟩,
   ⟨934, .base 0x9bbff0ef, .JAL (-1606, r 1), .JAL (-1606, r 1)⟩,
   ⟨938, .base 0x017a05b3, .RTYPE (r 23, r 20, r 11, .ADD), .RTYPE (r 23, r 20, r 11, .ADD)⟩]

def sites18 (linked : LinkedImage) : List Site :=
  [⟨942, .compressed 0x8662, .C_MV (r 12, r 24), .RTYPE (r 24, r 0, r 12, .ADD)⟩,
   ⟨944, .base 0x8d1ff0ef, .JAL (-1840, r 1), .JAL (-1840, r 1)⟩,
   ⟨948, .base 0x04890593, .ITYPE (72, r 18, r 11, .ADDI), .ITYPE (72, r 18, r 11, .ADDI)⟩,
   ⟨952, .base 0x40b505b3, .RTYPE (r 11, r 10, r 11, .SUB), .RTYPE (r 11, r 10, r 11, .SUB)⟩,
   ⟨956, .base 0x04890513, .ITYPE (72, r 18, r 10, .ADDI), .ITYPE (72, r 18, r 10, .ADDI)⟩,
   ⟨960, .base 0x1b890613, .ITYPE (440, r 18, r 12, .ADDI), .ITYPE (440, r 18, r 12, .ADDI)⟩,
   ⟨964, .compressed 0x4685, .C_LI (1, r 13), .ITYPE (1, r 0, r 13, .ADDI)⟩,
   ⟨966, .base 0xaabff0ef, .JAL (-1366, r 1), .JAL (-1366, r 1)⟩,
   ⟨970, .base 0x02098513, .ITYPE (32, r 19, r 10, .ADDI), .ITYPE (32, r 19, r 10, .ADDI)⟩,
   ⟨974, .base 0x1b890593, .ITYPE (440, r 18, r 11, .ADDI), .ITYPE (440, r 18, r 11, .ADDI)⟩,
   ⟨978, .base 0x00890613, .ITYPE (8, r 18, r 12, .ADDI), .ITYPE (8, r 18, r 12, .ADDI)⟩,
   ⟨982, .base 0x1d890693, .ITYPE (472, r 18, r 13, .ADDI), .ITYPE (472, r 18, r 13, .ADDI)⟩,
   verifyEdge linked,
   ⟨990, .compressed 0xe519, .C_BNEZ (7, c 2), .BTYPE (14, r 0, r 10, .BNE)⟩,
   ⟨992, .base 0x1d893283, .LOAD (472, r 18, r 5, false, 8), .LOAD (472, r 18, r 5, false, 8)⟩,
   ⟨996, .base 0x00028463, .BTYPE (8, r 0, r 5, .BEQ), .BTYPE (8, r 0, r 5, .BEQ)⟩]

def sites19 : List Site :=
  [⟨1000, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨1002, .compressed 0xa011, .C_J (2), .JAL (4, r 0)⟩,
   ⟨1004, .compressed 0x4511, .C_LI (4, r 10), .ITYPE (4, r 0, r 10, .ADDI)⟩,
   ⟨1006, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨1008, .compressed 0x6422, .C_LDSP (1, r 8), .LOAD (8, r 2, r 8, false, 8)⟩,
   ⟨1010, .compressed 0x64c2, .C_LDSP (2, r 9), .LOAD (16, r 2, r 9, false, 8)⟩,
   ⟨1012, .compressed 0x6962, .C_LDSP (3, r 18), .LOAD (24, r 2, r 18, false, 8)⟩,
   ⟨1014, .compressed 0x7982, .C_LDSP (4, r 19), .LOAD (32, r 2, r 19, false, 8)⟩,
   ⟨1016, .compressed 0x7a22, .C_LDSP (5, r 20), .LOAD (40, r 2, r 20, false, 8)⟩,
   ⟨1018, .compressed 0x7ac2, .C_LDSP (6, r 21), .LOAD (48, r 2, r 21, false, 8)⟩,
   ⟨1020, .compressed 0x7b62, .C_LDSP (7, r 22), .LOAD (56, r 2, r 22, false, 8)⟩,
   ⟨1022, .compressed 0x6b86, .C_LDSP (8, r 23), .LOAD (64, r 2, r 23, false, 8)⟩,
   ⟨1024, .compressed 0x6c26, .C_LDSP (9, r 24), .LOAD (72, r 2, r 24, false, 8)⟩,
   ⟨1026, .compressed 0x6cc6, .C_LDSP (10, r 25), .LOAD (80, r 2, r 25, false, 8)⟩,
   ⟨1028, .compressed 0x6d66, .C_LDSP (11, r 26), .LOAD (88, r 2, r 26, false, 8)⟩,
   ⟨1030, .compressed 0x7d86, .C_LDSP (12, r 27), .LOAD (96, r 2, r 27, false, 8)⟩]

def sites20 : List Site :=
  [⟨1032, .compressed 0x6109, .C_ADDI16SP (8), .ITYPE (128, r 2, r 2, .ADDI)⟩,
   ⟨1034, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def sites (linked : LinkedImage) : List Site :=
  sites0 ++
  sites1 ++
  sites2 linked ++
  sites3 ++
  sites4 ++
  sites5 ++
  sites6 ++
  sites7 ++
  sites8 ++
  sites9 ++
  sites10 ++
  sites11 ++
  sites12 ++
  sites13 ++
  sites14 ++
  sites15 ++
  sites16 linked ++
  sites17 ++
  sites18 linked ++
  sites19 ++
  sites20

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sites_match_image (linked : LinkedImage) :
    ((sites linked).map (·.offset), (sites linked).map (·.encoding)) =
      (starts, encodings linked) := by
  cases linked <;> decide +kernel

end Discv5.ENRDecode.RISCV64
