import ImportedProofs.Discv5PacketDecode.RISCV64.Image

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D
open Discv5.LogDistance.RISCV64 (Site)

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def ctrEdge : LinkedImage → Site
  | .runner => ⟨150, .base (ctrWord .runner), .JAL (18906, r 1), .JAL (18906, r 1)⟩
  | .node => ⟨150, .base (ctrWord .node), .JAL (20090, r 1), .JAL (20090, r 1)⟩

def sites0 : List Site :=
  [⟨0, .base 0xb8010113, .ITYPE (-1152, r 2, r 2, .ADDI), .ITYPE (-1152, r 2, r 2, .ADDI)⟩,
   ⟨4, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨6, .compressed 0xe422, .C_SDSP (1, r 8), .STORE (8, r 8, r 2, 8)⟩,
   ⟨8, .compressed 0xe826, .C_SDSP (2, r 9), .STORE (16, r 9, r 2, 8)⟩,
   ⟨10, .compressed 0xec4a, .C_SDSP (3, r 18), .STORE (24, r 18, r 2, 8)⟩,
   ⟨12, .compressed 0xf04e, .C_SDSP (4, r 19), .STORE (32, r 19, r 2, 8)⟩,
   ⟨14, .compressed 0xf452, .C_SDSP (5, r 20), .STORE (40, r 20, r 2, 8)⟩,
   ⟨16, .compressed 0xf856, .C_SDSP (6, r 21), .STORE (48, r 21, r 2, 8)⟩,
   ⟨18, .compressed 0xfc5a, .C_SDSP (7, r 22), .STORE (56, r 22, r 2, 8)⟩,
   ⟨20, .compressed 0xe0de, .C_SDSP (8, r 23), .STORE (64, r 23, r 2, 8)⟩,
   ⟨22, .compressed 0xe4e2, .C_SDSP (9, r 24), .STORE (72, r 24, r 2, 8)⟩,
   ⟨24, .compressed 0xe8e6, .C_SDSP (10, r 25), .STORE (80, r 25, r 2, 8)⟩,
   ⟨26, .compressed 0xecea, .C_SDSP (11, r 26), .STORE (88, r 26, r 2, 8)⟩,
   ⟨28, .compressed 0xf0ee, .C_SDSP (12, r 27), .STORE (96, r 27, r 2, 8)⟩,
   ⟨30, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨32, .compressed 0x892e, .C_MV (r 18, r 11), .RTYPE (r 11, r 0, r 18, .ADD)⟩,
   ⟨34, .compressed 0x89b2, .C_MV (r 19, r 12), .RTYPE (r 12, r 0, r 19, .ADD)⟩,
   ⟨36, .base 0x0104ba83, .LOAD (16, r 9, r 21, false, 8), .LOAD (16, r 9, r 21, false, 8)⟩,
   ⟨40, .base 0x03f00893, .ITYPE (63, r 0, r 17, .ADDI), .ITYPE (63, r 0, r 17, .ADDI)⟩,
   ⟨44, .base 0x1f1ae863, .BTYPE (496, r 17, r 21, .BLTU), .BTYPE (496, r 17, r 21, .BLTU)⟩]

def sites1 : List Site :=
  [⟨48, .base 0x50000893, .ITYPE (1280, r 0, r 17, .ADDI), .ITYPE (1280, r 0, r 17, .ADDI)⟩,
   ⟨52, .base 0x1f58e463, .BTYPE (488, r 21, r 17, .BLTU), .BTYPE (488, r 21, r 17, .BLTU)⟩,
   ⟨56, .base 0x0084ba03, .LOAD (8, r 9, r 20, false, 8), .LOAD (8, r 9, r 20, false, 8)⟩,
   ⟨60, .compressed 0x9a26, .C_ADD (r 20, r 9), .RTYPE (r 9, r 20, r 20, .ADD)⟩,
   ⟨62, .compressed 0x854e, .C_MV (r 10, r 19), .RTYPE (r 19, r 0, r 10, .ADD)⟩,
   ⟨64, .compressed 0x85d2, .C_MV (r 11, r 20), .RTYPE (r 20, r 0, r 11, .ADD)⟩,
   ⟨66, .compressed 0x4641, .C_LI (16, r 12), .ITYPE (16, r 0, r 12, .ADDI)⟩,
   ⟨68, .base 0xe1cff0ef, .JAL (-2532, r 1), .JAL (-2532, r 1)⟩,
   ⟨72, .base 0xff0a8293, .ITYPE (-16, r 21, r 5, .ADDI), .ITYPE (-16, r 21, r 5, .ADDI)⟩,
   ⟨76, .base 0x1f000313, .ITYPE (496, r 0, r 6, .ADDI), .ITYPE (496, r 0, r 6, .ADDI)⟩,
   ⟨80, .base 0x00537363, .BTYPE (6, r 5, r 6, .BGEU), .BTYPE (6, r 5, r 6, .BGEU)⟩,
   ⟨84, .compressed 0x829a, .C_MV (r 5, r 6), .RTYPE (r 6, r 0, r 5, .ADD)⟩,
   ⟨86, .base 0x07010393, .ITYPE (112, r 2, r 7, .ADDI), .ITYPE (112, r 2, r 7, .ADDI)⟩,
   ⟨90, .base 0x0053b823, .STORE (16, r 5, r 7, 8), .STORE (16, r 5, r 7, 8)⟩,
   ⟨94, .base 0x20800893, .ITYPE (520, r 0, r 17, .ADDI), .ITYPE (520, r 0, r 17, .ADDI)⟩,
   ⟨98, .base 0x0113b023, .STORE (0, r 17, r 7, 8), .STORE (0, r 17, r 7, 8)⟩,
   ⟨102, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨104, .base 0x0113b423, .STORE (8, r 17, r 7, 8), .STORE (8, r 17, r 7, 8)⟩,
   ⟨108, .base 0x27810393, .ITYPE (632, r 2, r 7, .ADDI), .ITYPE (632, r 2, r 7, .ADDI)⟩,
   ⟨112, .base 0x0003b823, .STORE (16, r 0, r 7, 8), .STORE (16, r 0, r 7, 8)⟩]

def sites2 (linked : LinkedImage) : List Site :=
  [⟨116, .base 0x20800893, .ITYPE (520, r 0, r 17, .ADDI), .ITYPE (520, r 0, r 17, .ADDI)⟩,
   ⟨120, .base 0x0113b023, .STORE (0, r 17, r 7, 8), .STORE (0, r 17, r 7, 8)⟩,
   ⟨124, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨126, .base 0x0113b423, .STORE (8, r 17, r 7, 8), .STORE (8, r 17, r 7, 8)⟩,
   ⟨130, .compressed 0x0128, .C_ADDI4SPN (c 2, 34), .ITYPE (136, r 2, r 10, .ADDI)⟩,
   ⟨132, .base 0x010a0593, .ITYPE (16, r 20, r 11, .ADDI), .ITYPE (16, r 20, r 11, .ADDI)⟩,
   ⟨136, .compressed 0x8616, .C_MV (r 12, r 5), .RTYPE (r 5, r 0, r 12, .ADD)⟩,
   ⟨138, .base 0xdd6ff0ef, .JAL (-2602, r 1), .JAL (-2602, r 1)⟩,
   ⟨142, .compressed 0x854a, .C_MV (r 10, r 18), .RTYPE (r 18, r 0, r 10, .ADD)⟩,
   ⟨144, .compressed 0x85ce, .C_MV (r 11, r 19), .RTYPE (r 19, r 0, r 11, .ADD)⟩,
   ⟨146, .compressed 0x1890, .C_ADDI4SPN (c 4, 28), .ITYPE (112, r 2, r 12, .ADDI)⟩,
   ⟨148, .compressed 0x1cb4, .C_ADDI4SPN (c 5, 158), .ITYPE (632, r 2, r 13, .ADDI)⟩,
   ctrEdge linked,
   ⟨154, .base 0x29010b13, .ITYPE (656, r 2, r 22, .ADDI), .ITYPE (656, r 2, r 22, .ADDI)⟩,
   ⟨158, .base 0x00000397, .UTYPE (0, r 7, .AUIPC), .UTYPE (0, r 7, .AUIPC)⟩,
   ⟨162, .base 0x46a38393, .ITYPE (1130, r 7, r 7, .ADDI), .ITYPE (1130, r 7, r 7, .ADDI)⟩,
   ⟨166, .compressed 0x4281, .C_LI (0, r 5), .ITYPE (0, r 0, r 5, .ADDI)⟩,
   ⟨168, .base 0x005b0e33, .RTYPE (r 5, r 22, r 28, .ADD), .RTYPE (r 5, r 22, r 28, .ADD)⟩,
   ⟨172, .base 0x000e4e03, .LOAD (0, r 28, r 28, true, 1), .LOAD (0, r 28, r 28, true, 1)⟩,
   ⟨176, .base 0x00538eb3, .RTYPE (r 5, r 7, r 29, .ADD), .RTYPE (r 5, r 7, r 29, .ADD)⟩]

def sites3 : List Site :=
  [⟨180, .base 0x000ece83, .LOAD (0, r 29, r 29, true, 1), .LOAD (0, r 29, r 29, true, 1)⟩,
   ⟨184, .base 0x17de1263, .BTYPE (356, r 29, r 28, .BNE), .BTYPE (356, r 29, r 28, .BNE)⟩,
   ⟨188, .compressed 0x0285, .C_ADDI (1, r 5), .ITYPE (1, r 5, r 5, .ADDI)⟩,
   ⟨190, .compressed 0x4899, .C_LI (6, r 17), .ITYPE (6, r 0, r 17, .ADDI)⟩,
   ⟨192, .base 0xff12e4e3, .BTYPE (-24, r 17, r 5, .BLTU), .BTYPE (-24, r 17, r 5, .BLTU)⟩,
   ⟨196, .base 0x006b4283, .LOAD (6, r 22, r 5, true, 1), .LOAD (6, r 22, r 5, true, 1)⟩,
   ⟨200, .base 0x007b4303, .LOAD (7, r 22, r 6, true, 1), .LOAD (7, r 22, r 6, true, 1)⟩,
   ⟨204, .compressed 0x02a2, .C_SLLI (8, r 5), .SHIFTIOP (8, r 5, r 5, .SLLI)⟩,
   ⟨206, .base 0x0062e2b3, .RTYPE (r 6, r 5, r 5, .OR), .RTYPE (r 6, r 5, r 5, .OR)⟩,
   ⟨210, .base 0x14028563, .BTYPE (330, r 0, r 5, .BEQ), .BTYPE (330, r 0, r 5, .BEQ)⟩,
   ⟨214, .base 0x008b4b83, .LOAD (8, r 22, r 23, true, 1), .LOAD (8, r 22, r 23, true, 1)⟩,
   ⟨218, .base 0x0379b023, .STORE (32, r 23, r 19, 8), .STORE (32, r 23, r 19, 8)⟩,
   ⟨222, .base 0x01098513, .ITYPE (16, r 19, r 10, .ADDI), .ITYPE (16, r 19, r 10, .ADDI)⟩,
   ⟨226, .base 0x009b0593, .ITYPE (9, r 22, r 11, .ADDI), .ITYPE (9, r 22, r 11, .ADDI)⟩,
   ⟨230, .compressed 0x4631, .C_LI (12, r 12), .ITYPE (12, r 0, r 12, .ADDI)⟩,
   ⟨232, .base 0xd78ff0ef, .JAL (-2696, r 1), .JAL (-2696, r 1)⟩,
   ⟨236, .base 0x015b4283, .LOAD (21, r 22, r 5, true, 1), .LOAD (21, r 22, r 5, true, 1)⟩,
   ⟨240, .base 0x016b4303, .LOAD (22, r 22, r 6, true, 1), .LOAD (22, r 22, r 6, true, 1)⟩,
   ⟨244, .compressed 0x02a2, .C_SLLI (8, r 5), .SHIFTIOP (8, r 5, r 5, .SLLI)⟩,
   ⟨246, .base 0x0062ec33, .RTYPE (r 6, r 5, r 24, .OR), .RTYPE (r 6, r 5, r 24, .OR)⟩]

def sites4 : List Site :=
  [⟨250, .base 0xfd9a8293, .ITYPE (-39, r 21, r 5, .ADDI), .ITYPE (-39, r 21, r 5, .ADDI)⟩,
   ⟨254, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨256, .base 0x011b8663, .BTYPE (12, r 17, r 23, .BEQ), .BTYPE (12, r 17, r 23, .BEQ)⟩,
   ⟨260, .base 0x03000893, .ITYPE (48, r 0, r 17, .ADDI), .ITYPE (48, r 0, r 17, .ADDI)⟩,
   ⟨264, .base 0x1112ea63, .BTYPE (276, r 17, r 5, .BLTU), .BTYPE (276, r 17, r 5, .BLTU)⟩,
   ⟨268, .base 0x1182e863, .BTYPE (272, r 24, r 5, .BLTU), .BTYPE (272, r 24, r 5, .BLTU)⟩,
   ⟨272, .base 0x1d900893, .ITYPE (473, r 0, r 17, .ADDI), .ITYPE (473, r 0, r 17, .ADDI)⟩,
   ⟨276, .base 0x1188e463, .BTYPE (264, r 24, r 17, .BLTU), .BTYPE (264, r 24, r 17, .BLTU)⟩,
   ⟨280, .base 0x027c0293, .ITYPE (39, r 24, r 5, .ADDI), .ITYPE (39, r 24, r 5, .ADDI)⟩,
   ⟨284, .base 0x21098313, .ITYPE (528, r 19, r 6, .ADDI), .ITYPE (528, r 19, r 6, .ADDI)⟩,
   ⟨288, .base 0x00533823, .STORE (16, r 5, r 6, 8), .STORE (16, r 5, r 6, 8)⟩,
   ⟨292, .base 0x21800893, .ITYPE (536, r 0, r 17, .ADDI), .ITYPE (536, r 0, r 17, .ADDI)⟩,
   ⟨296, .base 0x01133023, .STORE (0, r 17, r 6, 8), .STORE (0, r 17, r 6, 8)⟩,
   ⟨300, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨302, .base 0x01133423, .STORE (8, r 17, r 6, 8), .STORE (8, r 17, r 6, 8)⟩,
   ⟨306, .base 0x22898513, .ITYPE (552, r 19, r 10, .ADDI), .ITYPE (552, r 19, r 10, .ADDI)⟩,
   ⟨310, .compressed 0x85ce, .C_MV (r 11, r 19), .RTYPE (r 19, r 0, r 11, .ADD)⟩,
   ⟨312, .compressed 0x4641, .C_LI (16, r 12), .ITYPE (16, r 0, r 12, .ADDI)⟩,
   ⟨314, .base 0xd26ff0ef, .JAL (-2778, r 1), .JAL (-2778, r 1)⟩,
   ⟨318, .compressed 0x85da, .C_MV (r 11, r 22), .RTYPE (r 22, r 0, r 11, .ADD)⟩]

def sites5 : List Site :=
  [⟨320, .base 0x017c0613, .ITYPE (23, r 24, r 12, .ADDI), .ITYPE (23, r 24, r 12, .ADDI)⟩,
   ⟨324, .base 0xd1cff0ef, .JAL (-2788, r 1), .JAL (-2788, r 1)⟩,
   ⟨328, .base 0x0c898313, .ITYPE (200, r 19, r 6, .ADDI), .ITYPE (200, r 19, r 6, .ADDI)⟩,
   ⟨332, .base 0x00033823, .STORE (16, r 0, r 6, 8), .STORE (16, r 0, r 6, 8)⟩,
   ⟨336, .base 0x14400893, .ITYPE (324, r 0, r 17, .ADDI), .ITYPE (324, r 0, r 17, .ADDI)⟩,
   ⟨340, .base 0x01133023, .STORE (0, r 17, r 6, 8), .STORE (0, r 17, r 6, 8)⟩,
   ⟨344, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨346, .base 0x01133423, .STORE (8, r 17, r 6, 8), .STORE (8, r 17, r 6, 8)⟩,
   ⟨350, .compressed 0x0b5d, .C_ADDI (23, r 22), .ITYPE (23, r 22, r 22, .ADDI)⟩,
   ⟨352, .base 0x000b9e63, .BTYPE (28, r 0, r 23, .BNE), .BTYPE (28, r 0, r 23, .BNE)⟩,
   ⟨356, .base 0x02000893, .ITYPE (32, r 0, r 17, .ADDI), .ITYPE (32, r 0, r 17, .ADDI)⟩,
   ⟨360, .base 0x0b1c1a63, .BTYPE (180, r 17, r 24, .BNE), .BTYPE (180, r 17, r 24, .BNE)⟩,
   ⟨364, .base 0x02898513, .ITYPE (40, r 19, r 10, .ADDI), .ITYPE (40, r 19, r 10, .ADDI)⟩,
   ⟨368, .compressed 0x85da, .C_MV (r 11, r 22), .RTYPE (r 22, r 0, r 11, .ADD)⟩,
   ⟨370, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨374, .base 0xceaff0ef, .JAL (-2838, r 1), .JAL (-2838, r 1)⟩,
   ⟨378, .compressed 0xa879, .C_J (79), .JAL (158, r 0)⟩,
   ⟨380, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨382, .base 0x031b9363, .BTYPE (38, r 17, r 23, .BNE), .BTYPE (38, r 17, r 23, .BNE)⟩,
   ⟨386, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩]

def sites6 : List Site :=
  [⟨388, .base 0x091c1c63, .BTYPE (152, r 17, r 24, .BNE), .BTYPE (152, r 17, r 24, .BNE)⟩,
   ⟨392, .base 0x04898513, .ITYPE (72, r 19, r 10, .ADDI), .ITYPE (72, r 19, r 10, .ADDI)⟩,
   ⟨396, .compressed 0x85da, .C_MV (r 11, r 22), .RTYPE (r 22, r 0, r 11, .ADD)⟩,
   ⟨398, .compressed 0x4641, .C_LI (16, r 12), .ITYPE (16, r 0, r 12, .ADDI)⟩,
   ⟨400, .base 0xcd0ff0ef, .JAL (-2864, r 1), .JAL (-2864, r 1)⟩,
   ⟨404, .base 0x010b0513, .ITYPE (16, r 22, r 10, .ADDI), .ITYPE (16, r 22, r 10, .ADDI)⟩,
   ⟨408, .compressed 0x45a1, .C_LI (8, r 11), .ITYPE (8, r 0, r 11, .ADDI)⟩,
   ⟨410, .base 0xd66ff0ef, .JAL (-2714, r 1), .JAL (-2714, r 1)⟩,
   ⟨414, .base 0x04a9bc23, .STORE (88, r 10, r 19, 8), .STORE (88, r 10, r 19, 8)⟩,
   ⟨418, .compressed 0xa89d, .C_J (59), .JAL (118, r 0)⟩,
   ⟨420, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨422, .base 0x071b9b63, .BTYPE (118, r 17, r 23, .BNE), .BTYPE (118, r 17, r 23, .BNE)⟩,
   ⟨426, .base 0x08300893, .ITYPE (131, r 0, r 17, .ADDI), .ITYPE (131, r 0, r 17, .ADDI)⟩,
   ⟨430, .base 0x071c6763, .BTYPE (110, r 17, r 24, .BLTU), .BTYPE (110, r 17, r 24, .BLTU)⟩,
   ⟨434, .base 0x020b4283, .LOAD (32, r 22, r 5, true, 1), .LOAD (32, r 22, r 5, true, 1)⟩,
   ⟨438, .base 0x04000893, .ITYPE (64, r 0, r 17, .ADDI), .ITYPE (64, r 0, r 17, .ADDI)⟩,
   ⟨442, .base 0x07129163, .BTYPE (98, r 17, r 5, .BNE), .BTYPE (98, r 17, r 5, .BNE)⟩,
   ⟨446, .base 0x021b4283, .LOAD (33, r 22, r 5, true, 1), .LOAD (33, r 22, r 5, true, 1)⟩,
   ⟨450, .base 0x02100893, .ITYPE (33, r 0, r 17, .ADDI), .ITYPE (33, r 0, r 17, .ADDI)⟩,
   ⟨454, .base 0x05129b63, .BTYPE (86, r 17, r 5, .BNE), .BTYPE (86, r 17, r 5, .BNE)⟩]

def sites7 : List Site :=
  [⟨458, .base 0xf7dc0293, .ITYPE (-131, r 24, r 5, .ADDI), .ITYPE (-131, r 24, r 5, .ADDI)⟩,
   ⟨462, .base 0x12c00893, .ITYPE (300, r 0, r 17, .ADDI), .ITYPE (300, r 0, r 17, .ADDI)⟩,
   ⟨466, .base 0x0458e563, .BTYPE (74, r 5, r 17, .BLTU), .BTYPE (74, r 5, r 17, .BLTU)⟩,
   ⟨470, .base 0x0c59bc23, .STORE (216, r 5, r 19, 8), .STORE (216, r 5, r 19, 8)⟩,
   ⟨474, .base 0x02898513, .ITYPE (40, r 19, r 10, .ADDI), .ITYPE (40, r 19, r 10, .ADDI)⟩,
   ⟨478, .compressed 0x85da, .C_MV (r 11, r 22), .RTYPE (r 22, r 0, r 11, .ADD)⟩,
   ⟨480, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨484, .base 0xc7cff0ef, .JAL (-2948, r 1), .JAL (-2948, r 1)⟩,
   ⟨488, .base 0x06098513, .ITYPE (96, r 19, r 10, .ADDI), .ITYPE (96, r 19, r 10, .ADDI)⟩,
   ⟨492, .base 0x022b0593, .ITYPE (34, r 22, r 11, .ADDI), .ITYPE (34, r 22, r 11, .ADDI)⟩,
   ⟨496, .base 0x04000613, .ITYPE (64, r 0, r 12, .ADDI), .ITYPE (64, r 0, r 12, .ADDI)⟩,
   ⟨500, .base 0xc6cff0ef, .JAL (-2964, r 1), .JAL (-2964, r 1)⟩,
   ⟨504, .base 0x0a098513, .ITYPE (160, r 19, r 10, .ADDI), .ITYPE (160, r 19, r 10, .ADDI)⟩,
   ⟨508, .base 0x062b0593, .ITYPE (98, r 22, r 11, .ADDI), .ITYPE (98, r 22, r 11, .ADDI)⟩,
   ⟨512, .base 0x02100613, .ITYPE (33, r 0, r 12, .ADDI), .ITYPE (33, r 0, r 12, .ADDI)⟩,
   ⟨516, .base 0xc5cff0ef, .JAL (-2980, r 1), .JAL (-2980, r 1)⟩,
   ⟨520, .base 0x0e098513, .ITYPE (224, r 19, r 10, .ADDI), .ITYPE (224, r 19, r 10, .ADDI)⟩,
   ⟨524, .base 0x083b0593, .ITYPE (131, r 22, r 11, .ADDI), .ITYPE (131, r 22, r 11, .ADDI)⟩,
   ⟨528, .base 0x0d89b603, .LOAD (216, r 19, r 12, false, 8), .LOAD (216, r 19, r 12, false, 8)⟩,
   ⟨532, .base 0xc4cff0ef, .JAL (-2996, r 1), .JAL (-2996, r 1)⟩]

def sites8 : List Site :=
  [⟨536, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨538, .compressed 0xa011, .C_J (2), .JAL (4, r 0)⟩,
   ⟨540, .compressed 0x4519, .C_LI (6, r 10), .ITYPE (6, r 0, r 10, .ADDI)⟩,
   ⟨542, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨544, .compressed 0x6422, .C_LDSP (1, r 8), .LOAD (8, r 2, r 8, false, 8)⟩,
   ⟨546, .compressed 0x64c2, .C_LDSP (2, r 9), .LOAD (16, r 2, r 9, false, 8)⟩,
   ⟨548, .compressed 0x6962, .C_LDSP (3, r 18), .LOAD (24, r 2, r 18, false, 8)⟩,
   ⟨550, .compressed 0x7982, .C_LDSP (4, r 19), .LOAD (32, r 2, r 19, false, 8)⟩,
   ⟨552, .compressed 0x7a22, .C_LDSP (5, r 20), .LOAD (40, r 2, r 20, false, 8)⟩,
   ⟨554, .compressed 0x7ac2, .C_LDSP (6, r 21), .LOAD (48, r 2, r 21, false, 8)⟩,
   ⟨556, .compressed 0x7b62, .C_LDSP (7, r 22), .LOAD (56, r 2, r 22, false, 8)⟩,
   ⟨558, .compressed 0x6b86, .C_LDSP (8, r 23), .LOAD (64, r 2, r 23, false, 8)⟩,
   ⟨560, .compressed 0x6c26, .C_LDSP (9, r 24), .LOAD (72, r 2, r 24, false, 8)⟩,
   ⟨562, .compressed 0x6cc6, .C_LDSP (10, r 25), .LOAD (80, r 2, r 25, false, 8)⟩,
   ⟨564, .compressed 0x6d66, .C_LDSP (11, r 26), .LOAD (88, r 2, r 26, false, 8)⟩,
   ⟨566, .compressed 0x7d86, .C_LDSP (12, r 27), .LOAD (96, r 2, r 27, false, 8)⟩,
   ⟨568, .base 0x48010113, .ITYPE (1152, r 2, r 2, .ADDI), .ITYPE (1152, r 2, r 2, .ADDI)⟩,
   ⟨572, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def sites (linked : LinkedImage) : List Site :=
  sites0 ++
  sites1 ++
  sites2 linked ++
  sites3 ++
  sites4 ++
  sites5 ++
  sites6 ++
  sites7 ++
  sites8
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem sites_match_image (linked : LinkedImage) :
    ((sites linked).map (·.offset), (sites linked).map (·.encoding)) =
      (starts, encodings linked) := by
  cases linked <;> decide +kernel

end Discv5.PacketDecode.RISCV64
