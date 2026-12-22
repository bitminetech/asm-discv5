import Models.Discv5NodeFindRISCV64

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.LogDistance.RISCV64 (Encoding Site encodingAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

inductive LinkedImage where
  | runner
  | node
  deriving DecidableEq

def linkedAddress : LinkedImage → BitVec 64
  | .runner => 0x45ff0
  | .node => 0x41db0

def protocolOffset : Nat := 536
def protocolBytes : List (BitVec 8) := [0x64, 0x69, 0x73, 0x63, 0x76, 0x35]

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

def edge388 : LinkedImage → Site
  | .runner => ⟨388, .base 0x5fc040ef, .JAL (17916, r 1), .JAL (17916, r 1)⟩
  | .node => ⟨388, .base 0x29d040ef, .JAL (19100, r 1), .JAL (19100, r 1)⟩

def edge470 : LinkedImage → Site
  | .runner => ⟨470, .base 0x66a040ef, .JAL (18026, r 1), .JAL (18026, r 1)⟩
  | .node => ⟨470, .base 0x30b040ef, .JAL (19210, r 1), .JAL (19210, r 1)⟩

def sites0 : List Site :=
  [⟨0, .compressed 0x72fd, .C_LUI (-1, r 5), .UTYPE (-1, r 5, .LUI)⟩,
   ⟨2, .base 0x66028293, .ITYPE (1632, r 5, r 5, .ADDI), .ITYPE (1632, r 5, r 5, .ADDI)⟩,
   ⟨6, .compressed 0x9116, .C_ADD (r 2, r 5), .RTYPE (r 5, r 2, r 2, .ADD)⟩,
   ⟨8, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨10, .compressed 0xe422, .C_SDSP (1, r 8), .STORE (8, r 8, r 2, 8)⟩,
   ⟨12, .compressed 0xe826, .C_SDSP (2, r 9), .STORE (16, r 9, r 2, 8)⟩,
   ⟨14, .compressed 0xec4a, .C_SDSP (3, r 18), .STORE (24, r 18, r 2, 8)⟩,
   ⟨16, .compressed 0xf04e, .C_SDSP (4, r 19), .STORE (32, r 19, r 2, 8)⟩,
   ⟨18, .compressed 0xf452, .C_SDSP (5, r 20), .STORE (40, r 20, r 2, 8)⟩,
   ⟨20, .compressed 0xf856, .C_SDSP (6, r 21), .STORE (48, r 21, r 2, 8)⟩,
   ⟨22, .compressed 0xfc5a, .C_SDSP (7, r 22), .STORE (56, r 22, r 2, 8)⟩,
   ⟨24, .compressed 0xe0de, .C_SDSP (8, r 23), .STORE (64, r 23, r 2, 8)⟩,
   ⟨26, .compressed 0xe4e2, .C_SDSP (9, r 24), .STORE (72, r 24, r 2, 8)⟩,
   ⟨28, .compressed 0xe8e6, .C_SDSP (10, r 25), .STORE (80, r 25, r 2, 8)⟩,
   ⟨30, .compressed 0xecea, .C_SDSP (11, r 26), .STORE (88, r 26, r 2, 8)⟩,
   ⟨32, .compressed 0xf0ee, .C_SDSP (12, r 27), .STORE (96, r 27, r 2, 8)⟩,
   ⟨34, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨36, .compressed 0x892e, .C_MV (r 18, r 11), .RTYPE (r 11, r 0, r 18, .ADD)⟩,
   ⟨38, .compressed 0x89b2, .C_MV (r 19, r 12), .RTYPE (r 12, r 0, r 19, .ADD)⟩,
   ⟨40, .compressed 0x8a36, .C_MV (r 20, r 13), .RTYPE (r 13, r 0, r 20, .ADD)⟩,
   ⟨42, .compressed 0x8aba, .C_MV (r 21, r 14), .RTYPE (r 14, r 0, r 21, .ADD)⟩,
   ⟨44, .base 0x0204bb03, .LOAD (32, r 9, r 22, false, 8), .LOAD (32, r 9, r 22, false, 8)⟩]

def sites1 : List Site :=
  [⟨48, .base 0x02000293, .ITYPE (32, r 0, r 5, .ADDI), .ITYPE (32, r 0, r 5, .ADDI)⟩,
   ⟨52, .base 0x020b0163, .BTYPE (34, r 0, r 22, .BEQ), .BTYPE (34, r 0, r 22, .BEQ)⟩,
   ⟨56, .compressed 0x42e1, .C_LI (24, r 5), .ITYPE (24, r 0, r 5, .ADDI)⟩,
   ⟨58, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨60, .base 0x011b0d63, .BTYPE (26, r 17, r 22, .BEQ), .BTYPE (26, r 17, r 22, .BEQ)⟩,
   ⟨64, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨66, .base 0x1b1b1763, .BTYPE (430, r 17, r 22, .BNE), .BTYPE (430, r 17, r 22, .BNE)⟩,
   ⟨70, .base 0x0d84b283, .LOAD (216, r 9, r 5, false, 8), .LOAD (216, r 9, r 5, false, 8)⟩,
   ⟨74, .base 0x12c00893, .ITYPE (300, r 0, r 17, .ADDI), .ITYPE (300, r 0, r 17, .ADDI)⟩,
   ⟨78, .base 0x1a58e163, .BTYPE (418, r 5, r 17, .BLTU), .BTYPE (418, r 5, r 17, .BLTU)⟩,
   ⟨82, .base 0x08328293, .ITYPE (131, r 5, r 5, .ADDI), .ITYPE (131, r 5, r 5, .ADDI)⟩,
   ⟨86, .base 0x02728b93, .ITYPE (39, r 5, r 23, .ADDI), .ITYPE (39, r 5, r 23, .ADDI)⟩,
   ⟨90, .compressed 0x8c5e, .C_MV (r 24, r 23), .RTYPE (r 23, r 0, r 24, .ADD)⟩,
   ⟨92, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨94, .base 0x011b0663, .BTYPE (12, r 17, r 22, .BEQ), .BTYPE (12, r 17, r 22, .BEQ)⟩,
   ⟨98, .base 0x010a3283, .LOAD (16, r 20, r 5, false, 8), .LOAD (16, r 20, r 5, false, 8)⟩,
   ⟨102, .compressed 0x02c1, .C_ADDI (16, r 5), .ITYPE (16, r 5, r 5, .ADDI)⟩,
   ⟨104, .compressed 0x9c16, .C_ADD (r 24, r 5), .RTYPE (r 5, r 24, r 24, .ADD)⟩,
   ⟨106, .base 0x50000893, .ITYPE (1280, r 0, r 17, .ADDI), .ITYPE (1280, r 0, r 17, .ADDI)⟩,
   ⟨110, .base 0x1988e163, .BTYPE (386, r 24, r 17, .BLTU), .BTYPE (386, r 24, r 17, .BLTU)⟩,
   ⟨114, .compressed 0x4505, .C_LI (1, r 10), .ITYPE (1, r 0, r 10, .ADDI)⟩,
   ⟨116, .base 0x000ab283, .LOAD (0, r 21, r 5, false, 8), .LOAD (0, r 21, r 5, false, 8)⟩]

def sites2 : List Site :=
  [⟨120, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨122, .base 0x1712ec63, .BTYPE (376, r 17, r 5, .BLTU), .BTYPE (376, r 17, r 5, .BLTU)⟩,
   ⟨126, .compressed 0x12a1, .C_ADDI (-24, r 5), .ITYPE (-24, r 5, r 5, .ADDI)⟩,
   ⟨128, .base 0x1782e963, .BTYPE (370, r 24, r 5, .BLTU), .BTYPE (370, r 24, r 5, .BLTU)⟩,
   ⟨132, .base 0x22848513, .ITYPE (552, r 9, r 10, .ADDI), .ITYPE (552, r 9, r 10, .ADDI)⟩,
   ⟨136, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨138, .compressed 0x4641, .C_LI (16, r 12), .ITYPE (16, r 0, r 12, .ADDI)⟩,
   ⟨140, .base 0xae4ff0ef, .JAL (-3356, r 1), .JAL (-3356, r 1)⟩,
   ⟨144, .base 0x00000597, .UTYPE (0, r 11, .AUIPC), .UTYPE (0, r 11, .AUIPC)⟩,
   ⟨148, .base 0x18858593, .ITYPE (392, r 11, r 11, .ADDI), .ITYPE (392, r 11, r 11, .ADDI)⟩,
   ⟨152, .compressed 0x4619, .C_LI (6, r 12), .ITYPE (6, r 0, r 12, .ADDI)⟩,
   ⟨154, .base 0xad6ff0ef, .JAL (-3370, r 1), .JAL (-3370, r 1)⟩,
   ⟨158, .base 0x00050023, .STORE (0, r 0, r 10, 1), .STORE (0, r 0, r 10, 1)⟩,
   ⟨162, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨164, .base 0x005500a3, .STORE (1, r 5, r 10, 1), .STORE (1, r 5, r 10, 1)⟩,
   ⟨168, .base 0x01650123, .STORE (2, r 22, r 10, 1), .STORE (2, r 22, r 10, 1)⟩,
   ⟨172, .compressed 0x050d, .C_ADDI (3, r 10), .ITYPE (3, r 10, r 10, .ADDI)⟩,
   ⟨174, .base 0x01048593, .ITYPE (16, r 9, r 11, .ADDI), .ITYPE (16, r 9, r 11, .ADDI)⟩,
   ⟨178, .compressed 0x4631, .C_LI (12, r 12), .ITYPE (12, r 0, r 12, .ADDI)⟩,
   ⟨180, .base 0xabcff0ef, .JAL (-3396, r 1), .JAL (-3396, r 1)⟩,
   ⟨184, .base 0xfd9b8293, .ITYPE (-39, r 23, r 5, .ADDI), .ITYPE (-39, r 23, r 5, .ADDI)⟩,
   ⟨188, .base 0x0082d313, .SHIFTIOP (8, r 5, r 6, .SRLI), .SHIFTIOP (8, r 5, r 6, .SRLI)⟩]

def sites3 : List Site :=
  [⟨192, .base 0x00650023, .STORE (0, r 6, r 10, 1), .STORE (0, r 6, r 10, 1)⟩,
   ⟨196, .base 0x005500a3, .STORE (1, r 5, r 10, 1), .STORE (1, r 5, r 10, 1)⟩,
   ⟨200, .compressed 0x0509, .C_ADDI (2, r 10), .ITYPE (2, r 10, r 10, .ADDI)⟩,
   ⟨202, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨204, .base 0x051b0863, .BTYPE (80, r 17, r 22, .BEQ), .BTYPE (80, r 17, r 22, .BEQ)⟩,
   ⟨208, .base 0x02848593, .ITYPE (40, r 9, r 11, .ADDI), .ITYPE (40, r 9, r 11, .ADDI)⟩,
   ⟨212, .base 0x02000613, .ITYPE (32, r 0, r 12, .ADDI), .ITYPE (32, r 0, r 12, .ADDI)⟩,
   ⟨216, .base 0xa98ff0ef, .JAL (-3432, r 1), .JAL (-3432, r 1)⟩,
   ⟨220, .compressed 0x4889, .C_LI (2, r 17), .ITYPE (2, r 0, r 17, .ADDI)⟩,
   ⟨222, .base 0x051b1863, .BTYPE (80, r 17, r 22, .BNE), .BTYPE (80, r 17, r 22, .BNE)⟩,
   ⟨226, .base 0x04000293, .ITYPE (64, r 0, r 5, .ADDI), .ITYPE (64, r 0, r 5, .ADDI)⟩,
   ⟨230, .base 0x00550023, .STORE (0, r 5, r 10, 1), .STORE (0, r 5, r 10, 1)⟩,
   ⟨234, .base 0x02100293, .ITYPE (33, r 0, r 5, .ADDI), .ITYPE (33, r 0, r 5, .ADDI)⟩,
   ⟨238, .base 0x005500a3, .STORE (1, r 5, r 10, 1), .STORE (1, r 5, r 10, 1)⟩,
   ⟨242, .compressed 0x0509, .C_ADDI (2, r 10), .ITYPE (2, r 10, r 10, .ADDI)⟩,
   ⟨244, .base 0x06048593, .ITYPE (96, r 9, r 11, .ADDI), .ITYPE (96, r 9, r 11, .ADDI)⟩,
   ⟨248, .base 0x04000613, .ITYPE (64, r 0, r 12, .ADDI), .ITYPE (64, r 0, r 12, .ADDI)⟩,
   ⟨252, .base 0xa74ff0ef, .JAL (-3468, r 1), .JAL (-3468, r 1)⟩,
   ⟨256, .base 0x0a048593, .ITYPE (160, r 9, r 11, .ADDI), .ITYPE (160, r 9, r 11, .ADDI)⟩,
   ⟨260, .base 0x02100613, .ITYPE (33, r 0, r 12, .ADDI), .ITYPE (33, r 0, r 12, .ADDI)⟩,
   ⟨264, .base 0xa68ff0ef, .JAL (-3480, r 1), .JAL (-3480, r 1)⟩,
   ⟨268, .compressed 0x68ec, .C_LD (26, c 1, c 3), .LOAD (208, r 9, r 11, false, 8)⟩]

def sites4 : List Site :=
  [⟨270, .compressed 0x95a6, .C_ADD (r 11, r 9), .RTYPE (r 9, r 11, r 11, .ADD)⟩,
   ⟨272, .base 0x0c858593, .ITYPE (200, r 11, r 11, .ADDI), .ITYPE (200, r 11, r 11, .ADDI)⟩,
   ⟨276, .compressed 0x6cf0, .C_LD (27, c 1, c 4), .LOAD (216, r 9, r 12, false, 8)⟩,
   ⟨278, .base 0xa5aff0ef, .JAL (-3494, r 1), .JAL (-3494, r 1)⟩,
   ⟨282, .compressed 0xa811, .C_J (10), .JAL (20, r 0)⟩,
   ⟨284, .base 0x04848593, .ITYPE (72, r 9, r 11, .ADDI), .ITYPE (72, r 9, r 11, .ADDI)⟩,
   ⟨288, .compressed 0x4641, .C_LI (16, r 12), .ITYPE (16, r 0, r 12, .ADDI)⟩,
   ⟨290, .base 0xa4eff0ef, .JAL (-3506, r 1), .JAL (-3506, r 1)⟩,
   ⟨294, .compressed 0x6cac, .C_LD (11, c 1, c 3), .LOAD (88, r 9, r 11, false, 8)⟩,
   ⟨296, .compressed 0x4621, .C_LI (8, r 12), .ITYPE (8, r 0, r 12, .ADDI)⟩,
   ⟨298, .base 0xb06ff0ef, .JAL (-3322, r 1), .JAL (-3322, r 1)⟩,
   ⟨302, .base 0x2374b023, .STORE (544, r 23, r 9, 8), .STORE (544, r 23, r 9, 8)⟩,
   ⟨306, .base 0x21800293, .ITYPE (536, r 0, r 5, .ADDI), .ITYPE (536, r 0, r 5, .ADDI)⟩,
   ⟨310, .base 0x2054b823, .STORE (528, r 5, r 9, 8), .STORE (528, r 5, r 9, 8)⟩,
   ⟨314, .compressed 0x42e1, .C_LI (24, r 5), .ITYPE (24, r 0, r 5, .ADDI)⟩,
   ⟨316, .base 0x2054bc23, .STORE (536, r 5, r 9, 8), .STORE (536, r 5, r 9, 8)⟩,
   ⟨320, .base 0xff0b8293, .ITYPE (-16, r 23, r 5, .ADDI), .ITYPE (-16, r 23, r 5, .ADDI)⟩,
   ⟨324, .base 0x07010313, .ITYPE (112, r 2, r 6, .ADDI), .ITYPE (112, r 2, r 6, .ADDI)⟩,
   ⟨328, .base 0x00533823, .STORE (16, r 5, r 6, 8), .STORE (16, r 5, r 6, 8)⟩,
   ⟨332, .base 0x20800893, .ITYPE (520, r 0, r 17, .ADDI), .ITYPE (520, r 0, r 17, .ADDI)⟩,
   ⟨336, .base 0x01133023, .STORE (0, r 17, r 6, 8), .STORE (0, r 17, r 6, 8)⟩,
   ⟨340, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩]

def sites5 (linked : LinkedImage) : List Site :=
  [⟨342, .base 0x01133423, .STORE (8, r 17, r 6, 8), .STORE (8, r 17, r 6, 8)⟩,
   ⟨346, .base 0x27810313, .ITYPE (632, r 2, r 6, .ADDI), .ITYPE (632, r 2, r 6, .ADDI)⟩,
   ⟨350, .base 0x00033823, .STORE (16, r 0, r 6, 8), .STORE (16, r 0, r 6, 8)⟩,
   ⟨354, .base 0x20800893, .ITYPE (520, r 0, r 17, .ADDI), .ITYPE (520, r 0, r 17, .ADDI)⟩,
   ⟨358, .base 0x01133023, .STORE (0, r 17, r 6, 8), .STORE (0, r 17, r 6, 8)⟩,
   ⟨362, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨364, .base 0x01133423, .STORE (8, r 17, r 6, 8), .STORE (8, r 17, r 6, 8)⟩,
   ⟨368, .compressed 0x0128, .C_ADDI4SPN (c 2, 34), .ITYPE (136, r 2, r 10, .ADDI)⟩,
   ⟨370, .base 0x23848593, .ITYPE (568, r 9, r 11, .ADDI), .ITYPE (568, r 9, r 11, .ADDI)⟩,
   ⟨374, .compressed 0x8616, .C_MV (r 12, r 5), .RTYPE (r 5, r 0, r 12, .ADD)⟩,
   ⟨376, .base 0x9f8ff0ef, .JAL (-3592, r 1), .JAL (-3592, r 1)⟩,
   ⟨380, .compressed 0x854a, .C_MV (r 10, r 18), .RTYPE (r 18, r 0, r 10, .ADD)⟩,
   ⟨382, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨384, .compressed 0x1890, .C_ADDI4SPN (c 4, 28), .ITYPE (112, r 2, r 12, .ADDI)⟩,
   ⟨386, .compressed 0x1cb4, .C_ADDI4SPN (c 5, 158), .ITYPE (632, r 2, r 13, .ADDI)⟩,
   edge388 linked,
   ⟨392, .compressed 0x42e1, .C_LI (24, r 5), .ITYPE (24, r 0, r 5, .ADDI)⟩,
   ⟨394, .base 0x005ab423, .STORE (8, r 5, r 21, 8), .STORE (8, r 5, r 21, 8)⟩,
   ⟨398, .base 0x018ab823, .STORE (16, r 24, r 21, 8), .STORE (16, r 24, r 21, 8)⟩,
   ⟨402, .base 0x018a8513, .ITYPE (24, r 21, r 10, .ADDI), .ITYPE (24, r 21, r 10, .ADDI)⟩,
   ⟨406, .compressed 0x85a6, .C_MV (r 11, r 9), .RTYPE (r 9, r 0, r 11, .ADD)⟩,
   ⟨408, .compressed 0x4641, .C_LI (16, r 12), .ITYPE (16, r 0, r 12, .ADDI)⟩]

def sites6 (linked : LinkedImage) : List Site :=
  [⟨410, .base 0x9d6ff0ef, .JAL (-3626, r 1), .JAL (-3626, r 1)⟩,
   ⟨414, .compressed 0x0d0c, .C_ADDI4SPN (c 3, 164), .ITYPE (656, r 2, r 11, .ADDI)⟩,
   ⟨416, .base 0xff0b8613, .ITYPE (-16, r 23, r 12, .ADDI), .ITYPE (-16, r 23, r 12, .ADDI)⟩,
   ⟨420, .base 0x9ccff0ef, .JAL (-3636, r 1), .JAL (-3636, r 1)⟩,
   ⟨424, .compressed 0x8caa, .C_MV (r 25, r 10), .RTYPE (r 10, r 0, r 25, .ADD)⟩,
   ⟨426, .compressed 0x4885, .C_LI (1, r 17), .ITYPE (1, r 0, r 17, .ADDI)⟩,
   ⟨428, .base 0x051b0063, .BTYPE (64, r 17, r 22, .BEQ), .BTYPE (64, r 17, r 22, .BEQ)⟩,
   ⟨432, .base 0x48010313, .ITYPE (1152, r 2, r 6, .ADDI), .ITYPE (1152, r 2, r 6, .ADDI)⟩,
   ⟨436, .base 0x00033823, .STORE (16, r 0, r 6, 8), .STORE (16, r 0, r 6, 8)⟩,
   ⟨440, .base 0x51800893, .ITYPE (1304, r 0, r 17, .ADDI), .ITYPE (1304, r 0, r 17, .ADDI)⟩,
   ⟨444, .base 0x01133023, .STORE (0, r 17, r 6, 8), .STORE (0, r 17, r 6, 8)⟩,
   ⟨448, .compressed 0x48e1, .C_LI (24, r 17), .ITYPE (24, r 0, r 17, .ADDI)⟩,
   ⟨450, .base 0x01133423, .STORE (8, r 17, r 6, 8), .STORE (8, r 17, r 6, 8)⟩,
   ⟨454, .compressed 0x854e, .C_MV (r 10, r 19), .RTYPE (r 19, r 0, r 10, .ADD)⟩,
   ⟨456, .base 0x01048593, .ITYPE (16, r 9, r 11, .ADDI), .ITYPE (16, r 9, r 11, .ADDI)⟩,
   ⟨460, .compressed 0x8652, .C_MV (r 12, r 20), .RTYPE (r 20, r 0, r 12, .ADD)⟩,
   ⟨462, .base 0x21048693, .ITYPE (528, r 9, r 13, .ADDI), .ITYPE (528, r 9, r 13, .ADDI)⟩,
   ⟨466, .base 0x48010713, .ITYPE (1152, r 2, r 14, .ADDI), .ITYPE (1152, r 2, r 14, .ADDI)⟩,
   edge470 linked,
   ⟨474, .compressed 0x8566, .C_MV (r 10, r 25), .RTYPE (r 25, r 0, r 10, .ADD)⟩,
   ⟨476, .base 0x49810593, .ITYPE (1176, r 2, r 11, .ADDI), .ITYPE (1176, r 2, r 11, .ADDI)⟩,
   ⟨480, .base 0x48010293, .ITYPE (1152, r 2, r 5, .ADDI), .ITYPE (1152, r 2, r 5, .ADDI)⟩]

def sites7 : List Site :=
  [⟨484, .base 0x0102b603, .LOAD (16, r 5, r 12, false, 8), .LOAD (16, r 5, r 12, false, 8)⟩,
   ⟨488, .base 0x988ff0ef, .JAL (-3704, r 1), .JAL (-3704, r 1)⟩,
   ⟨492, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨494, .compressed 0xa011, .C_J (2), .JAL (4, r 0)⟩,
   ⟨496, .compressed 0x4519, .C_LI (6, r 10), .ITYPE (6, r 0, r 10, .ADDI)⟩,
   ⟨498, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨500, .compressed 0x6422, .C_LDSP (1, r 8), .LOAD (8, r 2, r 8, false, 8)⟩,
   ⟨502, .compressed 0x64c2, .C_LDSP (2, r 9), .LOAD (16, r 2, r 9, false, 8)⟩,
   ⟨504, .compressed 0x6962, .C_LDSP (3, r 18), .LOAD (24, r 2, r 18, false, 8)⟩,
   ⟨506, .compressed 0x7982, .C_LDSP (4, r 19), .LOAD (32, r 2, r 19, false, 8)⟩,
   ⟨508, .compressed 0x7a22, .C_LDSP (5, r 20), .LOAD (40, r 2, r 20, false, 8)⟩,
   ⟨510, .compressed 0x7ac2, .C_LDSP (6, r 21), .LOAD (48, r 2, r 21, false, 8)⟩,
   ⟨512, .compressed 0x7b62, .C_LDSP (7, r 22), .LOAD (56, r 2, r 22, false, 8)⟩,
   ⟨514, .compressed 0x6b86, .C_LDSP (8, r 23), .LOAD (64, r 2, r 23, false, 8)⟩,
   ⟨516, .compressed 0x6c26, .C_LDSP (9, r 24), .LOAD (72, r 2, r 24, false, 8)⟩,
   ⟨518, .compressed 0x6cc6, .C_LDSP (10, r 25), .LOAD (80, r 2, r 25, false, 8)⟩,
   ⟨520, .compressed 0x6d66, .C_LDSP (11, r 26), .LOAD (88, r 2, r 26, false, 8)⟩,
   ⟨522, .compressed 0x7d86, .C_LDSP (12, r 27), .LOAD (96, r 2, r 27, false, 8)⟩,
   ⟨524, .compressed 0x6285, .C_LUI (1, r 5), .UTYPE (1, r 5, .LUI)⟩,
   ⟨526, .base 0x9a028293, .ITYPE (-1632, r 5, r 5, .ADDI), .ITYPE (-1632, r 5, r 5, .ADDI)⟩,
   ⟨530, .compressed 0x9116, .C_ADD (r 2, r 5), .RTYPE (r 5, r 2, r 2, .ADD)⟩,
   ⟨532, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def sites (linked : LinkedImage) : List Site :=
  sites0 ++ sites1 ++ sites2 ++ sites3 ++ sites4 ++ sites5 linked ++ sites6 linked ++ sites7

def encodings (linked : LinkedImage) : List Encoding :=
  [.compressed 0x72fd, .base 0x66028293, .compressed 0x9116, .compressed 0xe006,
   .compressed 0xe422, .compressed 0xe826, .compressed 0xec4a, .compressed 0xf04e,
   .compressed 0xf452, .compressed 0xf856, .compressed 0xfc5a, .compressed 0xe0de,
   .compressed 0xe4e2, .compressed 0xe8e6, .compressed 0xecea, .compressed 0xf0ee,
   .compressed 0x84aa, .compressed 0x892e, .compressed 0x89b2, .compressed 0x8a36,
   .compressed 0x8aba, .base 0x0204bb03, .base 0x02000293, .base 0x020b0163,
   .compressed 0x42e1, .compressed 0x4885, .base 0x011b0d63, .compressed 0x4889,
   .base 0x1b1b1763, .base 0x0d84b283, .base 0x12c00893, .base 0x1a58e163, .base 0x08328293,
   .base 0x02728b93, .compressed 0x8c5e, .compressed 0x4885, .base 0x011b0663,
   .base 0x010a3283, .compressed 0x02c1, .compressed 0x9c16, .base 0x50000893,
   .base 0x1988e163, .compressed 0x4505, .base 0x000ab283, .compressed 0x48e1,
   .base 0x1712ec63, .compressed 0x12a1, .base 0x1782e963, .base 0x22848513,
   .compressed 0x85a6, .compressed 0x4641, .base 0xae4ff0ef, .base 0x00000597,
   .base 0x18858593, .compressed 0x4619, .base 0xad6ff0ef, .base 0x00050023,
   .compressed 0x4285, .base 0x005500a3, .base 0x01650123, .compressed 0x050d,
   .base 0x01048593, .compressed 0x4631, .base 0xabcff0ef, .base 0xfd9b8293, .base 0x0082d313,
   .base 0x00650023, .base 0x005500a3, .compressed 0x0509, .compressed 0x4885,
   .base 0x051b0863, .base 0x02848593, .base 0x02000613, .base 0xa98ff0ef, .compressed 0x4889,
   .base 0x051b1863, .base 0x04000293, .base 0x00550023, .base 0x02100293, .base 0x005500a3,
   .compressed 0x0509, .base 0x06048593, .base 0x04000613, .base 0xa74ff0ef, .base 0x0a048593,
   .base 0x02100613, .base 0xa68ff0ef, .compressed 0x68ec, .compressed 0x95a6,
   .base 0x0c858593, .compressed 0x6cf0, .base 0xa5aff0ef, .compressed 0xa811,
   .base 0x04848593, .compressed 0x4641, .base 0xa4eff0ef, .compressed 0x6cac,
   .compressed 0x4621, .base 0xb06ff0ef, .base 0x2374b023, .base 0x21800293, .base 0x2054b823,
   .compressed 0x42e1, .base 0x2054bc23, .base 0xff0b8293, .base 0x07010313, .base 0x00533823,
   .base 0x20800893, .base 0x01133023, .compressed 0x48e1, .base 0x01133423, .base 0x27810313,
   .base 0x00033823, .base 0x20800893, .base 0x01133023, .compressed 0x48e1, .base 0x01133423,
   .compressed 0x0128, .base 0x23848593, .compressed 0x8616, .base 0x9f8ff0ef,
   .compressed 0x854a, .compressed 0x85a6, .compressed 0x1890, .compressed 0x1cb4,
   (edge388 linked).encoding, .compressed 0x42e1, .base 0x005ab423, .base 0x018ab823,
   .base 0x018a8513, .compressed 0x85a6, .compressed 0x4641, .base 0x9d6ff0ef,
   .compressed 0x0d0c, .base 0xff0b8613, .base 0x9ccff0ef, .compressed 0x8caa,
   .compressed 0x4885, .base 0x051b0063, .base 0x48010313, .base 0x00033823, .base 0x51800893,
   .base 0x01133023, .compressed 0x48e1, .base 0x01133423, .compressed 0x854e,
   .base 0x01048593, .compressed 0x8652, .base 0x21048693, .base 0x48010713,
   (edge470 linked).encoding, .compressed 0x8566, .base 0x49810593, .base 0x48010293,
   .base 0x0102b603, .base 0x988ff0ef, .compressed 0x4501, .compressed 0xa011,
   .compressed 0x4519, .compressed 0x6082, .compressed 0x6422, .compressed 0x64c2,
   .compressed 0x6962, .compressed 0x7982, .compressed 0x7a22, .compressed 0x7ac2,
   .compressed 0x7b62, .compressed 0x6b86, .compressed 0x6c26, .compressed 0x6cc6,
   .compressed 0x6d66, .compressed 0x7d86, .compressed 0x6285, .base 0x9a028293,
   .compressed 0x9116, .compressed 0x8082]

def image (linked : LinkedImage) : List (BitVec 8) :=
  (encodings linked).flatMap Encoding.bytes

def starts : List Nat :=
  [0, 2, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 48, 52,
   56, 58, 60, 64, 66, 70, 74, 78, 82, 86, 90, 92, 94, 98, 102, 104, 106, 110, 114, 116, 120,
   122, 126, 128, 132, 136, 138, 140, 144, 148, 152, 154, 158, 162, 164, 168, 172, 174, 178,
   180, 184, 188, 192, 196, 200, 202, 204, 208, 212, 216, 220, 222, 226, 230, 234, 238, 242,
   244, 248, 252, 256, 260, 264, 268, 270, 272, 276, 278, 282, 284, 288, 290, 294, 296, 298,
   302, 306, 310, 314, 316, 320, 324, 328, 332, 336, 340, 342, 346, 350, 354, 358, 362, 364,
   368, 370, 374, 376, 380, 382, 384, 386, 388, 392, 394, 398, 402, 406, 408, 410, 414, 416,
   420, 424, 426, 428, 432, 436, 440, 444, 448, 450, 454, 456, 460, 462, 466, 470, 474, 476,
   480, 484, 488, 492, 494, 496, 498, 500, 502, 504, 506, 508, 510, 512, 514, 516, 518, 520,
   522, 524, 526, 530, 532]

def extent : Nat := 534

def callSites : List Nat :=
  [140, 154, 180, 216, 252, 264, 278, 290, 298, 376, 388, 410, 420, 470, 488]

def callDestination (linked : LinkedImage) (offset : Nat) : BitVec 64 :=
  match offset with
  | 388 => match linked with | .runner => 0x4a770 | .node => 0x469d0
  | 470 => match linked with | .runner => 0x4a830 | .node => 0x46a90
  | 298 => linkedAddress linked - 0xbd0
  | _ => linkedAddress linked - 0xc90

def expand : instruction → Option ExecutionResult
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | i => Discv5.NodeFind.RISCV64.expand i

def execute (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => Discv5.NodeFind.RISCV64.executeScalar scalar
  | _ => Discv5.NodeFind.RISCV64.executeScalar i

end Discv5.PacketEncode.RISCV64
