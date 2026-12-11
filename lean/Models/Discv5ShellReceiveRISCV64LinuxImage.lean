import Models.Discv5ShellNowLinuxRISCV64

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Site)

abbrev r : BitVec 5 → regidx := .Regidx
abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Linked bytes, after the archive call relocations are resolved by relaxation. -/
def image : List UInt8 :=
  [
   0x15, 0x71, 0x06, 0xe0, 0x26, 0xe4, 0x4a, 0xe8, 0x4e, 0xec, 0x52, 0xf0, 0x56, 0xf4, 0x5a, 0xf8,
   0xaa, 0x84, 0x2e, 0x89, 0xb2, 0x89, 0xef, 0xf0, 0xbf, 0xda, 0x83, 0x32, 0x09, 0x00, 0x33, 0x83,
   0xa2, 0x40, 0x63, 0x63, 0x55, 0x00, 0x01, 0x43, 0x9a, 0x8a, 0x93, 0x03, 0x80, 0x3e, 0x33, 0x5e,
   0x73, 0x02, 0xb3, 0x7e, 0x73, 0x02, 0xb7, 0x43, 0x0f, 0x00, 0x93, 0x83, 0x03, 0x24, 0xb3, 0x8e,
   0x7e, 0x02, 0xf2, 0xe9, 0xf6, 0xed, 0x90, 0x09, 0x83, 0xb2, 0x04, 0x00, 0x96, 0xc5, 0x85, 0x42,
   0x96, 0xc7, 0xa8, 0x01, 0x85, 0x45, 0x81, 0x46, 0x21, 0x47, 0x93, 0x08, 0x90, 0x04, 0x73, 0x00,
   0x00, 0x00, 0xfd, 0x7f, 0x85, 0x0f, 0x63, 0x72, 0xf5, 0x09, 0x01, 0x4a, 0x01, 0xed, 0x63, 0x80,
   0x0a, 0x08, 0xef, 0xf0, 0xff, 0xd4, 0x83, 0x32, 0x09, 0x00, 0x63, 0x7a, 0x55, 0x06, 0x81, 0x4a,
   0x01, 0x46, 0xd9, 0xb7, 0x93, 0x02, 0x00, 0x08, 0x96, 0xc1, 0x88, 0x60, 0x93, 0x85, 0x89, 0x03,
   0x13, 0x06, 0x00, 0x50, 0x93, 0x06, 0x00, 0x04, 0x98, 0x00, 0x9c, 0x01, 0x93, 0x08, 0xf0, 0x0c,
   0x73, 0x00, 0x00, 0x00, 0xfd, 0x7f, 0x85, 0x0f, 0x63, 0x71, 0xf5, 0x05, 0xaa, 0x8a, 0x88, 0x00,
   0x93, 0x85, 0x09, 0x01, 0xef, 0xf0, 0xdf, 0xc7, 0x13, 0x0a, 0x10, 0x06, 0x0d, 0xc9, 0x23, 0xb8,
   0x59, 0x03, 0x93, 0x82, 0xfa, 0x03, 0x93, 0xf2, 0x82, 0xff, 0x23, 0xb0, 0x59, 0x00, 0x05, 0x43,
   0x23, 0xb4, 0x69, 0x00, 0x13, 0x83, 0x89, 0x03, 0x56, 0x93, 0xb3, 0x83, 0x59, 0x00, 0x63, 0x70,
   0x73, 0x02, 0x23, 0x00, 0x03, 0x00, 0x05, 0x03, 0xdd, 0xbf, 0x33, 0x0a, 0xa0, 0x40, 0xe1, 0x42,
   0x23, 0xb0, 0x59, 0x00, 0xa1, 0x42, 0x23, 0xb4, 0x59, 0x00, 0x23, 0xb8, 0x49, 0x01, 0x01, 0x45,
   0x82, 0x60, 0xa2, 0x64, 0x42, 0x69, 0xe2, 0x69, 0x02, 0x7a, 0xa2, 0x7a, 0x42, 0x7b, 0x2d, 0x61,
   0x82, 0x80]

def imageBytes : List (BitVec 8) := image.map UInt8.toBitVec

/-- All integer and compressed instruction boundaries through the return. -/
def sites : List Site :=
  [
   ⟨0, .compressed 0x7115, .C_ADDI16SP (-14), .ITYPE ((-224), r 2, r 2, .ADDI)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0, r 1), .STORE (0, r 1, r 2, 8)⟩,
   ⟨4, .compressed 0xe426, .C_SDSP (1, r 9), .STORE (8, r 9, r 2, 8)⟩,
   ⟨6, .compressed 0xe84a, .C_SDSP (2, r 18), .STORE (16, r 18, r 2, 8)⟩,
   ⟨8, .compressed 0xec4e, .C_SDSP (3, r 19), .STORE (24, r 19, r 2, 8)⟩,
   ⟨10, .compressed 0xf052, .C_SDSP (4, r 20), .STORE (32, r 20, r 2, 8)⟩,
   ⟨12, .compressed 0xf456, .C_SDSP (5, r 21), .STORE (40, r 21, r 2, 8)⟩,
   ⟨14, .compressed 0xf85a, .C_SDSP (6, r 22), .STORE (48, r 22, r 2, 8)⟩,
   ⟨16, .compressed 0x84aa, .C_MV (r 9, r 10), .RTYPE (r 10, r 0, r 9, .ADD)⟩,
   ⟨18, .compressed 0x892e, .C_MV (r 18, r 11), .RTYPE (r 11, r 0, r 18, .ADD)⟩,
   ⟨20, .compressed 0x89b2, .C_MV (r 19, r 12), .RTYPE (r 12, r 0, r 19, .ADD)⟩,
   ⟨22, .base 0xdabff0ef, .JAL ((-598), r 1), .JAL ((-598), r 1)⟩,
   ⟨26, .base 0x00093283, .LOAD (0, r 18, r 5, false, 8), .LOAD (0, r 18, r 5, false, 8)⟩,
   ⟨30, .base 0x40a28333, .RTYPE (r 10, r 5, r 6, .SUB), .RTYPE (r 10, r 5, r 6, .SUB)⟩,
   ⟨34, .base 0x00556363, .BTYPE (6, r 5, r 10, .BLTU), .BTYPE (6, r 5, r 10, .BLTU)⟩,
   ⟨38, .compressed 0x4301, .C_LI (0, r 6), .ITYPE (0, r 0, r 6, .ADDI)⟩,
   ⟨40, .compressed 0x8a9a, .C_MV (r 21, r 6), .RTYPE (r 6, r 0, r 21, .ADD)⟩,
   ⟨42, .base 0x3e800393, .ITYPE (1000, r 0, r 7, .ADDI), .ITYPE (1000, r 0, r 7, .ADDI)⟩,
   ⟨46, .base 0x02735e33, .DIV (r 7, r 6, r 28, true), .DIV (r 7, r 6, r 28, true)⟩,
   ⟨50, .base 0x02737eb3, .REM (r 7, r 6, r 29, true), .REM (r 7, r 6, r 29, true)⟩,
   ⟨54, .base 0x000f43b7, .UTYPE (244, r 7, .LUI), .UTYPE (244, r 7, .LUI)⟩,
   ⟨58, .base 0x24038393, .ITYPE (576, r 7, r 7, .ADDI), .ITYPE (576, r 7, r 7, .ADDI)⟩,
   ⟨62, .base 0x027e8eb3, .MUL (r 7, r 29, r 29, Discv5.ShellNow.LinuxRISCV64.lowProduct), .MUL (r 7, r 29, r 29, Discv5.ShellNow.LinuxRISCV64.lowProduct)⟩,
   ⟨66, .compressed 0xe9f2, .C_SDSP (26, r 28), .STORE (208, r 28, r 2, 8)⟩,
   ⟨68, .compressed 0xedf6, .C_SDSP (27, r 29), .STORE (216, r 29, r 2, 8)⟩,
   ⟨70, .compressed 0x0990, .C_ADDI4SPN (c 4, 52), .ITYPE (208, r 2, r 12, .ADDI)⟩,
   ⟨72, .base 0x0004b283, .LOAD (0, r 9, r 5, false, 8), .LOAD (0, r 9, r 5, false, 8)⟩,
   ⟨76, .compressed 0xc596, .C_SWSP (50, r 5), .STORE (200, r 5, r 2, 4)⟩,
   ⟨78, .compressed 0x4285, .C_LI (1, r 5), .ITYPE (1, r 0, r 5, .ADDI)⟩,
   ⟨80, .compressed 0xc796, .C_SWSP (51, r 5), .STORE (204, r 5, r 2, 4)⟩,
   ⟨82, .compressed 0x01a8, .C_ADDI4SPN (c 2, 50), .ITYPE (200, r 2, r 10, .ADDI)⟩,
   ⟨84, .compressed 0x4585, .C_LI (1, r 11), .ITYPE (1, r 0, r 11, .ADDI)⟩,
   ⟨86, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨88, .compressed 0x4721, .C_LI (8, r 14), .ITYPE (8, r 0, r 14, .ADDI)⟩,
   ⟨90, .base 0x04900893, .ITYPE (73, r 0, r 17, .ADDI), .ITYPE (73, r 0, r 17, .ADDI)⟩,
   ⟨94, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨98, .compressed 0x7ffd, .C_LUI ((-1), r 31), .UTYPE ((-1), r 31, .LUI)⟩,
   ⟨100, .compressed 0x0f85, .C_ADDI (1, r 31), .ITYPE (1, r 31, r 31, .ADDI)⟩,
   ⟨102, .base 0x09f57263, .BTYPE (132, r 31, r 10, .BGEU), .BTYPE (132, r 31, r 10, .BGEU)⟩,
   ⟨106, .compressed 0x4a01, .C_LI (0, r 20), .ITYPE (0, r 0, r 20, .ADDI)⟩,
   ⟨108, .compressed 0xed01, .C_BNEZ (12, c 2), .BTYPE (24, r 0, r 10, .BNE)⟩,
   ⟨110, .base 0x080a8063, .BTYPE (128, r 0, r 21, .BEQ), .BTYPE (128, r 0, r 21, .BEQ)⟩,
   ⟨114, .base 0xd4fff0ef, .JAL ((-690), r 1), .JAL ((-690), r 1)⟩,
   ⟨118, .base 0x00093283, .LOAD (0, r 18, r 5, false, 8), .LOAD (0, r 18, r 5, false, 8)⟩,
   ⟨122, .base 0x06557a63, .BTYPE (116, r 5, r 10, .BGEU), .BTYPE (116, r 5, r 10, .BGEU)⟩,
   ⟨126, .compressed 0x4a81, .C_LI (0, r 21), .ITYPE (0, r 0, r 21, .ADDI)⟩,
   ⟨128, .compressed 0x4601, .C_LI (0, r 12), .ITYPE (0, r 0, r 12, .ADDI)⟩,
   ⟨130, .compressed 0xb7d9, .C_J (-29), .JAL ((-58), r 0)⟩,
   ⟨132, .base 0x08000293, .ITYPE (128, r 0, r 5, .ADDI), .ITYPE (128, r 0, r 5, .ADDI)⟩,
   ⟨136, .compressed 0xc196, .C_SWSP (48, r 5), .STORE (192, r 5, r 2, 4)⟩,
   ⟨138, .compressed 0x6088, .C_LD (0, c 1, c 2), .LOAD (0, r 9, r 10, false, 8)⟩,
   ⟨140, .base 0x03898593, .ITYPE (56, r 19, r 11, .ADDI), .ITYPE (56, r 19, r 11, .ADDI)⟩,
   ⟨144, .base 0x50000613, .ITYPE (1280, r 0, r 12, .ADDI), .ITYPE (1280, r 0, r 12, .ADDI)⟩,
   ⟨148, .base 0x04000693, .ITYPE (64, r 0, r 13, .ADDI), .ITYPE (64, r 0, r 13, .ADDI)⟩,
   ⟨152, .compressed 0x0098, .C_ADDI4SPN (c 6, 16), .ITYPE (64, r 2, r 14, .ADDI)⟩,
   ⟨154, .compressed 0x019c, .C_ADDI4SPN (c 7, 48), .ITYPE (192, r 2, r 15, .ADDI)⟩,
   ⟨156, .base 0x0cf00893, .ITYPE (207, r 0, r 17, .ADDI), .ITYPE (207, r 0, r 17, .ADDI)⟩,
   ⟨160, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨164, .compressed 0x7ffd, .C_LUI ((-1), r 31), .UTYPE ((-1), r 31, .LUI)⟩,
   ⟨166, .compressed 0x0f85, .C_ADDI (1, r 31), .ITYPE (1, r 31, r 31, .ADDI)⟩,
   ⟨168, .base 0x05f57163, .BTYPE (66, r 31, r 10, .BGEU), .BTYPE (66, r 31, r 10, .BGEU)⟩,
   ⟨172, .compressed 0x8aaa, .C_MV (r 21, r 10), .RTYPE (r 10, r 0, r 21, .ADD)⟩,
   ⟨174, .compressed 0x0088, .C_ADDI4SPN (c 2, 16), .ITYPE (64, r 2, r 10, .ADDI)⟩,
   ⟨176, .base 0x01098593, .ITYPE (16, r 19, r 11, .ADDI), .ITYPE (16, r 19, r 11, .ADDI)⟩,
   ⟨180, .base 0xc7dff0ef, .JAL ((-900), r 1), .JAL ((-900), r 1)⟩,
   ⟨184, .base 0x06100a13, .ITYPE (97, r 0, r 20, .ADDI), .ITYPE (97, r 0, r 20, .ADDI)⟩,
   ⟨188, .compressed 0xc90d, .C_BEQZ (25, c 2), .BTYPE (50, r 0, r 10, .BEQ)⟩,
   ⟨190, .base 0x0359b823, .STORE (48, r 21, r 19, 8), .STORE (48, r 21, r 19, 8)⟩,
   ⟨194, .base 0x03fa8293, .ITYPE (63, r 21, r 5, .ADDI), .ITYPE (63, r 21, r 5, .ADDI)⟩,
   ⟨198, .base 0xff82f293, .ITYPE ((-8), r 5, r 5, .ANDI), .ITYPE ((-8), r 5, r 5, .ANDI)⟩,
   ⟨202, .base 0x0059b023, .STORE (0, r 5, r 19, 8), .STORE (0, r 5, r 19, 8)⟩,
   ⟨206, .compressed 0x4305, .C_LI (1, r 6), .ITYPE (1, r 0, r 6, .ADDI)⟩,
   ⟨208, .base 0x0069b423, .STORE (8, r 6, r 19, 8), .STORE (8, r 6, r 19, 8)⟩,
   ⟨212, .base 0x03898313, .ITYPE (56, r 19, r 6, .ADDI), .ITYPE (56, r 19, r 6, .ADDI)⟩,
   ⟨216, .compressed 0x9356, .C_ADD (r 6, r 21), .RTYPE (r 21, r 6, r 6, .ADD)⟩,
   ⟨218, .base 0x005983b3, .RTYPE (r 5, r 19, r 7, .ADD), .RTYPE (r 5, r 19, r 7, .ADD)⟩,
   ⟨222, .base 0x02737063, .BTYPE (32, r 7, r 6, .BGEU), .BTYPE (32, r 7, r 6, .BGEU)⟩,
   ⟨226, .base 0x00030023, .STORE (0, r 0, r 6, 1), .STORE (0, r 0, r 6, 1)⟩,
   ⟨230, .compressed 0x0305, .C_ADDI (1, r 6), .ITYPE (1, r 6, r 6, .ADDI)⟩,
   ⟨232, .compressed 0xbfdd, .C_J (-5), .JAL ((-10), r 0)⟩,
   ⟨234, .base 0x40a00a33, .RTYPE (r 10, r 0, r 20, .SUB), .RTYPE (r 10, r 0, r 20, .SUB)⟩,
   ⟨238, .compressed 0x42e1, .C_LI (24, r 5), .ITYPE (24, r 0, r 5, .ADDI)⟩,
   ⟨240, .base 0x0059b023, .STORE (0, r 5, r 19, 8), .STORE (0, r 5, r 19, 8)⟩,
   ⟨244, .compressed 0x42a1, .C_LI (8, r 5), .ITYPE (8, r 0, r 5, .ADDI)⟩,
   ⟨246, .base 0x0059b423, .STORE (8, r 5, r 19, 8), .STORE (8, r 5, r 19, 8)⟩,
   ⟨250, .base 0x0149b823, .STORE (16, r 20, r 19, 8), .STORE (16, r 20, r 19, 8)⟩,
   ⟨254, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨256, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨258, .compressed 0x64a2, .C_LDSP (1, r 9), .LOAD (8, r 2, r 9, false, 8)⟩,
   ⟨260, .compressed 0x6942, .C_LDSP (2, r 18), .LOAD (16, r 2, r 18, false, 8)⟩,
   ⟨262, .compressed 0x69e2, .C_LDSP (3, r 19), .LOAD (24, r 2, r 19, false, 8)⟩,
   ⟨264, .compressed 0x7a02, .C_LDSP (4, r 20), .LOAD (32, r 2, r 20, false, 8)⟩,
   ⟨266, .compressed 0x7aa2, .C_LDSP (5, r 21), .LOAD (40, r 2, r 21, false, 8)⟩,
   ⟨268, .compressed 0x7b42, .C_LDSP (6, r 22), .LOAD (48, r 2, r 22, false, 8)⟩,
   ⟨270, .compressed 0x612d, .C_ADDI16SP 14, .ITYPE (224, r 2, r 2, .ADDI)⟩,
   ⟨272, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_SWSP (imm, src) => some (execute_C_SWSP imm src)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_BNEZ (imm, src) => some (execute_C_BNEZ imm src)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_LD (imm, src, dst) => some (execute_C_LD imm src dst)
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_J imm => some (execute_C_J imm)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

def firstClockCall : Nat := 22
def confirmClockCall : Nat := 114
def endpointCall : Nat := 180
def pollOffset : Nat := 94
def receiveOffset : Nat := 160
def executableExtent : Nat := 276

end Discv5.ShellReceive.RISCV64.Linux
