import Models.Discv5LoadBERISCV64

namespace Discv5.ShellSend.RISCV64.Linux

/-- Linked text after the archive's AUIPC/JALR pair has been relaxed to JAL. -/
def image : List UInt8 :=
  [0x31, 0x71, 0x06, 0xe0, 0x26, 0xe4, 0x4a, 0xe8, 0x4e, 0xec, 0x52, 0xf0, 0x56, 0xf4, 0x5a, 0xf8,
   0xaa, 0x84, 0x2e, 0x89, 0xb2, 0x89, 0xe1, 0x42, 0x23, 0xb0, 0x59, 0x00, 0x9d, 0x42, 0x23, 0xb4,
   0x59, 0x00, 0x23, 0xb8, 0x09, 0x00, 0x59, 0x4a, 0x83, 0x32, 0x89, 0x00, 0x05, 0x43, 0x63, 0x9e,
   0x62, 0x02, 0x13, 0x05, 0x09, 0x01, 0x8c, 0x64, 0x90, 0x00, 0xef, 0xf0, 0x7f, 0xcf, 0x13, 0x0a,
   0x10, 0x06, 0x05, 0xc5, 0xaa, 0x87, 0x88, 0x60, 0x93, 0x05, 0x89, 0x03, 0x03, 0x36, 0x09, 0x03,
   0x81, 0x46, 0x98, 0x00, 0x93, 0x08, 0xe0, 0x0c, 0x73, 0x00, 0x00, 0x00, 0xfd, 0x7f, 0x85, 0x0f,
   0x63, 0x73, 0xf5, 0x01, 0x29, 0xa0, 0x33, 0x0a, 0xa0, 0x40, 0x23, 0xb8, 0x49, 0x01, 0x01, 0x45,
   0x82, 0x60, 0xa2, 0x64, 0x42, 0x69, 0xe2, 0x69, 0x02, 0x7a, 0xa2, 0x7a, 0x42, 0x7b, 0x29, 0x61,
   0x82, 0x80]

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Site)

abbrev r : BitVec 5 → regidx := .Regidx
abbrev c : BitVec 3 → cregidx := .Cregidx

def sites : List Site :=
  [⟨0, .compressed 0x7131, .C_ADDI16SP (-12), .ITYPE ((-192), r 2, r 2, .ADDI)⟩,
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
   ⟨22, .compressed 0x42e1, .C_LI (24, r 5), .ITYPE (24, r 0, r 5, .ADDI)⟩,
   ⟨24, .base 0x0059b023, .STORE (0, r 5, r 19, 8), .STORE (0, r 5, r 19, 8)⟩,
   ⟨28, .compressed 0x429d, .C_LI (7, r 5), .ITYPE (7, r 0, r 5, .ADDI)⟩,
   ⟨30, .base 0x0059b423, .STORE (8, r 5, r 19, 8), .STORE (8, r 5, r 19, 8)⟩,
   ⟨34, .base 0x0009b823, .STORE (16, r 0, r 19, 8), .STORE (16, r 0, r 19, 8)⟩,
   ⟨38, .compressed 0x4a59, .C_LI (22, r 20), .ITYPE (22, r 0, r 20, .ADDI)⟩,
   ⟨40, .base 0x00893283, .LOAD (8, r 18, r 5, false, 8), .LOAD (8, r 18, r 5, false, 8)⟩,
   ⟨44, .compressed 0x4305, .C_LI (1, r 6), .ITYPE (1, r 0, r 6, .ADDI)⟩,
   ⟨46, .base 0x02629e63, .BTYPE (60, r 6, r 5, .BNE), .BTYPE (60, r 6, r 5, .BNE)⟩,
   ⟨50, .base 0x01090513, .ITYPE (16, r 18, r 10, .ADDI), .ITYPE (16, r 18, r 10, .ADDI)⟩,
   ⟨54, .compressed 0x648c, .C_LD (1, c 1, c 3), .LOAD (8, r 9, r 11, false, 8)⟩,
   ⟨56, .compressed 0x0090, .C_ADDI4SPN (c 4, 16), .ITYPE (64, r 2, r 12, .ADDI)⟩,
   ⟨58, .base 0xcf7ff0ef, .JAL ((-778), r 1), .JAL ((-778), r 1)⟩,
   ⟨62, .base 0x06100a13, .ITYPE (97, r 0, r 20, .ADDI), .ITYPE (97, r 0, r 20, .ADDI)⟩,
   ⟨66, .compressed 0xc505, .C_BEQZ (20, c 2), .BTYPE (40, r 0, r 10, .BEQ)⟩,
   ⟨68, .compressed 0x87aa, .C_MV (r 15, r 10), .RTYPE (r 10, r 0, r 15, .ADD)⟩,
   ⟨70, .compressed 0x6088, .C_LD (0, c 1, c 2), .LOAD (0, r 9, r 10, false, 8)⟩,
   ⟨72, .base 0x03890593, .ITYPE (56, r 18, r 11, .ADDI), .ITYPE (56, r 18, r 11, .ADDI)⟩,
   ⟨76, .base 0x03093603, .LOAD (48, r 18, r 12, false, 8), .LOAD (48, r 18, r 12, false, 8)⟩,
   ⟨80, .compressed 0x4681, .C_LI (0, r 13), .ITYPE (0, r 0, r 13, .ADDI)⟩,
   ⟨82, .compressed 0x0098, .C_ADDI4SPN (c 6, 16), .ITYPE (64, r 2, r 14, .ADDI)⟩,
   ⟨84, .base 0x0ce00893, .ITYPE (206, r 0, r 17, .ADDI), .ITYPE (206, r 0, r 17, .ADDI)⟩,
   ⟨88, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨92, .compressed 0x7ffd, .C_LUI ((-1), r 31), .UTYPE ((-1), r 31, .LUI)⟩,
   ⟨94, .compressed 0x0f85, .C_ADDI (1, r 31), .ITYPE (1, r 31, r 31, .ADDI)⟩,
   ⟨96, .base 0x01f57363, .BTYPE (6, r 31, r 10, .BGEU), .BTYPE (6, r 31, r 10, .BGEU)⟩,
   ⟨100, .compressed 0xa029, .C_J 5, .JAL (10, r 0)⟩,
   ⟨102, .base 0x40a00a33, .RTYPE (r 10, r 0, r 20, .SUB), .RTYPE (r 10, r 0, r 20, .SUB)⟩,
   ⟨106, .base 0x0149b823, .STORE (16, r 20, r 19, 8), .STORE (16, r 20, r 19, 8)⟩,
   ⟨110, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨112, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨114, .compressed 0x64a2, .C_LDSP (1, r 9), .LOAD (8, r 2, r 9, false, 8)⟩,
   ⟨116, .compressed 0x6942, .C_LDSP (2, r 18), .LOAD (16, r 2, r 18, false, 8)⟩,
   ⟨118, .compressed 0x69e2, .C_LDSP (3, r 19), .LOAD (24, r 2, r 19, false, 8)⟩,
   ⟨120, .compressed 0x7a02, .C_LDSP (4, r 20), .LOAD (32, r 2, r 20, false, 8)⟩,
   ⟨122, .compressed 0x7aa2, .C_LDSP (5, r 21), .LOAD (40, r 2, r 21, false, 8)⟩,
   ⟨124, .compressed 0x7b42, .C_LDSP (6, r 22), .LOAD (48, r 2, r 22, false, 8)⟩,
   ⟨126, .compressed 0x6129, .C_ADDI16SP (12), .ITYPE ((192), r 2, r 2, .ADDI)⟩,
   ⟨128, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def childOffset : Int := -720
def childCallOffset : Nat := 58
def sendOffset : Nat := 88

def expand : instruction → Option ExecutionResult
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

end Discv5.ShellSend.RISCV64.Linux
