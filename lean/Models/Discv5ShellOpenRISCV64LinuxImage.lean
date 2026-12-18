import Models.Discv5ShellNowLinuxRISCV64

namespace Discv5.ShellOpen.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Site)

abbrev r : BitVec 5 → regidx := .Regidx
abbrev c : BitVec 3 → cregidx := .Cregidx

/-- Linux node text after both AUIPC/JALR pairs have relaxed to JAL. -/
def image : List UInt8 :=
  [0x55, 0x71, 0x06, 0xe0, 0x26, 0xe4, 0x4a, 0xe8, 0x4e, 0xec, 0x52, 0xf0, 0x56, 0xf4, 0x5a, 0xf8,
   0xaa, 0x84, 0x2e, 0x89, 0xb2, 0x89, 0x93, 0x02, 0x80, 0x03, 0x23, 0xb0, 0x59, 0x00, 0x99, 0x42,
   0x23, 0xb4, 0x59, 0x00, 0x23, 0xb8, 0x09, 0x00, 0x23, 0xbc, 0x09, 0x00, 0x23, 0xb0, 0x09, 0x02,
   0x23, 0xb4, 0x09, 0x02, 0x23, 0xb8, 0x09, 0x02, 0x7d, 0x5a, 0x23, 0x30, 0x49, 0x01, 0x83, 0xb2,
   0x84, 0x00, 0x23, 0x34, 0x59, 0x00, 0x93, 0x0a, 0x10, 0x06, 0x09, 0x45, 0x11, 0x43, 0x63, 0x86,
   0x62, 0x00, 0x29, 0x45, 0x19, 0x43, 0x63, 0x92, 0x62, 0x0a, 0x89, 0x45, 0x01, 0x46, 0x93, 0x08,
   0x60, 0x0c, 0x73, 0x00, 0x00, 0x00, 0xfd, 0x7f, 0x85, 0x0f, 0x63, 0x76, 0xf5, 0x09, 0x2a, 0x8a,
   0x83, 0x32, 0x89, 0x00, 0x19, 0x43, 0x63, 0x91, 0x62, 0x02, 0x82, 0xc3, 0x52, 0x85, 0x93, 0x05,
   0x90, 0x02, 0x69, 0x46, 0xd4, 0x01, 0x11, 0x47, 0x93, 0x08, 0x00, 0x0d, 0x73, 0x00, 0x00, 0x00,
   0xfd, 0x7f, 0x85, 0x0f, 0x63, 0x79, 0xf5, 0x05, 0x26, 0x85, 0x83, 0x35, 0x89, 0x00, 0x90, 0x00,
   0xef, 0xf0, 0x1f, 0xdb, 0x2a, 0x86, 0x52, 0x85, 0x8c, 0x00, 0x93, 0x08, 0x80, 0x0c, 0x73, 0x00,
   0x00, 0x00, 0xfd, 0x7f, 0x85, 0x0f, 0x63, 0x78, 0xf5, 0x03, 0x93, 0x02, 0x00, 0x08, 0x96, 0xc1,
   0x52, 0x85, 0x8c, 0x00, 0x90, 0x01, 0x93, 0x08, 0xc0, 0x0c, 0x73, 0x00, 0x00, 0x00, 0xfd, 0x7f,
   0x85, 0x0f, 0x63, 0x7a, 0xf5, 0x01, 0x88, 0x00, 0x93, 0x85, 0x89, 0x01, 0xef, 0xf0, 0x5f, 0xe0,
   0x23, 0x30, 0x49, 0x01, 0x29, 0xa8, 0xb3, 0x0a, 0xa0, 0x40, 0x52, 0x85, 0x93, 0x08, 0x90, 0x03,
   0x73, 0x00, 0x00, 0x00, 0x19, 0xa0, 0xb3, 0x0a, 0xa0, 0x40, 0x23, 0xb8, 0x59, 0x01, 0x01, 0x45,
   0x82, 0x60, 0xa2, 0x64, 0x42, 0x69, 0xe2, 0x69, 0x02, 0x7a, 0xa2, 0x7a, 0x42, 0x7b, 0x69, 0x61,
   0x82, 0x80]

def imageBytes : List (BitVec 8) := image.map UInt8.toBitVec

def sites : List Site :=
  [⟨0, .compressed 0x7155, .C_ADDI16SP (-13), .ITYPE ((-208), r 2, r 2, .ADDI)⟩,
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
   ⟨22, .base 0x03800293, .ITYPE (56, r 0, r 5, .ADDI), .ITYPE (56, r 0, r 5, .ADDI)⟩,
   ⟨26, .base 0x0059b023, .STORE (0, r 5, r 19, 8), .STORE (0, r 5, r 19, 8)⟩,
   ⟨30, .compressed 0x4299, .C_LI (6, r 5), .ITYPE (6, r 0, r 5, .ADDI)⟩,
   ⟨32, .base 0x0059b423, .STORE (8, r 5, r 19, 8), .STORE (8, r 5, r 19, 8)⟩,
   ⟨36, .base 0x0009b823, .STORE (16, r 0, r 19, 8), .STORE (16, r 0, r 19, 8)⟩,
   ⟨40, .base 0x0009bc23, .STORE (24, r 0, r 19, 8), .STORE (24, r 0, r 19, 8)⟩,
   ⟨44, .base 0x0209b023, .STORE (32, r 0, r 19, 8), .STORE (32, r 0, r 19, 8)⟩,
   ⟨48, .base 0x0209b423, .STORE (40, r 0, r 19, 8), .STORE (40, r 0, r 19, 8)⟩,
   ⟨52, .base 0x0209b823, .STORE (48, r 0, r 19, 8), .STORE (48, r 0, r 19, 8)⟩,
   ⟨56, .compressed 0x5a7d, .C_LI ((-1), r 20), .ITYPE ((-1), r 0, r 20, .ADDI)⟩,
   ⟨58, .base 0x01493023, .STORE (0, r 20, r 18, 8), .STORE (0, r 20, r 18, 8)⟩,
   ⟨62, .base 0x0084b283, .LOAD (8, r 9, r 5, false, 8), .LOAD (8, r 9, r 5, false, 8)⟩,
   ⟨66, .base 0x00593423, .STORE (8, r 5, r 18, 8), .STORE (8, r 5, r 18, 8)⟩,
   ⟨70, .base 0x06100a93, .ITYPE (97, r 0, r 21, .ADDI), .ITYPE (97, r 0, r 21, .ADDI)⟩,
   ⟨74, .compressed 0x4509, .C_LI (2, r 10), .ITYPE (2, r 0, r 10, .ADDI)⟩,
   ⟨76, .compressed 0x4311, .C_LI (4, r 6), .ITYPE (4, r 0, r 6, .ADDI)⟩,
   ⟨78, .base 0x00628663, .BTYPE (12, r 6, r 5, .BEQ), .BTYPE (12, r 6, r 5, .BEQ)⟩,
   ⟨82, .compressed 0x4529, .C_LI (10, r 10), .ITYPE (10, r 0, r 10, .ADDI)⟩,
   ⟨84, .compressed 0x4319, .C_LI (6, r 6), .ITYPE (6, r 0, r 6, .ADDI)⟩,
   ⟨86, .base 0x0a629263, .BTYPE (164, r 6, r 5, .BNE), .BTYPE (164, r 6, r 5, .BNE)⟩,
   ⟨90, .compressed 0x4589, .C_LI (2, r 11), .ITYPE (2, r 0, r 11, .ADDI)⟩,
   ⟨92, .compressed 0x4601, .C_LI (0, r 12), .ITYPE (0, r 0, r 12, .ADDI)⟩,
   ⟨94, .base 0x0c600893, .ITYPE (198, r 0, r 17, .ADDI), .ITYPE (198, r 0, r 17, .ADDI)⟩,
   ⟨98, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨102, .compressed 0x7ffd, .C_LUI ((-1), r 31), .UTYPE ((-1), r 31, .LUI)⟩,
   ⟨104, .compressed 0x0f85, .C_ADDI (1, r 31), .ITYPE (1, r 31, r 31, .ADDI)⟩,
   ⟨106, .base 0x09f57663, .BTYPE (140, r 31, r 10, .BGEU), .BTYPE (140, r 31, r 10, .BGEU)⟩,
   ⟨110, .compressed 0x8a2a, .C_MV (r 20, r 10), .RTYPE (r 10, r 0, r 20, .ADD)⟩,
   ⟨112, .base 0x00893283, .LOAD (8, r 18, r 5, false, 8), .LOAD (8, r 18, r 5, false, 8)⟩,
   ⟨116, .compressed 0x4319, .C_LI (6, r 6), .ITYPE (6, r 0, r 6, .ADDI)⟩,
   ⟨118, .base 0x02629163, .BTYPE (34, r 6, r 5, .BNE), .BTYPE (34, r 6, r 5, .BNE)⟩,
   ⟨122, .compressed 0xc382, .C_SWSP (49, r 0), .STORE (196, r 0, r 2, 4)⟩,
   ⟨124, .compressed 0x8552, .C_MV (r 10, r 20), .RTYPE (r 20, r 0, r 10, .ADD)⟩,
   ⟨126, .base 0x02900593, .ITYPE (41, r 0, r 11, .ADDI), .ITYPE (41, r 0, r 11, .ADDI)⟩,
   ⟨130, .compressed 0x4669, .C_LI (26, r 12), .ITYPE (26, r 0, r 12, .ADDI)⟩,
   ⟨132, .compressed 0x01d4, .C_ADDI4SPN (c 5, 49), .ITYPE (196, r 2, r 13, .ADDI)⟩,
   ⟨134, .compressed 0x4711, .C_LI (4, r 14), .ITYPE (4, r 0, r 14, .ADDI)⟩,
   ⟨136, .base 0x0d000893, .ITYPE (208, r 0, r 17, .ADDI), .ITYPE (208, r 0, r 17, .ADDI)⟩,
   ⟨140, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨144, .compressed 0x7ffd, .C_LUI ((-1), r 31), .UTYPE ((-1), r 31, .LUI)⟩,
   ⟨146, .compressed 0x0f85, .C_ADDI (1, r 31), .ITYPE (1, r 31, r 31, .ADDI)⟩,
   ⟨148, .base 0x05f57963, .BTYPE (82, r 31, r 10, .BGEU), .BTYPE (82, r 31, r 10, .BGEU)⟩,
   ⟨152, .compressed 0x8526, .C_MV (r 10, r 9), .RTYPE (r 9, r 0, r 10, .ADD)⟩,
   ⟨154, .base 0x00893583, .LOAD (8, r 18, r 11, false, 8), .LOAD (8, r 18, r 11, false, 8)⟩,
   ⟨158, .compressed 0x0090, .C_ADDI4SPN (c 4, 16), .ITYPE (64, r 2, r 12, .ADDI)⟩,
   ⟨160, .base 0xdb1ff0ef, .JAL ((-592), r 1), .JAL ((-592), r 1)⟩,
   ⟨164, .compressed 0x862a, .C_MV (r 12, r 10), .RTYPE (r 10, r 0, r 12, .ADD)⟩,
   ⟨166, .compressed 0x8552, .C_MV (r 10, r 20), .RTYPE (r 20, r 0, r 10, .ADD)⟩,
   ⟨168, .compressed 0x008c, .C_ADDI4SPN (c 3, 16), .ITYPE (64, r 2, r 11, .ADDI)⟩,
   ⟨170, .base 0x0c800893, .ITYPE (200, r 0, r 17, .ADDI), .ITYPE (200, r 0, r 17, .ADDI)⟩,
   ⟨174, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨178, .compressed 0x7ffd, .C_LUI ((-1), r 31), .UTYPE ((-1), r 31, .LUI)⟩,
   ⟨180, .compressed 0x0f85, .C_ADDI (1, r 31), .ITYPE (1, r 31, r 31, .ADDI)⟩,
   ⟨182, .base 0x03f57863, .BTYPE (48, r 31, r 10, .BGEU), .BTYPE (48, r 31, r 10, .BGEU)⟩,
   ⟨186, .base 0x08000293, .ITYPE (128, r 0, r 5, .ADDI), .ITYPE (128, r 0, r 5, .ADDI)⟩,
   ⟨190, .compressed 0xc196, .C_SWSP (48, r 5), .STORE (192, r 5, r 2, 4)⟩,
   ⟨192, .compressed 0x8552, .C_MV (r 10, r 20), .RTYPE (r 20, r 0, r 10, .ADD)⟩,
   ⟨194, .compressed 0x008c, .C_ADDI4SPN (c 3, 16), .ITYPE (64, r 2, r 11, .ADDI)⟩,
   ⟨196, .compressed 0x0190, .C_ADDI4SPN (c 4, 48), .ITYPE (192, r 2, r 12, .ADDI)⟩,
   ⟨198, .base 0x0cc00893, .ITYPE (204, r 0, r 17, .ADDI), .ITYPE (204, r 0, r 17, .ADDI)⟩,
   ⟨202, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨206, .compressed 0x7ffd, .C_LUI ((-1), r 31), .UTYPE ((-1), r 31, .LUI)⟩,
   ⟨208, .compressed 0x0f85, .C_ADDI (1, r 31), .ITYPE (1, r 31, r 31, .ADDI)⟩,
   ⟨210, .base 0x01f57a63, .BTYPE (20, r 31, r 10, .BGEU), .BTYPE (20, r 31, r 10, .BGEU)⟩,
   ⟨214, .compressed 0x0088, .C_ADDI4SPN (c 2, 16), .ITYPE (64, r 2, r 10, .ADDI)⟩,
   ⟨216, .base 0x01898593, .ITYPE (24, r 19, r 11, .ADDI), .ITYPE (24, r 19, r 11, .ADDI)⟩,
   ⟨220, .base 0xe05ff0ef, .JAL ((-508), r 1), .JAL ((-508), r 1)⟩,
   ⟨224, .base 0x01493023, .STORE (0, r 20, r 18, 8), .STORE (0, r 20, r 18, 8)⟩,
   ⟨228, .compressed 0xa829, .C_J 13, .JAL (26, r 0)⟩,
   ⟨230, .base 0x40a00ab3, .RTYPE (r 10, r 0, r 21, .SUB), .RTYPE (r 10, r 0, r 21, .SUB)⟩,
   ⟨234, .compressed 0x8552, .C_MV (r 10, r 20), .RTYPE (r 20, r 0, r 10, .ADD)⟩,
   ⟨236, .base 0x03900893, .ITYPE (57, r 0, r 17, .ADDI), .ITYPE (57, r 0, r 17, .ADDI)⟩,
   ⟨240, .base 0x00000073, .ECALL (), .ECALL ()⟩,
   ⟨244, .compressed 0xa019, .C_J 3, .JAL (6, r 0)⟩,
   ⟨246, .base 0x40a00ab3, .RTYPE (r 10, r 0, r 21, .SUB), .RTYPE (r 10, r 0, r 21, .SUB)⟩,
   ⟨250, .base 0x0159b823, .STORE (16, r 21, r 19, 8), .STORE (16, r 21, r 19, 8)⟩,
   ⟨254, .compressed 0x4501, .C_LI (0, r 10), .ITYPE (0, r 0, r 10, .ADDI)⟩,
   ⟨256, .compressed 0x6082, .C_LDSP (0, r 1), .LOAD (0, r 2, r 1, false, 8)⟩,
   ⟨258, .compressed 0x64a2, .C_LDSP (1, r 9), .LOAD (8, r 2, r 9, false, 8)⟩,
   ⟨260, .compressed 0x6942, .C_LDSP (2, r 18), .LOAD (16, r 2, r 18, false, 8)⟩,
   ⟨262, .compressed 0x69e2, .C_LDSP (3, r 19), .LOAD (24, r 2, r 19, false, 8)⟩,
   ⟨264, .compressed 0x7a02, .C_LDSP (4, r 20), .LOAD (32, r 2, r 20, false, 8)⟩,
   ⟨266, .compressed 0x7aa2, .C_LDSP (5, r 21), .LOAD (40, r 2, r 21, false, 8)⟩,
   ⟨268, .compressed 0x7b42, .C_LDSP (6, r 22), .LOAD (48, r 2, r 22, false, 8)⟩,
   ⟨270, .compressed 0x6169, .C_ADDI16SP 13, .ITYPE (208, r 2, r 2, .ADDI)⟩,
   ⟨272, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_SWSP (imm, src) => some (execute_C_SWSP imm src)
  | .C_ADDI16SP imm => some (execute_C_ADDI16SP imm)
  | .C_SDSP (imm, src) => some (execute_C_SDSP imm src)
  | .C_LDSP (imm, dst) => some (execute_C_LDSP imm dst)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_ADDI4SPN (dst, imm) => some (execute_C_ADDI4SPN dst imm)
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_J imm => some (execute_C_J imm)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

def archiveOffset : Nat := 0x1d6
def linkedOffset : Nat := 0x1b0
def endpointOffset : Nat := 0x90
/-- The final compressed return starts a fetch word. The mapping covers the
trailing halfword even though it is outside the 274-byte function. -/
def executableExtent : Nat := 276

end Discv5.ShellOpen.RISCV64.Linux
