import Models.Discv5BucketRISCV64
import Models.Discv5ShellNowLinuxRISCV64Boundary

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.LoadBE.RISCV64 (Site)

def image : List UInt8 :=
  [0x39,0x71,0x06,0xe0,0x26,0xe4,0x4a,0xe8,0x4e,0xec,0x52,0xf0,0x56,0xf4,0x5a,0xf8,
   0xaa,0x84,0x21,0x49,0xef,0xf0,0xdf,0xfa,0x05,0xc1,0x88,0xe0,0x13,0x85,0x84,0x00,
   0x93,0x05,0x00,0x02,0x01,0x46,0x93,0x08,0x60,0x11,0x73,0x00,0x00,0x00,0x93,0x02,
   0x00,0x02,0x63,0x13,0x55,0x00,0x01,0x49,0x4a,0x85,0x82,0x60,0xa2,0x64,0x42,0x69,
   0xe2,0x69,0x02,0x7a,0xa2,0x7a,0x42,0x7b,0x21,0x61,0x82,0x80]

def imageBytes : List (BitVec 8) := image.map UInt8.toBitVec
def nestedImage : List UInt8 := Discv5.ShellNow.LinuxRISCV64.image

abbrev r : BitVec 5 → regidx := .Regidx
abbrev c : BitVec 3 → cregidx := .Cregidx
abbrev scalar (pc : Nat) (word : BitVec 32) (i : instruction) : Site := ⟨pc, .base word, i, i⟩
abbrev li (pc : Nat) (word : BitVec 16) (dst : BitVec 5) (imm : BitVec 6) : Site :=
  ⟨pc, .compressed word, .C_LI (imm, r dst), .ITYPE (imm.signExtend 12, r 0, r dst, .ADDI)⟩
abbrev mv (pc : Nat) (word : BitVec 16) (dst src : BitVec 5) : Site :=
  ⟨pc, .compressed word, .C_MV (r dst, r src), .RTYPE (r src, r 0, r dst, .ADD)⟩
abbrev save (pc : Nat) (word : BitVec 16) (slot : BitVec 6) (src : BitVec 5) : Site :=
  ⟨pc, .compressed word, .C_SDSP (slot, r src), .STORE (slot.zeroExtend 12 <<< (3 : Nat), r src, r 2, 8)⟩
abbrev restore (pc : Nat) (word : BitVec 16) (slot : BitVec 6) (dst : BitVec 5) : Site :=
  ⟨pc, .compressed word, .C_LDSP (slot, r dst), .LOAD (slot.zeroExtend 12 <<< (3 : Nat), r 2, r dst, false, 8)⟩

def sites : List Site :=
  [⟨0, .compressed 0x7139, .C_ADDI16SP (-4), .ITYPE (-64, r 2, r 2, .ADDI)⟩,
   save 2 0xe006 0 1, save 4 0xe426 1 9, save 6 0xe84a 2 18,
   save 8 0xec4e 3 19, save 10 0xf052 4 20, save 12 0xf456 5 21, save 14 0xf85a 6 22,
   mv 16 0x84aa 9 10, li 18 0x4921 18 8,
   scalar 20 0xfadff0ef (.JAL (-84, r 1)),
   ⟨24, .compressed 0xc105, .C_BEQZ (16, c 2), .BTYPE (32, r 0, r 10, .BEQ)⟩,
   ⟨26, .compressed 0xe088, .C_SD (0, c 1, c 2), .STORE (0, r 10, r 9, 8)⟩,
   scalar 28 0x00848513 (.ITYPE (8, r 9, r 10, .ADDI)),
   scalar 32 0x02000593 (.ITYPE (32, r 0, r 11, .ADDI)),
   li 36 0x4601 12 0,
   scalar 38 0x11600893 (.ITYPE (278, r 0, r 17, .ADDI)),
   scalar 42 0x00000073 (.ECALL ()),
   scalar 46 0x02000293 (.ITYPE (32, r 0, r 5, .ADDI)),
   scalar 50 0x00551363 (.BTYPE (6, r 5, r 10, .BNE)),
   li 54 0x4901 18 0, mv 56 0x854a 10 18,
   restore 58 0x6082 0 1, restore 60 0x64a2 1 9, restore 62 0x6942 2 18,
   restore 64 0x69e2 3 19, restore 66 0x7a02 4 20, restore 68 0x7aa2 5 21,
   restore 70 0x7b42 6 22,
   ⟨72, .compressed 0x6121, .C_ADDI16SP 4, .ITYPE (64, r 2, r 2, .ADDI)⟩,
   ⟨74, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def syscallSlot : Fin 31 := 17
def nestedSlot : Fin 31 := 10

def expand : instruction → Option ExecutionResult
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_JR src => some (execute_C_JR src)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_BEQZ (imm, src) => some (execute_C_BEQZ imm src)
  | .C_SD (offset, dst, src) => some (execute_C_SD offset dst src)
  | i => Discv5.Bucket.RISCV64.expand i

end Discv5.ShellClock.RISCV64.Linux
