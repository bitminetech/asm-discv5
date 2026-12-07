import Models.Discv5ShellEndpointLinuxRISCV64Image
import Models.Discv5LoadBERISCV64
import Models.Discv5ENREndpointRISCV64RAM

namespace Discv5.ShellEndpoint.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Site)

def imageBytes : List (BitVec 8) := image.map UInt8.toBitVec

abbrev r : BitVec 5 → regidx := .Regidx
abbrev scalar (pc : Nat) (word : BitVec 32) (i : instruction) : Site := ⟨pc, .base word, i, i⟩
abbrev load (pc : Nat) (word : BitVec 32) (offset : BitVec 12) (dst : BitVec 5)
    (unsigned : Bool) (width : Nat) : Site := scalar pc word (.LOAD (offset, r 10, r dst, unsigned, width))
abbrev store (pc : Nat) (word : BitVec 32) (offset : BitVec 12) (src : BitVec 5) (width : Nat) : Site :=
  scalar pc word (.STORE (offset, r src, r 11, width))
abbrev li (pc : Nat) (word : BitVec 16) (imm : BitVec 6) (dst : BitVec 5) : Site :=
  ⟨pc, .compressed word, .C_LI (imm, r dst), .ITYPE (imm.signExtend 12, r 0, r dst, .ADDI)⟩
abbrev ret (pc : Nat) : Site :=
  ⟨pc, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩

def sites : List Site :=
  [store 0 0x0005b023 0 0 8,
   store 4 0x0005b423 8 0 8,
   store 8 0x0005b823 16 0 8,
   store 12 0x0005bc23 24 0 8,
   load 16 0x00255303 2 6 true 2,
   scalar 20 0x0ff37393 (.ITYPE (255, r 6, r 7, .ANDI)),
   ⟨24, .compressed 0x03a2, .C_SLLI (8, r 7), .SHIFTIOP (8, r 7, r 7, .SLLI)⟩,
   scalar 26 0x00835313 (.SHIFTIOP (8, r 6, r 6, .SRLI)),
   scalar 30 0x0ff37313 (.ITYPE (255, r 6, r 6, .ANDI)),
   scalar 34 0x00736333 (.RTYPE (r 7, r 6, r 6, .OR)),
   store 38 0x0065b023 0 6 8,
   load 42 0x00055283 0 5 true 2,
   li 46 0x4389 2 7,
   scalar 48 0x00729563 (.BTYPE (10, r 7, r 5, .BNE)),
   load 52 0x00456e03 4 28 true 4,
   ⟨56, .compressed 0xa025, .C_J 20, .JAL (40, r 0)⟩,
   li 58 0x43a9 10 7,
   scalar 60 0x04729663 (.BTYPE (76, r 7, r 5, .BNE)),
   load 64 0x00853e03 8 28 false 8,
   load 68 0x01055e83 16 29 true 2,
   scalar 72 0x01de6e33 (.RTYPE (r 29, r 28, r 28, .OR)),
   scalar 76 0x020e1163 (.BTYPE (34, r 0, r 28, .BNE)),
   load 80 0x01255e83 18 29 true 2,
   ⟨84, .compressed 0x63c1, .C_LUI (16, r 7), .UTYPE (16, r 7, .LUI)⟩,
   ⟨86, .compressed 0x13fd, .C_ADDI (-1, r 7), .ITYPE (-1, r 7, r 7, .ADDI)⟩,
   scalar 88 0x007e9b63 (.BTYPE (22, r 7, r 29, .BNE)),
   load 92 0x01456e03 20 28 true 4,
   store 96 0x01c5a823 16 28 4,
   li 100 0x4391 4 7,
   store 102 0x0075b423 8 7 8,
   li 106 0x4505 1 10, ret 108,
   load 110 0x00853e03 8 28 false 8,
   store 114 0x01c5b823 16 28 8,
   load 118 0x01053e03 16 28 false 8,
   store 122 0x01c5bc23 24 28 8,
   li 126 0x4399 6 7,
   store 128 0x0075b423 8 7 8,
   li 132 0x4505 1 10, ret 134,
   li 136 0x4501 0 10, ret 138]

def expand : instruction → Option ExecutionResult
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_J off => some (execute_C_J off)
  | .C_JR src => some (execute_C_JR src)
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_SLLI (imm, dst) => some (execute_C_SLLI imm dst)
  | _ => none

end Discv5.ShellEndpoint.LinuxRISCV64
