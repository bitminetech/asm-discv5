import Models.Discv5LoadBERISCV64

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LoadBE.RISCV64 (Site)

def image : List UInt8 :=
  [0x41,0x11,0x05,0x45,0x8a,0x85,0x93,0x08,0x10,0x07,0x73,0x00,0x00,0x00,0xaa,0x82,
   0x01,0x45,0x63,0x9f,0x02,0x00,0x82,0x62,0x22,0x63,0x93,0x03,0x80,0x3e,0x33,0x85,
   0x72,0x02,0xb7,0x43,0x0f,0x00,0x93,0x83,0x03,0x24,0x33,0x53,0x73,0x02,0x1a,0x95,
   0x41,0x01,0x82,0x80]

def imageBytes : List (BitVec 8) := image.map UInt8.toBitVec

abbrev r : BitVec 5 → regidx := .Regidx

abbrev scalar (pc : Nat) (word : BitVec 32) (i : instruction) : Site := ⟨pc, .base word, i, i⟩

abbrev addi (pc : Nat) (word : BitVec 16) (dst : BitVec 5) (imm : BitVec 6) : Site :=
  ⟨pc, .compressed word, .C_ADDI (imm, r dst), .ITYPE (imm.signExtend 12, r dst, r dst, .ADDI)⟩

abbrev li (pc : Nat) (word : BitVec 16) (dst : BitVec 5) (imm : BitVec 6) : Site :=
  ⟨pc, .compressed word, .C_LI (imm, r dst), .ITYPE (imm.signExtend 12, r 0, r dst, .ADDI)⟩

abbrev mv (pc : Nat) (word : BitVec 16) (dst src : BitVec 5) : Site :=
  ⟨pc, .compressed word, .C_MV (r dst, r src), .RTYPE (r src, r 0, r dst, .ADD)⟩

abbrev load (pc : Nat) (word : BitVec 16) (dst : BitVec 5) (slot : BitVec 6) : Site :=
  ⟨pc, .compressed word, .C_LDSP (slot, r dst), .LOAD (slot.zeroExtend 12 <<< (3 : Nat), r 2, r dst, false, 8)⟩

def lowProduct : mul_op := ⟨.Low, .Signed, .Signed⟩

def sites : List Site :=
  [addi 0 0x1141 2 (-16), li 2 0x4505 10 1, mv 4 0x858a 11 2,
   scalar 6 0x07100893 (.ITYPE (113, r 0, r 17, .ADDI)),
   scalar 10 0x00000073 (.ECALL ()), mv 14 0x82aa 5 10, li 16 0x4501 10 0,
   scalar 18 0x00029f63 (.BTYPE (30, r 0, r 5, .BNE)),
   load 22 0x6282 5 0, load 24 0x6322 6 1,
   scalar 26 0x3e800393 (.ITYPE (1000, r 0, r 7, .ADDI)),
   scalar 30 0x02728533 (.MUL (r 7, r 5, r 10, lowProduct)),
   scalar 34 0x000f43b7 (.UTYPE (244, r 7, .LUI)),
   scalar 38 0x24038393 (.ITYPE (576, r 7, r 7, .ADDI)),
   scalar 42 0x02735333 (.DIV (r 7, r 6, r 6, true)),
   ⟨46, .compressed 0x951a, .C_ADD (r 10, r 6), .RTYPE (r 6, r 10, r 10, .ADD)⟩,
   addi 48 0x0141 2 16, ⟨50, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

def expand : instruction → Option ExecutionResult
  | .C_ADDI (imm, dst) => some (execute_C_ADDI imm dst)
  | .C_LI (imm, dst) => some (execute_C_LI imm dst)
  | .C_MV (dst, src) => some (execute_C_MV dst src)
  | .C_LDSP (offset, dst) => some (execute_C_LDSP offset dst)
  | .C_ADD (dst, src) => some (execute_C_ADD dst src)
  | .C_JR src => some (execute_C_JR src)
  | _ => none

end Discv5.ShellNow.LinuxRISCV64
