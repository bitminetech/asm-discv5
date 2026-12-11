import Proofs.Discv5ShellReceiveRISCV64LinuxMemory


namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link userEnvCall)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

abbrev Slot := Fin 96

def siteAt (slot : Slot) : Site := sites[slot.val]'(by exact slot.isLt)
def sitePC (base : Address) (slot : Slot) : Address :=
  base + BitVec.ofNat 64 (siteAt slot).offset

inductive StoreWidth where
  | byte | word | dword

def StoreWidth.bytes : StoreWidth → Nat
  | .byte => 1 | .word => 4 | .dword => 8

theorem StoreWidth.valid (width : StoreWidth) : width.bytes = 1 ∨ width.bytes = 4 ∨ width.bytes = 8 := by
  cases width <;> simp [StoreWidth.bytes]

inductive Local where
  | addI (dst src : GPR) (value : BitVec 12)
  | maskI (dst src : GPR) (value : BitVec 12)
  | add (dst lhs rhs : GPR)
  | mul (dst lhs rhs : GPR)
  | div (dst lhs rhs : GPR)
  | rem (dst lhs rhs : GPR)
  | subtract (dst lhs rhs : GPR)
  | upper (dst : GPR) (imm : BitVec 20)
  | load64 (dst src : GPR) (offset : BitVec 12)
  | store (src dst : GPR) (offset : BitVec 12) (width : StoreWidth)
  | equal (lhs rhs : GPR) (sense : Bool) (offset : BitVec 13)
  | atLeast (lhs rhs : GPR) (offset : BitVec 13)
  | below (lhs rhs : GPR) (offset : BitVec 13)
  | jump (link : GPR) (offset : BitVec 21)
  | returnToLink
  | envCall
  deriving Inhabited

def Local.lower : Local → instruction
  | .addI dst src imm => .ITYPE (imm, r src.number, r dst.number, .ADDI)
  | .maskI dst src imm => .ITYPE (imm, r src.number, r dst.number, .ANDI)
  | .add dst lhs rhs => .RTYPE (r rhs.number, r lhs.number, r dst.number, .ADD)
  | .mul dst lhs rhs => .MUL (r rhs.number, r lhs.number, r dst.number, Discv5.ShellNow.LinuxRISCV64.lowProduct)
  | .div dst lhs rhs => .DIV (r rhs.number, r lhs.number, r dst.number, true)
  | .rem dst lhs rhs => .REM (r rhs.number, r lhs.number, r dst.number, true)
  | .subtract dst lhs rhs => .RTYPE (r rhs.number, r lhs.number, r dst.number, .SUB)
  | .upper dst imm => .UTYPE (imm, r dst.number, .LUI)
  | .load64 dst src offset => .LOAD (offset, r src.number, r dst.number, false, 8)
  | .store src dst offset width => .STORE (offset, r src.number, r dst.number, width.bytes)
  | .equal lhs rhs sense offset => .BTYPE (offset, r rhs.number, r lhs.number,
      if sense then .BEQ else .BNE)
  | .atLeast lhs rhs offset => .BTYPE (offset, r rhs.number, r lhs.number, .BGEU)
  | .below lhs rhs offset => .BTYPE (offset, r rhs.number, r lhs.number, .BLTU)
  | .jump link offset => .JAL (offset, r link.number)
  | .returnToLink => .JALR (0, r 1, r 0)
  | .envCall => .ECALL ()

def program : Array Local :=
  #[
    .addI .stack .stack (-224),
    .store .ra .stack 0 .dword,
    .store .s1 .stack 8 .dword,
    .store .s2 .stack 16 .dword,
    .store .s3 .stack 24 .dword,
    .store .s4 .stack 32 .dword,
    .store .s5 .stack 40 .dword,
    .store .s6 .stack 48 .dword,
    .add .s1 .zero .a0,
    .add .s2 .zero .a1,
    .add .s3 .zero .a2,
    .jump .ra (-598),
    .load64 .t0 .s2 0,
    .subtract .t1 .t0 .a0,
    .below .a0 .t0 6,
    .addI .t1 .zero 0,
    .add .s5 .zero .t1,
    .addI .t2 .zero 1000,
    .div .t3 .t1 .t2,
    .rem .t4 .t1 .t2,
    .upper .t2 244,
    .addI .t2 .t2 576,
    .mul .t4 .t4 .t2,
    .store .t3 .stack 208 .dword,
    .store .t4 .stack 216 .dword,
    .addI .a2 .stack 208,
    .load64 .t0 .s1 0,
    .store .t0 .stack 200 .word,
    .addI .t0 .zero 1,
    .store .t0 .stack 204 .word,
    .addI .a0 .stack 200,
    .addI .a1 .zero 1,
    .addI .a3 .zero 0,
    .addI .a4 .zero 8,
    .addI .a7 .zero 73,
    .envCall,
    .upper .t6 (-1),
    .addI .t6 .t6 1,
    .atLeast .a0 .t6 132,
    .addI .s4 .zero 0,
    .equal .a0 .zero false 24,
    .equal .s5 .zero true 128,
    .jump .ra (-690),
    .load64 .t0 .s2 0,
    .atLeast .a0 .t0 116,
    .addI .s5 .zero 0,
    .addI .a2 .zero 0,
    .jump .zero (-58),
    .addI .t0 .zero 128,
    .store .t0 .stack 192 .word,
    .load64 .a0 .s1 0,
    .addI .a1 .s3 56,
    .addI .a2 .zero 1280,
    .addI .a3 .zero 64,
    .addI .a4 .stack 64,
    .addI .a5 .stack 192,
    .addI .a7 .zero 207,
    .envCall,
    .upper .t6 (-1),
    .addI .t6 .t6 1,
    .atLeast .a0 .t6 66,
    .add .s5 .zero .a0,
    .addI .a0 .stack 64,
    .addI .a1 .s3 16,
    .jump .ra (-900),
    .addI .s4 .zero 97,
    .equal .a0 .zero true 50,
    .store .s5 .s3 48 .dword,
    .addI .t0 .s5 63,
    .maskI .t0 .t0 (-8),
    .store .t0 .s3 0 .dword,
    .addI .t1 .zero 1,
    .store .t1 .s3 8 .dword,
    .addI .t1 .s3 56,
    .add .t1 .t1 .s5,
    .add .t2 .s3 .t0,
    .atLeast .t1 .t2 32,
    .store .zero .t1 0 .byte,
    .addI .t1 .t1 1,
    .jump .zero (-10),
    .subtract .s4 .zero .a0,
    .addI .t0 .zero 24,
    .store .t0 .s3 0 .dword,
    .addI .t0 .zero 8,
    .store .t0 .s3 8 .dword,
    .store .s4 .s3 16 .dword,
    .addI .a0 .zero 0,
    .load64 .ra .stack 0,
    .load64 .s1 .stack 8,
    .load64 .s2 .stack 16,
    .load64 .s3 .stack 24,
    .load64 .s4 .stack 32,
    .load64 .s5 .stack 40,
    .load64 .s6 .stack 48,
    .addI .stack .stack 224,
    .returnToLink]

def operation (slot : Slot) : Local := program[slot.val]!

set_option maxRecDepth 10000 in
theorem operationPinned (slot : Slot) : (operation slot).lower = (siteAt slot).scalar := by
  rcases slot with ⟨n, bound⟩
  have cases :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨
    n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨
    n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨
    n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨
    n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨
    n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨
    n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨
    n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨ n = 70 ∨ n = 71 ∨
    n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 ∨
    n = 80 ∨ n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 84 ∨ n = 85 ∨ n = 86 ∨ n = 87 ∨
    n = 88 ∨ n = 89 ∨ n = 90 ∨ n = 91 ∨ n = 92 ∨ n = 93 ∨ n = 94 ∨ n = 95 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem slotListed (slot : Slot) : siteAt slot ∈ sites :=
  List.getElem_mem slot.isLt

end Discv5.ShellReceive.RISCV64.Linux
