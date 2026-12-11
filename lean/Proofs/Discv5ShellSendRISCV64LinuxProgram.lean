import Proofs.Discv5ShellSendRISCV64LinuxMemory
import Proofs.Discv5ShellSendRISCV64LinuxStatus

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link userEnvCall)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

abbrev Slot := Fin 50

def siteAt (slot : Slot) : Site := sites[slot.val]'(by exact slot.isLt)
def sitePC (base : Address) (slot : Slot) : Address :=
  base + BitVec.ofNat 64 (siteAt slot).offset

inductive Local where
  | addI (dst src : GPR) (value : BitVec 12)
  | copy (dst src : GPR)
  | subtract (dst lhs rhs : GPR)
  | upper (dst : GPR) (imm : BitVec 20)
  | load64 (dst src : GPR) (offset : BitVec 12)
  | store64 (src dst : GPR) (offset : BitVec 12)
  | equal (lhs rhs : GPR) (sense : Bool) (offset : BitVec 13)
  | atLeast (lhs rhs : GPR) (offset : BitVec 13)
  | jump (link : GPR) (offset : BitVec 21)
  | returnToLink
  | send
  deriving Inhabited

def Local.lower : Local → instruction
  | .addI dst src imm => .ITYPE (imm, r src.number, r dst.number, .ADDI)
  | .copy dst src => .RTYPE (r src.number, r 0, r dst.number, .ADD)
  | .subtract dst lhs rhs => .RTYPE (r rhs.number, r lhs.number, r dst.number, .SUB)
  | .upper dst imm => .UTYPE (imm, r dst.number, .LUI)
  | .load64 dst src offset => .LOAD (offset, r src.number, r dst.number, false, 8)
  | .store64 src dst offset => .STORE (offset, r src.number, r dst.number, 8)
  | .equal lhs rhs sense offset => .BTYPE (offset, r rhs.number, r lhs.number,
      if sense then .BEQ else .BNE)
  | .atLeast lhs rhs offset => .BTYPE (offset, r rhs.number, r lhs.number, .BGEU)
  | .jump link offset => .JAL (offset, r link.number)
  | .returnToLink => .JALR (0, r 1, r 0)
  | .send => .ECALL ()

def program : Array Local :=
  #[.addI .stack .stack (-192),
    .store64 .ra .stack 0, .store64 .s1 .stack 8, .store64 .s2 .stack 16,
    .store64 .s3 .stack 24, .store64 .s4 .stack 32, .store64 .s5 .stack 40,
    .store64 .s6 .stack 48, .copy .s1 .a0, .copy .s2 .a1, .copy .s3 .a2,
    .addI .t0 .zero 24, .store64 .t0 .s3 0, .addI .t0 .zero 7, .store64 .t0 .s3 8,
    .store64 .zero .s3 16, .addI .s4 .zero 22, .load64 .t0 .s2 8,
    .addI .t1 .zero 1, .equal .t0 .t1 false 60, .addI .a0 .s2 16,
    .load64 .a1 .s1 8, .addI .a2 .stack 64, .jump .ra (-778), .addI .s4 .zero 97,
    .equal .a0 .zero true 40, .copy .a5 .a0, .load64 .a0 .s1 0, .addI .a1 .s2 56,
    .load64 .a2 .s2 48, .addI .a3 .zero 0, .addI .a4 .stack 64, .addI .a7 .zero 206, .send,
    .upper .t6 (-1), .addI .t6 .t6 1, .atLeast .a0 .t6 6, .jump .zero 10,
    .subtract .s4 .zero .a0, .store64 .s4 .s3 16, .addI .a0 .zero 0,
    .load64 .ra .stack 0, .load64 .s1 .stack 8, .load64 .s2 .stack 16,
    .load64 .s3 .stack 24, .load64 .s4 .stack 32, .load64 .s5 .stack 40,
    .load64 .s6 .stack 48, .addI .stack .stack 192, .returnToLink]

def operation (slot : Slot) : Local := program[slot.val]!

theorem operationPinned (slot : Slot) : (operation slot).lower = (siteAt slot).scalar := by
  rcases slot with ⟨i, h⟩
  have cases :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
    i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
    i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨
    i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
    i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem slotListed (slot : Slot) : siteAt slot ∈ sites := by
  exact List.getElem_mem slot.isLt

theorem nativeOffset {slot : Slot} (ordinary : slot ≠ 33) :
    (siteAt slot).offset ≠ sendOffset := by
  exact (by decide +kernel : ∀ slot : Slot, slot ≠ 33 → (siteAt slot).offset ≠ sendOffset) slot ordinary

end Discv5.ShellSend.RISCV64.Linux
