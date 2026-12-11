import Models.Discv5ShellReceiveRISCV64LinuxReplay

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

inductive GPR where
  | zero
  | ra
  | stack
  | t0
  | t1
  | t2
  | t3
  | t4
  | s1
  | a0
  | a1
  | a2
  | a3
  | a4
  | a5
  | a7
  | s2
  | s3
  | s4
  | s5
  | s6
  | t6
  deriving DecidableEq

def GPR.number : GPR → BitVec 5
  | .zero => 0
  | .ra => 1
  | .stack => 2
  | .t0 => 5
  | .t1 => 6
  | .t2 => 7
  | .t3 => 28
  | .t4 => 29
  | .s1 => 9
  | .a0 => 10
  | .a1 => 11
  | .a2 => 12
  | .a3 => 13
  | .a4 => 14
  | .a5 => 15
  | .a7 => 17
  | .s2 => 18
  | .s3 => 19
  | .s4 => 20
  | .s5 => 21
  | .s6 => 22
  | .t6 => 31

def GPR.read (s : Machine) : GPR → Option Address
  | .zero => some 0#64
  | .ra => s.regs.get? .x1
  | .stack => s.regs.get? .x2
  | .t0 => s.regs.get? .x5
  | .t1 => s.regs.get? .x6
  | .t2 => s.regs.get? .x7
  | .t3 => s.regs.get? .x28
  | .t4 => s.regs.get? .x29
  | .s1 => s.regs.get? .x9
  | .a0 => s.regs.get? .x10
  | .a1 => s.regs.get? .x11
  | .a2 => s.regs.get? .x12
  | .a3 => s.regs.get? .x13
  | .a4 => s.regs.get? .x14
  | .a5 => s.regs.get? .x15
  | .a7 => s.regs.get? .x17
  | .s2 => s.regs.get? .x18
  | .s3 => s.regs.get? .x19
  | .s4 => s.regs.get? .x20
  | .s5 => s.regs.get? .x21
  | .s6 => s.regs.get? .x22
  | .t6 => s.regs.get? .x31

def GPR.write (s : Machine) (value : Address) : GPR → Machine
  | .zero => s
  | .ra => put s .x1 value
  | .stack => put s .x2 value
  | .t0 => put s .x5 value
  | .t1 => put s .x6 value
  | .t2 => put s .x7 value
  | .t3 => put s .x28 value
  | .t4 => put s .x29 value
  | .s1 => put s .x9 value
  | .a0 => put s .x10 value
  | .a1 => put s .x11 value
  | .a2 => put s .x12 value
  | .a3 => put s .x13 value
  | .a4 => put s .x14 value
  | .a5 => put s .x15 value
  | .a7 => put s .x17 value
  | .s2 => put s .x18 value
  | .s3 => put s .x19 value
  | .s4 => put s .x20 value
  | .s5 => put s .x21 value
  | .s6 => put s .x22 value
  | .t6 => put s .x31 value

abbrev Registers := GPR → Address

def agrees (s : Machine) (registers : Registers) : Prop :=
  ∀ g, g.read s = some (registers g)

def update (registers : Registers) (g : GPR) (value : Address) : Registers :=
  fun q => if q = g ∧ g ≠ .zero then value else registers q

end Discv5.ShellReceive.RISCV64.Linux
