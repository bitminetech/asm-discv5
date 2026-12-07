import Models.Discv5ShellClockRISCV64LinuxReplay

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

inductive GPR where
  | zero | ra | stack | t0 | t1 | t2 | s1 | a0 | a1 | a2 | a7 | s2 | s3 | s4 | s5 | s6
  deriving DecidableEq

def GPR.number : GPR → BitVec 5
  | .zero => 0 | .ra => 1 | .stack => 2 | .t0 => 5 | .t1 => 6 | .t2 => 7 | .s1 => 9
  | .a0 => 10 | .a1 => 11 | .a2 => 12 | .a7 => 17
  | .s2 => 18 | .s3 => 19 | .s4 => 20 | .s5 => 21 | .s6 => 22

def GPR.ofNumber : BitVec 5 → Option GPR
  | 0 => some .zero | 1 => some .ra | 2 => some .stack | 5 => some .t0 | 6 => some .t1 | 7 => some .t2 | 9 => some .s1
  | 10 => some .a0 | 11 => some .a1 | 12 => some .a2 | 17 => some .a7
  | 18 => some .s2 | 19 => some .s3 | 20 => some .s4 | 21 => some .s5 | 22 => some .s6
  | _ => none

def GPR.read (s : Machine) : GPR → Option Address
  | .zero => some 0
  | .ra => s.regs.get? .x1
  | .stack => s.regs.get? .x2
  | .t0 => s.regs.get? .x5
  | .t1 => s.regs.get? .x6
  | .t2 => s.regs.get? .x7
  | .s1 => s.regs.get? .x9
  | .a0 => s.regs.get? .x10
  | .a1 => s.regs.get? .x11
  | .a2 => s.regs.get? .x12
  | .a7 => s.regs.get? .x17
  | .s2 => s.regs.get? .x18
  | .s3 => s.regs.get? .x19
  | .s4 => s.regs.get? .x20
  | .s5 => s.regs.get? .x21
  | .s6 => s.regs.get? .x22

def GPR.write (s : Machine) (v : Address) : GPR → Machine
  | .zero => s
  | .ra => put s .x1 v
  | .stack => put s .x2 v
  | .t0 => put s .x5 v
  | .t1 => put s .x6 v
  | .t2 => put s .x7 v
  | .s1 => put s .x9 v
  | .a0 => put s .x10 v
  | .a1 => put s .x11 v
  | .a2 => put s .x12 v
  | .a7 => put s .x17 v
  | .s2 => put s .x18 v
  | .s3 => put s .x19 v
  | .s4 => put s .x20 v
  | .s5 => put s .x21 v
  | .s6 => put s .x22 v

abbrev Registers := GPR → Address

def agrees (s : Machine) (regs : Registers) : Prop := ∀ r, r.read s = some (regs r)

def setReg (rf : Registers) (r : GPR) (value : Address) : Registers :=
  fun i => if r ≠ .zero ∧ i = r then value else rf i

end Discv5.ShellClock.RISCV64.Linux
