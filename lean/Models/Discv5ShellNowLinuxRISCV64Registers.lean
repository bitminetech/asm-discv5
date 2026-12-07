import Models.Discv5ShellNowLinuxRISCV64Boundary

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

inductive GPR where
  | zero | ra | t0 | t1 | t2 | stack | a7 | a0 | a1
  deriving DecidableEq

def GPR.number : GPR → BitVec 5
  | .zero => 0 | .ra => 1 | .t0 => 5 | .t1 => 6 | .t2 => 7 | .stack => 2 | .a7 => 17 | .a0 => 10 | .a1 => 11

def GPR.ofNumber : BitVec 5 → Option GPR
  | 0 => some .zero | 1 => some .ra | 5 => some .t0 | 6 => some .t1
  | 7 => some .t2 | 2 => some .stack | 17 => some .a7 | 10 => some .a0 | 11 => some .a1 | _ => none

def GPR.read (s : Machine) : GPR → Option Address
  | .zero => some 0#64
  | .ra => s.regs.get? .x1
  | .t0 => s.regs.get? .x5
  | .t1 => s.regs.get? .x6
  | .stack => s.regs.get? .x2
  | .a7 => s.regs.get? .x17
  | .t2 => s.regs.get? .x7
  | .a0 => s.regs.get? .x10
  | .a1 => s.regs.get? .x11

def GPR.write (s : Machine) (v : Address) : GPR → Machine
  | .zero => s
  | .ra => put s .x1 v
  | .t0 => put s .x5 v
  | .t1 => put s .x6 v
  | .stack => put s .x2 v
  | .a7 => put s .x17 v
  | .t2 => put s .x7 v
  | .a0 => put s .x10 v
  | .a1 => put s .x11 v

abbrev Registers := GPR → Address

def agrees (s : Machine) (regs : Registers) : Prop := ∀ r, r.read s = some (regs r)

def setReg (rf : Registers) (r : GPR) (value : Address) : Registers :=
  fun i => if r ≠ .zero ∧ i = r then value else rf i

end Discv5.ShellNow.LinuxRISCV64
