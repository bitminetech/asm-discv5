import Proofs.Discv5ENRTextDecodeRISCV64Scalar

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

inductive GPR where
  | x0 | x1 | x2 | x3 | x4 | x5 | x6 | x7
  | x8 | x9 | x10 | x11 | x12 | x13 | x14 | x15
  | x16 | x17 | x18 | x19 | x20 | x21 | x22 | x23
  | x24 | x25 | x26 | x27 | x28 | x29 | x30 | x31
  deriving DecidableEq

def GPR.index : GPR → regidx
  | .x0 => .Regidx 0
  | .x1 => .Regidx 1
  | .x2 => .Regidx 2
  | .x3 => .Regidx 3
  | .x4 => .Regidx 4
  | .x5 => .Regidx 5
  | .x6 => .Regidx 6
  | .x7 => .Regidx 7
  | .x8 => .Regidx 8
  | .x9 => .Regidx 9
  | .x10 => .Regidx 10
  | .x11 => .Regidx 11
  | .x12 => .Regidx 12
  | .x13 => .Regidx 13
  | .x14 => .Regidx 14
  | .x15 => .Regidx 15
  | .x16 => .Regidx 16
  | .x17 => .Regidx 17
  | .x18 => .Regidx 18
  | .x19 => .Regidx 19
  | .x20 => .Regidx 20
  | .x21 => .Regidx 21
  | .x22 => .Regidx 22
  | .x23 => .Regidx 23
  | .x24 => .Regidx 24
  | .x25 => .Regidx 25
  | .x26 => .Regidx 26
  | .x27 => .Regidx 27
  | .x28 => .Regidx 28
  | .x29 => .Regidx 29
  | .x30 => .Regidx 30
  | .x31 => .Regidx 31

def GPR.get (s : Machine) : GPR → Option Address
  | .x0 => some 0
  | .x1 => s.regs.get? .x1
  | .x2 => s.regs.get? .x2
  | .x3 => s.regs.get? .x3
  | .x4 => s.regs.get? .x4
  | .x5 => s.regs.get? .x5
  | .x6 => s.regs.get? .x6
  | .x7 => s.regs.get? .x7
  | .x8 => s.regs.get? .x8
  | .x9 => s.regs.get? .x9
  | .x10 => s.regs.get? .x10
  | .x11 => s.regs.get? .x11
  | .x12 => s.regs.get? .x12
  | .x13 => s.regs.get? .x13
  | .x14 => s.regs.get? .x14
  | .x15 => s.regs.get? .x15
  | .x16 => s.regs.get? .x16
  | .x17 => s.regs.get? .x17
  | .x18 => s.regs.get? .x18
  | .x19 => s.regs.get? .x19
  | .x20 => s.regs.get? .x20
  | .x21 => s.regs.get? .x21
  | .x22 => s.regs.get? .x22
  | .x23 => s.regs.get? .x23
  | .x24 => s.regs.get? .x24
  | .x25 => s.regs.get? .x25
  | .x26 => s.regs.get? .x26
  | .x27 => s.regs.get? .x27
  | .x28 => s.regs.get? .x28
  | .x29 => s.regs.get? .x29
  | .x30 => s.regs.get? .x30
  | .x31 => s.regs.get? .x31

def GPR.set (s : Machine) (v : Address) : GPR → Machine
  | .x0 => s
  | .x1 => put s .x1 v
  | .x2 => put s .x2 v
  | .x3 => put s .x3 v
  | .x4 => put s .x4 v
  | .x5 => put s .x5 v
  | .x6 => put s .x6 v
  | .x7 => put s .x7 v
  | .x8 => put s .x8 v
  | .x9 => put s .x9 v
  | .x10 => put s .x10 v
  | .x11 => put s .x11 v
  | .x12 => put s .x12 v
  | .x13 => put s .x13 v
  | .x14 => put s .x14 v
  | .x15 => put s .x15 v
  | .x16 => put s .x16 v
  | .x17 => put s .x17 v
  | .x18 => put s .x18 v
  | .x19 => put s .x19 v
  | .x20 => put s .x20 v
  | .x21 => put s .x21 v
  | .x22 => put s .x22 v
  | .x23 => put s .x23 v
  | .x24 => put s .x24 v
  | .x25 => put s .x25 v
  | .x26 => put s .x26 v
  | .x27 => put s .x27 v
  | .x28 => put s .x28 v
  | .x29 => put s .x29 v
  | .x30 => put s .x30 v
  | .x31 => put s .x31 v

theorem GPR.run_get (s : Machine) (r : GPR) (v : Address) (h : r.get s = some v) :
    (rX_bits r.index).run s = .ok v s := by
  cases r
  · have same : (0#64) = v := Option.some.inj h
    subst v
    rfl
  all_goals
    simp only [GPR.get] at h
    simp [GPR.index,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
  case x1 => exact run_read s .x1 v h
  case x2 => exact run_read s .x2 v h
  case x3 => exact run_read s .x3 v h
  case x4 => exact run_read s .x4 v h
  case x5 => exact run_read s .x5 v h
  case x6 => exact run_read s .x6 v h
  case x7 => exact run_read s .x7 v h
  case x8 => exact run_read s .x8 v h
  case x9 => exact run_read s .x9 v h
  case x10 => exact run_read s .x10 v h
  case x11 => exact run_read s .x11 v h
  case x12 => exact run_read s .x12 v h
  case x13 => exact run_read s .x13 v h
  case x14 => exact run_read s .x14 v h
  case x15 => exact run_read s .x15 v h
  case x16 => exact run_read s .x16 v h
  case x17 => exact run_read s .x17 v h
  case x18 => exact run_read s .x18 v h
  case x19 => exact run_read s .x19 v h
  case x20 => exact run_read s .x20 v h
  case x21 => exact run_read s .x21 v h
  case x22 => exact run_read s .x22 v h
  case x23 => exact run_read s .x23 v h
  case x24 => exact run_read s .x24 v h
  case x25 => exact run_read s .x25 v h
  case x26 => exact run_read s .x26 v h
  case x27 => exact run_read s .x27 v h
  case x28 => exact run_read s .x28 v h
  case x29 => exact run_read s .x29 v h
  case x30 => exact run_read s .x30 v h
  case x31 => exact run_read s .x31 v h

theorem GPR.run_set (s : Machine) (r : GPR) (v : Address) :
    (wX_bits r.index v).run s = .ok () (r.set s v) := by
  cases r <;> rfl

theorem GPR.set_next (s : Machine) (r : GPR) (v : Address) :
    (r.set s v).regs.get? .nextPC = s.regs.get? .nextPC := by
  cases r
  · rfl
  all_goals apply read_put_other <;> decide

theorem GPR.get_next (s : Machine) (r : GPR) (pc : Address) :
    r.get (put s .nextPC pc) = r.get s := by
  cases r
  · rfl
  all_goals apply read_put_other <;> decide

theorem GPR.get_pc (s : Machine) (r : GPR) (pc : Address) :
    r.get (put s .PC pc) = r.get s := by
  cases r
  · rfl
  all_goals apply read_put_other <;> decide

theorem GPR.set_memory (s : Machine) (r : GPR) (v : Address) :
    (r.set s v).mem = s.mem := by cases r <;> rfl

theorem GPR.set_same (s : Machine) (r : GPR) (v : Address) (writable : r ≠ .x0) :
    r.get (r.set s v) = some v := by
  cases r
  · exact (writable rfl).elim
  all_goals exact read_put _ _ _

theorem GPR.set_ne (s : Machine) (src dst : GPR) (v : Address) (distinct : src ≠ dst) :
    src.get (dst.set s v) = src.get s := by
  cases src <;> cases dst <;> first | rfl | exact (distinct rfl).elim | apply read_put_other <;> decide

end Discv5.ENRTextDecode.RISCV64
