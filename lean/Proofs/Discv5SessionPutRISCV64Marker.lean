import Models.Discv5SessionPutRISCV64
import Reference.Discv5SessionPut
import Proofs.RISCV64LinuxRAM

namespace Discv5.SessionPut.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

private theorem read_x5 (s : RAMMachine) (v : Address) (h : s.regs.get? .x5 = some v) :
    (rX_bits (.Regidx 5)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 v h]

private theorem read_x6 (s : RAMMachine) (v : Address) (h : s.regs.get? .x6 = some v) :
    (rX_bits (.Regidx 6)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 v h]

theorem marker_arithmetic (now : Address) :
    now + 1#64 - (if now + 1#64 = 0#64 then 1#64 else 0#64) = saturatedMarker now := by
  by_cases maximum : now = 0xffffffffffffffff#64
  · subst now
    decide
  · have notZero : now + 1#64 ≠ 0#64 := by
      intro zero
      apply maximum
      have subtract := congrArg (· - 1#64) zero
      change now + 1#64 - 1#64 = 0#64 - 1#64 at subtract
      rw [BitVec.add_sub_cancel] at subtract
      exact subtract.trans (by decide)
    simp [saturatedMarker, maximum, notZero]

theorem run_marker_zero_test (s : RAMMachine) (a : Address) (known : s.regs.get? .x5 = some a) :
    (execute_ITYPE 1 (.Regidx 5) (.Regidx 6) .SLTIU).run s =
      .ok (.Retire_Success ()) (put s .x6 (if a = 0#64 then 1#64 else 0#64)) := by
  have immediate : (sign_extend (m := 64) (1 : BitVec 12)) = 1#64 := rfl
  have test : (zopz0zI_u a 1#64) = decide (a = 0#64) := by
    apply Bool.eq_iff_iff.mpr
    simp only [zopz0zI_u, Sail.BitVec.toNatInt, decide_eq_true_eq, BitVec.toNat_ofNat]
    constructor
    · intro less
      apply BitVec.eq_of_toNat_eq
      change a.toNat = 0
      have small : a.toNat < 1 :=
        Int.ofNat_lt.mp (show (a.toNat : Int) < ((1 : Nat) : Int) from less)
      omega
    · intro equal
      subst a
      decide
  have bitResult : (zero_extend (m := 64) (bool_to_bit (decide (a = 0#64)))) =
      (if a = 0#64 then 1#64 else 0#64) := by
    by_cases zero : a = 0#64
    · rw [if_pos zero, decide_eq_true zero]
      rfl
    · rw [if_neg zero, decide_eq_false zero]
      rfl
  simp only [execute_ITYPE, run_bind, run_pure, read_x5 s a known, immediate, test, bitResult]
  rfl

theorem run_marker_increment (s : RAMMachine) (now : Address) (known : s.regs.get? .x5 = some now) :
    (execute_ITYPE 1 (.Regidx 5) (.Regidx 5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x5 (now + 1#64)) := by
  simp only [execute_ITYPE, run_bind, run_pure, read_x5 s now known]
  rfl

theorem run_marker_subtract (s : RAMMachine) (next compensation : Address)
    (left : s.regs.get? .x5 = some next) (right : s.regs.get? .x6 = some compensation) :
    (execute_RTYPE (.Regidx 6) (.Regidx 5) (.Regidx 5) .SUB).run s =
      .ok (.Retire_Success ()) (put s .x5 (next - compensation)) := by
  simp only [execute_RTYPE, run_bind, run_pure, read_x5 s next left, read_x6 s compensation right]
  rfl

end Discv5.SessionPut.RISCV64
