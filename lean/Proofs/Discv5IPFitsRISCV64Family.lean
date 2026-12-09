import Proofs.Discv5IPFitsRISCV64Candidate

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement put_replace)

theorem family_constant {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 42 s) :
    let t := advanceData s (sitePC base 43) .x6 4#64
    BodyReplay base (returnPC initial) s [callerEvent base 42] t ∧ Cursor p initial base 43 t :=
  cursor.written entry .x6 4#64 rfl (by decide) (by decide) rfl 0 rfl (by rfl)

theorem family_gate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 43 s) (family : Address)
    (known : s.regs.get? .x5 = some family) (four : s.regs.get? .x6 = some 4#64) :
    let next : Index := if family = 4#64 then 48 else 44
    let t := advance s (sitePC base next)
    BodyReplay base (returnPC initial) s [callerEvent base 43] t ∧ Cursor p initial base next t := by
  let ready := put s .nextPC (fallPC base 43)
  have current : ready.regs.get? .PC = some (sitePC base 43) := prepared_read _ (by decide) cursor.pc
  have h5 : ready.regs.get? .x5 = some family := prepared_read _ (by decide) known
  have h6 : ready.regs.get? .x6 = some 4#64 := prepared_read _ (by decide) four
  have read5 : (rX_bits (.Regidx 5)).run ready = .ok family ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x5 _ h5]
  have read6 : (rX_bits (.Regidx 6)).run ready = .ok 4#64 ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x6 _ h6]
  have dest := jump_eq base 43 48 16#64 (by decide)
  have taken : (execute_BTYPE 16 (.Regidx 6) (.Regidx 5) .BEQ).run ready =
      .ok (.Retire_Success ()) (if family = 4#64 then put ready .nextPC (sitePC base 48) else ready) := by
    simp only [execute_BTYPE, run_bind, read5, read6, show sign_extend (m := 64) (16 : BitVec 13) = 16#64 from rfl]
    by_cases h : family = 4#64
    · have frame := cursor.frame.put .nextPC (fallPC base 43) rfl
      have allowed := permit_jump ready _ (site_even entry 48) (entry.platform.profile ready frame.stable).1
      simp only [h, beq_self_eq_true, if_true, run_pure, run_read ready .PC _ current, run_bind]
      change (jump_to (sitePC base 43 + 16#64)).run ready = _
      rw [dest]
      exact allowed
    · simp [h, RETIRE_SUCCESS]
  by_cases h : family = 4#64
  · simp only [h, if_true]
    apply cursor.branch (j := 48) entry rfl
    change (execute_BTYPE 16 (.Regidx 6) (.Regidx 5) .BEQ).run ready = _
    rw [taken, if_pos h]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ())) (put_replace _ _ _ _)
  · simp only [h, if_false]
    apply cursor.branch (j := 44) entry rfl
    change (execute_BTYPE 16 (.Regidx 6) (.Regidx 5) .BEQ).run ready = _
    rw [taken, if_neg h]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put s .nextPC (fallPC base 43)) = _
    rw [fall_eq base 43 44 rfl]

end Discv5.IPFits.RISCV64
