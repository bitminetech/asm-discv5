import Requirements.Discv5EmitFoundRISCV64
import Proofs.Discv5EmitFoundRISCV64Grants

namespace Discv5.EmitFound.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

structure TraceShape (p : Placement) (s : Machine) (base : Address) (trace : Transcript) : Prop where
  start : trace.before = enterActionTrace s base
  finish : trace.after = returnTrace s base
  action : ∃ t, Discv5.Action.RISCV64.Completed (actionPC base) (actionStart p s base) t trace.action
  tail : if Fits p s then
    trace.identifier = idTrace p s base ∧ trace.record = dataTrace s base ∧
      (∃ b c, CopyReady p s b base (targetRegion s) (destinationId p s) (idResume base) ∧
        Discv5.Copy.RISCV64.Call (copyPC base) b c trace.copyId) ∧
      (∃ d e, CopyReady p s d base (recordLoan p s) (destinationData p s) (copyResume base) ∧
        Discv5.Copy.RISCV64.Call (copyPC base) d e trace.copyRecord)
    else trace.identifier = [event base 23] ∧ trace.record = [] ∧ trace.copyId = [] ∧ trace.copyRecord = []

theorem completed_shape {p : Placement} {s t : Machine} {actual : Nat} {base : Address} {trace : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry p actual s base) (done : Completed base s t trace) :
    TraceShape p s base trace := by
  obtain ⟨a, actionTrace, actionRun, _, actionReturned⟩ := action_run action entry
  have outcome := action_invocation_result entry actionReturned
  by_cases fits : Fits p s
  · rw [if_pos fits] at outcome
    have nonzero : a.regs.get? .x10 ≠ some 0#64 := by
      rw [outcome.1]
      exact fun eq => nonzero_action_output entry fits (Option.some.inj eq)
    obtain ⟨b, idReplay, idReady, idRegisters, idSaved, _⟩ := prepare_id_copy entry actionReturned fits
    obtain ⟨c, idEvents, idCall, _, idResult⟩ := invoke_copy copy entry fits idReady (id_loans entry fits)
    obtain ⟨d, dataReplay, dataReady, dataSaved, _⟩ := prepare_data_copy entry fits idRegisters idSaved idResult
    obtain ⟨e, dataEvents, dataCall, _, dataResult⟩ := invoke_copy copy entry fits dataReady (data_loans entry fits)
    have ready : ReturnReady p s e base := by
      refine ⟨?_, dataResult.sp, dataResult.frame, dataResult.stack entry fits (data_loans entry fits) dataSaved⟩
      exact dataResult.pc
    have completed := Completed.emitted (prepare_action entry).1 (prepare_action entry).2.pc
      (action_link (prepare_action entry).2) actionRun nonzero idReplay idReady.pc
      (copy_region_arguments idReady (id_loans entry fits)).2.2 idCall dataReplay dataReady.pc
      (copy_region_arguments dataReady (data_loans entry fits)).2.2 dataCall (return_path entry ready).1
      (read_put _ _ _)
    obtain ⟨_, rfl⟩ := Completed.unique action entry done completed
    refine ⟨rfl, rfl, ⟨a, actionRun⟩, ?_⟩
    rw [if_pos fits]
    exact ⟨rfl, rfl, ⟨b, c, idReady, idCall⟩, ⟨d, e, dataReady, dataCall⟩⟩
  · rw [if_neg fits] at outcome
    have path := reject_return entry actionReturned fits
    have completed := Completed.dropped (prepare_action entry).1 (prepare_action entry).2.pc
      (action_link (prepare_action entry).2) actionRun outcome.1 path.1 rfl (read_put _ _ _) path.2.1
      (read_put _ _ _)
    obtain ⟨_, rfl⟩ := Completed.unique action entry done completed
    refine ⟨rfl, rfl, ⟨a, actionRun⟩, ?_⟩
    rw [if_neg fits]
    exact ⟨rfl, rfl, rfl, rfl⟩

end Discv5.EmitFound.RISCV64
