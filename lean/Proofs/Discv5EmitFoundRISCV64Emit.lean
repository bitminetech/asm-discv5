import Proofs.Discv5EmitFoundRISCV64DataCopy
import Proofs.Discv5EmitFoundRISCV64Return
import Models.Discv5EmitFoundRISCV64Replay

namespace Discv5.EmitFound.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem run_emitted {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry p actual s base) (fits : Fits p s) :
    ∃ t trace, Completed base s t trace ∧ trace.length ≤ 5000 ∧ Frame p s t ∧ t.regs.get? .PC = some (link s) ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ ∀ i < 13, savedGpr t i = savedGpr s i := by
  obtain ⟨a, actionTrace, actionRun, actionBound, actionReturned⟩ := action_run action entry
  have outcome := action_invocation_result entry actionReturned
  rw [if_pos fits] at outcome
  have nonzero : a.regs.get? .x10 ≠ some 0#64 := by
    rw [outcome.1]
    exact fun eq => nonzero_action_output entry fits (Option.some.inj eq)
  obtain ⟨b, idReplay, idReady, idRegisters, idSaved, _⟩ := prepare_id_copy entry actionReturned fits
  obtain ⟨c, idEvents, idCall, idBound, idResult⟩ := invoke_copy copy entry fits idReady (id_loans entry fits)
  obtain ⟨d, dataReplay, dataReady, dataSaved, _⟩ := prepare_data_copy entry fits idRegisters idSaved idResult
  obtain ⟨e, dataEvents, dataCall, dataBound, dataResult⟩ := invoke_copy copy entry fits dataReady (data_loans entry fits)
  have ready : ReturnReady p s e base := by
    refine ⟨?_, dataResult.sp, dataResult.frame, dataResult.stack entry fits (data_loans entry fits) dataSaved⟩
    exact dataResult.pc
  let t := returned s e base
  let trace : Transcript := ⟨enterActionTrace s base, actionTrace, idTrace p s base, idEvents,
    dataTrace s base, dataEvents, returnTrace s base⟩
  refine ⟨t, trace, ?_, ?_, (return_path entry ready).2, returned_abi entry⟩
  · apply Completed.emitted (prepare_action entry).1 (prepare_action entry).2.pc
      (action_link (prepare_action entry).2) actionRun nonzero idReplay idReady.pc
      (copy_region_arguments idReady (id_loans entry fits)).2.2 idCall dataReplay dataReady.pc
      (copy_region_arguments dataReady (data_loans entry fits)).2.2 dataCall (return_path entry ready).1
    exact read_put _ _ _
  · have capacity := entry.cacheExtent
    simp [trace, Transcript.length, Transcript.body, Transcript.copy, enterActionTrace, prepareTrace,
      spillsTrace, idTrace, dataTrace, returnTrace, restoreTrace] at *
    unfold destinationId at idBound
    unfold destinationData at dataBound
    dsimp only at idBound dataBound
    omega

end Discv5.EmitFound.RISCV64
