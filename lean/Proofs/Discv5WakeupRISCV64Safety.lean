import Proofs.Discv5WakeupRISCV64Grants

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def Safe (p : Placement) (s final : Machine) (base : Address) (trace : Transcript) : Prop :=
  (∀ e ∈ trace.before, Granted p s base e) ∧ (∀ e ∈ trace.after, Granted p s base e) ∧
  (∃ actual before after, Discv5.Action.RISCV64.Entry p actual before (target base) ∧
    CallInputs p s before base ∧ Discv5.Action.RISCV64.Completed (target base) before after trace.action ∧
    (∀ e ∈ trace.action.body, Discv5.Action.RISCV64.BodyGranted p (target base) before e) ∧
    (∀ e ∈ trace.action.child, Discv5.Action.RISCV64.ChildGranted p (target base) before e)) ∧
  RAMFrame p.ordinary s final

theorem memory_safety {p : Placement} {actual : Nat} {s final : Machine} {base : Address} {trace : Transcript}
    (entry : FrameEntry p s base) (data : CallEntryData p actual s base)
    (completed : Completed base s final trace) : Safe p s final base trace := by
  obtain ⟨values⟩ := saved_values data
  have aligned := target_even data
  obtain ⟨before, after, actionTrace, t, result, body, leading, frame, sp, ra, arg, kind, size, memory,
    callee, action, actionResult, outReg, trailing, bodyEq, finalFrame, finalPC, finalRA, finalResult,
    savedMinimum, savedState, savedScratch, finalSP, zeroMem, patchMem⟩ := run entry data values aligned
  let leadingTrace := prologueTrace base s ++ [event base 5] ++
    computeTrace p (preparedState p base s values) base (scratch s) (statePointer p s) ++
      [event base 30, event base 31, event base 32, event base 33]
  have runCompleted : Completed base s t ⟨leadingTrace, actionTrace, body⟩ := .returned leading callee.pc action trailing finalPC
  obtain ⟨chosen, transcript, _, unique⟩ := completed_unique entry data values aligned
  obtain ⟨left, leftTrace⟩ := unique final trace completed
  obtain ⟨right, rightTrace⟩ := unique t _ runCompleted
  have same : final = t := left.trans right.symm
  have sameTrace : trace = ⟨leadingTrace, actionTrace, body⟩ := leftTrace.trans rightTrace.symm
  rw [same, sameTrace]
  have loan := action_buffer_unchanged entry values memory data.contextValid arg data.header
  have sizeEq : Discv5.Action.RISCV64.size before = 24 := by
    unfold Discv5.Action.RISCV64.size Discv5.Action.RISCV64.argSize
    change before.regs.get? .x12 = _ at size
    rw [size]; rfl
  obtain ⟨owned, _, _⟩ := action_payload_grants entry callee loan sizeEq result outReg actionResult
  have contract := RISCV64.discv5_action.equal
  obtain ⟨actionBody, actionChild, _⟩ := contract.memorySafety p actual before (target base) after actionTrace callee action
  refine ⟨?_, ?_, ⟨actual, before, after, callee, call_inputs entry data values sp arg size ra memory, action, actionBody, actionChild⟩, finalFrame.stable.2⟩
  · intro e seen
    simp only [leadingTrace, List.mem_append] at seen
    rcases seen with ((prologue | compute) | invoke)
    · exact prologue_grants entry e (List.mem_append.mpr prologue)
    · exact compute_grants entry e compute
    · exact invoke_grants entry e invoke
  · intro e seen
    rw [bodyEq] at seen
    exact finish_grants entry owned e seen

end Discv5.Wakeup.RISCV64
