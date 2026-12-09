import Proofs.Discv5WakeupRISCV64ActionPayload
import Proofs.Discv5WakeupRISCV64Finish

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement stack stackPointer)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- Compose the checked action and return paths once the caller has established
its callee entry and the input/output loans. -/
theorem call_and_return {p : Placement} {actual : Nat} {initial before : Machine} {base : Address}
    (entry : FrameEntry p initial base) (values : SavedValues initial)
    (frame : Frame p initial before) (callee : Discv5.Action.RISCV64.Entry p actual before (target base))
    (sp : Gpr.read before .sp = some (stack initial).base)
    (scratchReg : Gpr.read before .s10 = some (scratch initial))
    (sizeReg : Gpr.read before .a2 = some 24#64)
    (deadlineReg : Gpr.read before .s0 = some (nextDeadline p initial (statePointer p initial)))
    (resumeReg : before.regs.get? .x1 = some (resume base))
    (memory : before.mem = (preparedState p base initial values).mem)
    (sameBuffer : Discv5.Action.RISCV64.bufferLoan p before = outputLoan p initial) :
    ∃ after trace t result body, Discv5.Action.RISCV64.Completed (target base) before after trace ∧
      Discv5.Action.RISCV64.Result p before after ∧ Gpr.read after .a0 = some result ∧
      Replay base (link initial) after body t ∧ body = payloadTrace base result ++ restoreTrace base initial ∧
      Frame p initial t ∧ t.regs.get? .PC = some (link initial) ∧ Gpr.read t .ra = some (link initial) ∧ Gpr.read t .a0 = some result ∧
      Gpr.read t .s0 = some values.minimum ∧ Gpr.read t .s1 = some values.state ∧
      Gpr.read t .s10 = some values.scratch ∧ Gpr.read t .sp = some (stackPointer initial) ∧
      (result = 0#64 → t.mem = after.mem) ∧
      (result ≠ 0#64 → t.mem = (Discv5.Bucket.RISCV64.patchWord after (p.physical (result + 16#64))
        (nextDeadline p initial (statePointer p initial))).mem) := by
  obtain ⟨after, trace, completed, result, pc, sameSP, deadline, scratch, bound, body, child, ram, ambient, saved⟩ :=
    action_result callee (scratch initial) (nextDeadline p initial (statePointer p initial))
      sizeReg deadlineReg scratchReg resumeReg
  have aFrame : Frame p initial after := action_frame frame ambient saved ram result (nested_covered sp)
    (fun success => published_covered callee sameBuffer success)
  have at34 : Cursor p initial base 34 after := ⟨aFrame, pc⟩
  have afterSP : Gpr.read after .sp = some (stack initial).base := sameSP.trans sp
  have savedBefore (save : Saved) : readWord p before (save.address initial) = save.value values := by
    have same : readWord p before (save.address initial) = readWord p (preparedState p base initial values) (save.address initial) := by
      simp [readWord, Discv5.Action.RISCV64.readWord, same_view memory]
    exact same.trans (prepared_saved_word entry values save)
  have savedAfter := action_preserves_saved values savedBefore result (action_stack_away entry sp)
    (fun success => action_output_away entry callee sameBuffer success)
  have outPointer : ∃ result, Gpr.read after .a0 = some result := by
    unfold Discv5.Action.RISCV64.Result at result
    split at result
    · exact ⟨0, result.1⟩
    · exact ⟨_, result.1⟩
  obtain ⟨out, outReg⟩ := outPointer
  have size : Discv5.Action.RISCV64.size before = 24 := by
    simp [Discv5.Action.RISCV64.size, Discv5.Action.RISCV64.argSize, Gpr.read] at sizeReg ⊢
    rw [sizeReg]
    rfl
  obtain ⟨owned, aligned, apart⟩ := action_payload_grants entry callee sameBuffer size out outReg result
  obtain ⟨t, finishRun, lastFrame, finalPC, finalRA, minimum, state, savedScratch, stackReg, finalResult, zeroMem, patchMem⟩ :=
    finish entry values at34 out (nextDeadline p initial (statePointer p initial)) outReg deadline afterSP
      savedAfter owned aligned apart
  exact ⟨after, trace, t, out, _, completed, result, outReg, finishRun, rfl, lastFrame, finalPC, finalRA, finalResult,
    minimum, state, savedScratch, stackReg, zeroMem, patchMem⟩

end Discv5.Wakeup.RISCV64

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement stack stackPointer)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- The output loan is recovered from the entry memory, not assumed at the call. -/
theorem call_and_return_from_entry {p : Placement} {actual : Nat} {initial before : Machine} {base : Address}
    (entry : FrameEntry p initial base) (values : SavedValues initial)
    (frame : Frame p initial before) (callee : Discv5.Action.RISCV64.Entry p actual before (target base))
    (sp : Gpr.read before .sp = some (stack initial).base)
    (arg : Gpr.read before .a0 = some (scratch initial))
    (scratchReg : Gpr.read before .s10 = some (scratch initial))
    (sizeReg : Gpr.read before .a2 = some 24#64)
    (deadlineReg : Gpr.read before .s0 = some (nextDeadline p initial (statePointer p initial)))
    (resumeReg : before.regs.get? .x1 = some (resume base))
    (memory : before.mem = (preparedState p base initial values).mem)
    (context : (scratch initial).toNat + 24 ≤ 2^64)
    (header : Span (outputLoan p initial) (Discv5.Action.RISCV64.buffer p initial) 8) :
    ∃ after trace t result body, Discv5.Action.RISCV64.Completed (target base) before after trace ∧
      Discv5.Action.RISCV64.Result p before after ∧ Gpr.read after .a0 = some result ∧
      Replay base (link initial) after body t ∧ body = payloadTrace base result ++ restoreTrace base initial ∧
      Frame p initial t ∧ t.regs.get? .PC = some (link initial) ∧ Gpr.read t .ra = some (link initial) ∧ Gpr.read t .a0 = some result ∧
      Gpr.read t .s0 = some values.minimum ∧ Gpr.read t .s1 = some values.state ∧
      Gpr.read t .s10 = some values.scratch ∧ Gpr.read t .sp = some (stackPointer initial) ∧
      (result = 0#64 → t.mem = after.mem) ∧
      (result ≠ 0#64 → t.mem = (Discv5.Bucket.RISCV64.patchWord after (p.physical (result + 16#64))
        (nextDeadline p initial (statePointer p initial))).mem) := by
  exact call_and_return entry values frame callee sp scratchReg sizeReg deadlineReg resumeReg memory
    (action_buffer_unchanged entry values memory context arg header)

end Discv5.Wakeup.RISCV64
