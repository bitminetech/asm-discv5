import Proofs.Discv5WakeupRISCV64Callee
import Proofs.Discv5WakeupRISCV64CallReturn

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement stack stackPointer)

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

/-- Replay the complete wrapper and the checked nested action from independent
entry-state memory and platform assumptions. -/
theorem run {p : Placement} {actual : Nat} {initial : Machine} {base : Address}
    (entry : FrameEntry p initial base) (data : CallEntryData p actual initial base)
    (values : SavedValues initial) (aligned : Sail.BitVec.access (target base) 0 = 0#1) :
    let ready := preparedState p base initial values
    ∃ before after actionTrace t result body,
      Replay base (link initial) initial
        (prologueTrace base initial ++ [event base 5] ++
          computeTrace p ready base (scratch initial) (statePointer p initial) ++
          [event base 30, event base 31, event base 32, event base 33]) before ∧
      Frame p initial before ∧ Gpr.read before .sp = some (stack initial).base ∧
      before.regs.get? .x1 = some (resume base) ∧ Gpr.read before .a0 = some (scratch initial) ∧
      Gpr.read before .a1 = some 6#64 ∧ Gpr.read before .a2 = some 24#64 ∧ before.mem = ready.mem ∧
      Discv5.Action.RISCV64.Entry p actual before (target base) ∧
      Discv5.Action.RISCV64.Completed (target base) before after actionTrace ∧
      Discv5.Action.RISCV64.Result p before after ∧ Gpr.read after .a0 = some result ∧
      Replay base (link initial) after body t ∧ body = payloadTrace base result ++ restoreTrace base initial ∧
      Frame p initial t ∧ t.regs.get? .PC = some (link initial) ∧ Gpr.read t .ra = some (link initial) ∧ Gpr.read t .a0 = some result ∧
      Gpr.read t .s0 = some values.minimum ∧ Gpr.read t .s1 = some values.state ∧
      Gpr.read t .s10 = some values.scratch ∧ Gpr.read t .sp = some (stackPointer initial) ∧
      (result = 0#64 → t.mem = after.mem) ∧
      (result ≠ 0#64 → t.mem = (Discv5.Bucket.RISCV64.patchWord after (p.physical (result + 16#64))
        (nextDeadline p initial (statePointer p initial))).mem) := by
  obtain ⟨before, leading, frame, a0, a1, a2, deadline, scratchReg, sp, pc, ra, memory, state⟩ :=
    reach_action entry values aligned
  have actionEntry := callee_entry entry data values frame pc sp a0 a1 a2 deadline state scratchReg ra memory
  obtain ⟨after, trace, t, result, body, action, actionResult, outReg, suffix, bodyEq, finalFrame, finalPC, finalRA,
    finalResult, savedMinimum, savedState, savedScratch, finalSP, zeroMem, patchMem⟩ :=
    call_and_return_from_entry entry values frame actionEntry sp a0 scratchReg a2 deadline ra memory data.contextValid data.header
  exact ⟨before, after, trace, t, result, body, leading, frame, sp, ra, a0, a1, a2, memory, actionEntry, action, actionResult, outReg, suffix, bodyEq,
    finalFrame, finalPC, finalRA, finalResult, savedMinimum, savedState, savedScratch, finalSP, zeroMem, patchMem⟩

end Discv5.Wakeup.RISCV64
