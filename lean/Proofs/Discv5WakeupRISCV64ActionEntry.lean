import Proofs.Discv5WakeupRISCV64Reference
import Proofs.Discv5WakeupRISCV64Invoke

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem reach_action {p : Placement} {s : Machine} {base : Address}
    (entry : FrameEntry p s base) (values : SavedValues s)
    (aligned : Sail.BitVec.access (target base) 0 = 0#1) :
    let ready := preparedState p base s values
    ∃ t, Replay base (link s) s
      (prologueTrace base s ++ [event base 5] ++ computeTrace p ready base (scratch s) (statePointer p s) ++
        [event base 30, event base 31, event base 32, event base 33]) t ∧
      Frame p s t ∧ Gpr.read t .a0 = some (scratch s) ∧ Gpr.read t .a1 = some 6#64 ∧
      Gpr.read t .a2 = some 24#64 ∧ Gpr.read t .s0 = some (nextDeadline p s (statePointer p s)) ∧
      Gpr.read t .s10 = some (scratch s) ∧ Gpr.read t .sp = some (Discv5.Bucket.RISCV64.stack s).base ∧ t.regs.get? .PC = some (target base) ∧
      t.regs.get? .x1 = some (resume base) ∧ t.mem = ready.mem ∧ Gpr.read t .s1 = some (statePointer p s) := by
  obtain ⟨m, compute, cursor, value, scratchReg, stackReg, memory, stateReg⟩ := compute_from_entry entry values
  rw [deadline_prepared entry values] at value
  obtain ⟨t, call, frame, a0, a1, a2, deadline, scratchReg', sp, pc, ra, same, stateSame⟩ :=
    invoke_action entry cursor (scratch s) (nextDeadline p s (statePointer p s)) scratchReg value aligned
  exact ⟨t, by simpa [List.append_assoc] using compute.append call, frame, a0, a1, a2, deadline, scratchReg', sp.trans stackReg, pc, ra,
    same.trans memory, stateSame.trans stateReg⟩

end Discv5.Wakeup.RISCV64
