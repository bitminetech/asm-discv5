import Proofs.Discv5ShellReceiveMacOSArm64ClockBranch

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def firstGuardTarget (params : ClockInputs) (deadline sample : Address) : Nat :=
  if params.high.toNat < deadline.toNat then 166
  else if deadline.toNat ≤ sample.toNat then 168 else 23

theorem first_guard_run {base stop : Address} {s : State} (params : ClockInputs)
    (deadline sample : Address)
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (outside : ∀ i : Slot, sitePC base i.val ≠ stop) (pc : s.pc = sitePC base 19)
    (high : s.readReg64 (.gpr 9) = params.high)
    (due : s.readReg64 (.gpr 23) = deadline)
    (now : s.readReg64 (.gpr 22) = sample) :
    ∃ t trace, trace.length ≤ 4 ∧ Segment base stop s trace t ∧ RegisterOnly trace ∧
      t.pc = sitePC base (firstGuardTarget params deadline sample) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.regs = s.regs := by
  let v := guardState base s 23 9 .HI 584
  obtain ⟨first, count, prefixRun, quiet, active, memory, stack, regs, reached⟩ :=
    guard_segment image running outside ⟨19, by decide⟩ ⟨20, by decide⟩ rfl pc
      23 9 .HI 584 (by decide +kernel) (by decide +kernel)
  rw [compare_unsigned_hi, high, due, pc] at reached
  by_cases beyond : params.high.toNat < deadline.toNat
  · refine ⟨v, first, by omega, prefixRun, quiet, ?_, active, memory, stack, regs⟩
    simp only [firstGuardTarget, if_pos beyond]
    rw [reached]
    simp [beyond, sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have next : v.pc = sitePC base 21 := by
    unfold v
    rw [reached]
    simp [beyond, sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have loaded : Loaded Linked.words base v.mem := by
    change v.mem = _ at memory
    rwa [memory]
  obtain ⟨second, length, suffixRun, quiet', active', memory', stack', regs', target⟩ :=
    guard_segment loaded active outside ⟨21, by decide⟩ ⟨22, by decide⟩ rfl next
      23 22 .LS 584 (by decide +kernel) (by decide +kernel)
  refine ⟨_, _, ?_, prefixRun.append suffixRun, quiet.append quiet', ?_, active', memory'.trans memory,
    stack'.trans stack, regs'.trans regs⟩
  · rw [List.length_append, count, length]
    decide
  · have stillDue : v.readReg64 (.gpr 23) = deadline := by
      change v.regs.read 23 = _
      change v.regs = _ at regs
      rw [regs]; exact due
    have stillNow : v.readReg64 (.gpr 22) = sample := by
      change v.regs.read 22 = _
      change v.regs = _ at regs
      rw [regs]; exact now
    rw [target, compare_unsigned_ls, stillDue, stillNow, next]
    by_cases past : deadline.toNat ≤ sample.toNat <;>
      simp [firstGuardTarget, beyond, past, sitePC, BitVec.add_assoc, BitVec.reduceAdd]

end Discv5.ShellReceive.MacOS.ARM64
