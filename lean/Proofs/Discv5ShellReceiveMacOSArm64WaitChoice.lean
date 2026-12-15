import Proofs.Discv5ShellReceiveMacOSArm64DeadlineDispatch

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSWait (WaitPlan)

def pollTimeout : WaitPlan → Address
  | .immediate => 0
  | _ => 0xffffffff

theorem poll_choice {base stop : Address} {s : State} {mode : WaitPlan}
    (loaded : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (outside : ∀ i : Slot, sitePC base i.val ≠ stop)
    (target : WaitTarget base s mode) (single : mode = .immediate ∨ mode = .infinite) :
    ∃ v trace, trace.length ≤ 2 ∧ Segment base stop s trace v ∧
      v.pc = sitePC base 169 ∧ v.readReg64 .x2 = pollTimeout mode ∧
      v.status = .Running ∧ v.sp = s.sp ∧ v.mem = s.mem ∧ Kept s v := by
  rcases single with rfl | rfl
  · change s.pc = sitePC base 168 at target
    have step := linked_step (stop := stop) loaded running
      (target ▸ outside ⟨168, by decide⟩) ⟨168, by decide⟩ target
      (instruction := .moveWide .W32 .MOVZ .x2 0 0) (by decide +kernel)
    refine ⟨_, _, by simp, step, ?_, rfl, running, rfl, rfl, ⟨rfl,rfl,rfl⟩⟩
    change s.pc + 4#64 = _
    rw [target]
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  · change s.pc = sitePC base 166 at target
    let ins := Instr.moveWide .W32 .MOVN .x2 0 0
    let u := (linkedProgram base).evalInst ins s
    have step := linked_step (stop := stop) loaded running
      (target ▸ outside ⟨166, by decide⟩) ⟨166, by decide⟩ target
      (instruction := ins) (by decide +kernel)
    have next : u.pc = sitePC base 167 := by
      change s.pc + 4#64 = _
      rw [target]
      simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
    have jump := linked_step (s := u) (base := base) (stop := stop) loaded running
      (next ▸ outside ⟨167, by decide⟩) ⟨167, by decide⟩ next
      (instruction := .b 8) (by decide +kernel)
    refine ⟨_, _, by simp, step.append jump, ?_, ?_, running, rfl, rfl, ⟨rfl,rfl,rfl⟩⟩
    · change u.pc + 8#64 = _
      rw [next]
      simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
    · simp [u, ins, Program.evalInst, execInstWithSvc, execMoveWide, State.advancePC,
        State.setPC, State.readReg64, RegFile.read, RegFile.write, State.writeReg,
        State.writeReg64, pollTimeout]

end Discv5.ShellReceive.MacOS.ARM64
