import Proofs.Discv5ShellReceiveMacOSArm64SinglePoll

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def pollSign : Instr := .tbz .W32 true .x0 31 132
def pollReady : Instr := .cbz .W32 true .x0 12

theorem poll_test {base stop : Address} {s : State}
    (loaded : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (outside : ∀ i : Slot, sitePC base i.val ≠ stop) (pc : s.pc = sitePC base 176) :
    let result := s.readReg .W32 .x0
    let dest := if result.getLsbD 31 then 209 else if result = 0 then 178 else 180
    ∃ trace, trace.length ≤ 2 ∧ (∀ o ∈ trace, o.read = none ∧ o.write = none) ∧ Segment base stop s trace (s.setPC (sitePC base dest)) := by
  have first := linked_step (stop := stop) loaded running (pc ▸ outside ⟨176, by decide⟩)
    ⟨176, by decide⟩ pc (instruction := pollSign) (by decide +kernel)
  have sign : (linkedProgram base).evalInst pollSign s =
      if (s.readReg .W32 .x0).getLsbD 31 then s.setPC (s.pc + 132) else s.advancePC := by
    simp [pollSign, Program.evalInst, execInstWithSvc, State.readReg, State.readReg32,
      BitVec.zeroExtend, BitVec.truncate]
  rw [sign] at first
  dsimp only
  split
  · rename_i failed
    rw [if_pos failed, pc] at first
    refine ⟨[observe pollSign s], by simp, ?_, ?_⟩
    · intro o m; obtain rfl := List.mem_singleton.mp m; exact ⟨rfl,rfl⟩
    simpa [sitePC, BitVec.add_assoc, BitVec.reduceAdd] using first
  · rename_i ok
    rw [if_neg ok] at first
    have next : s.advancePC.pc = sitePC base 177 := by
      change s.pc + 4#64 = _
      rw [pc]
      simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
    have second := linked_step (s := s.advancePC) (base := base) (stop := stop) loaded running
      (next ▸ outside ⟨177, by decide⟩) ⟨177, by decide⟩ next
      (instruction := pollReady) (by decide +kernel)
    have route : (linkedProgram base).evalInst pollReady s.advancePC =
        s.setPC (sitePC base (if s.readReg .W32 .x0 = 0 then 178 else 180)) := by
      change (if (s.readReg .W32 .x0 == 0#64) != true then _ else _) = _
      split
      · rename_i ready
        have nonzero : s.readReg .W32 .x0 ≠ 0 := by
          intro zero
          rw [zero] at ready
          contradiction
        rw [if_neg nonzero]
        change s.setPC (s.pc + 4#64 + 12#64) = _
        rw [pc]
        simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
      · rename_i idle
        have zero : s.readReg .W32 .x0 = 0 := by simpa using idle
        rw [if_pos zero]
        change s.setPC (s.pc + 4#64 + 4#64) = _
        rw [pc]
        simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
    rw [route] at second
    refine ⟨_,by simp,?_,first.append second⟩
    intro o m
    simp only [List.mem_append,List.mem_singleton] at m
    rcases m with rfl|rfl <;> exact ⟨rfl,rfl⟩

end Discv5.ShellReceive.MacOS.ARM64
