import Proofs.Discv5ShellReceiveMacOSArm64SampleRun
import Proofs.Discv5ShellReceiveMacOSArm64ClockBranch

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def gapState (base : Address) (s : State) : State :=
  let p := linkedProgram base
  p.evalInst (.bCond .LS 536) (p.evalInst gapSubtract (p.evalInst targetMultiply s))

theorem gap_run {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 32) (outside : ∀ i : Slot, sitePC base i.val ≠ stop) :
    let threshold := s.readReg64 (.gpr 23) * s.readReg64 (.gpr 10)
    let raw := s.readReg64 (.gpr 11)
    let t := gapState base s
    ∃ trace, trace.length = 3 ∧ Segment base stop s trace t ∧ RegisterOnly trace ∧
      t.pc = (if threshold.toNat ≤ raw.toNat then sitePC base 168 else sitePC base 35) ∧
      t.readReg64 (.gpr 11) = threshold - raw ∧
      t.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running := by
  let p := linkedProgram base
  let v := p.evalInst targetMultiply s
  let w := p.evalInst gapSubtract v
  have first := linked_step (stop := stop) image live (pc ▸ outside ⟨32, by decide⟩)
    ⟨32, by decide⟩ pc (instruction := targetMultiply) (by decide +kernel)
  have pc' : v.pc = sitePC base 33 := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have second := linked_step (s := v) (stop := stop) (base := base) image live
    (pc' ▸ outside ⟨33, by decide⟩) ⟨33, by decide⟩ pc'
    (instruction := gapSubtract) (by decide +kernel)
  have pc'' : w.pc = sitePC base 34 := by
    change v.pc + 4#64 = _
    rw [pc']
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have last := linked_step (s := w) (stop := stop) (base := base) image live
    (pc'' ▸ outside ⟨34, by decide⟩) ⟨34, by decide⟩ pc''
    (instruction := .bCond .LS 536) (by decide +kernel)
  obtain ⟨target, diff, num, tick, memory, stack, active⟩ := gap_dispatch base s
  refine ⟨_, rfl, first.append (second.append last), by
    intro o m
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩, ?_, diff, num, tick, memory, stack, active.trans live⟩
  dsimp only [gapState]
  rw [target, pc]
  simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]

end Discv5.ShellReceive.MacOS.ARM64
