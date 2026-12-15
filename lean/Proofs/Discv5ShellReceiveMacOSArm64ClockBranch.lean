import Proofs.Discv5ShellReceiveMacOSArm64HorizonRun

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def guardState (base : Address) (s : State) (lhs rhs : BitVec 5) (cond : CondCode)
    (off : Address) :=
  (linkedProgram base).evalInst (.bCond cond off)
    ((linkedProgram base).evalInst (clockCompare lhs rhs) s)

theorem guard_segment {base stop : Address} {s : State}
    (image : Loaded Linked.words base s.mem) (running : s.status = .Running)
    (outside : ∀ i : Slot, sitePC base i.val ≠ stop)
    (i j : Slot) (stride : j.val = i.val + 1) (pc : s.pc = sitePC base i.val)
    (lhs rhs : BitVec 5) (cond : CondCode) (off : Address)
    (cmp : decode Linked.words[i.val] = some (clockCompare lhs rhs))
    (jump : decode Linked.words[j.val] = some (.bCond cond off)) :
    let t := guardState base s lhs rhs cond off
    ∃ trace, trace.length = 2 ∧ Segment base stop s trace t ∧ RegisterOnly trace ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.regs = s.regs ∧
      t.pc = (if ConditionHolds cond (AddWithCarry64 (s.readReg64 (.gpr lhs))
          (~~~(s.readReg64 (.gpr rhs))) true).2 then s.pc + (4 + off) else s.pc + 8) := by
  let v := (linkedProgram base).evalInst (clockCompare lhs rhs) s
  have effect : v = (s.setPState (AddWithCarry64 (s.readReg64 (.gpr lhs))
      (~~~(s.readReg64 (.gpr rhs))) true).2).advancePC := by
    simp [v, clockCompare, Program.evalInst, execInstWithSvc, evalAddSub, State.readReg,
      shiftVal, shift64, State.writeReg, State.writeReg64, BitVec.shiftLeft_zero]
  have next : v.pc = sitePC base j.val := by
    rw [effect]
    change s.pc + 4#64 = _
    rw [pc, stride]
    simp [sitePC, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have first := linked_step (stop := stop) image running (pc ▸ outside i) i pc cmp
  have loaded : Loaded Linked.words base v.mem := by rw [effect]; exact image
  have active : v.status = .Running := by rw [effect]; exact running
  have second := linked_step (stop := stop) loaded active (next ▸ outside j) j next jump
  refine ⟨_, rfl, first.append second, by
    intro o m
    simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩, ?_⟩
  dsimp only [guardState]
  rw [branch_after_compare]
  exact ⟨running,rfl,rfl,rfl,rfl⟩

end Discv5.ShellReceive.MacOS.ARM64
