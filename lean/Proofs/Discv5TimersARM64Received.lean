import Proofs.Discv5TimersARM64Deadlines
namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def answerCode (v : BitVec 8) : Address := if v == 0#8 then 0 else 1

def receivedFlags (v : BitVec 8) := (AddWithCarry32 (v.zeroExtend 32) (~~~0#32) true).2

private theorem receivedTest : ∀ v : BitVec 8, (receivedFlags v).z = (v == 0#8) := by
  decide +kernel

def receivedState (base : Address) (v : BitVec 8) (s : State) :=
  let u := (s.setPState (receivedFlags v)).setPC (sitePC base 23)
  update u 2 (answerCode v) (sitePC base 24)

theorem received_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 22 s) (arg : s.readReg64 (.gpr 9) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s [mark initial.pc 22, mark initial.pc 23]
      (receivedState initial.pc v s) ∧ Cursor initial 24 (receivedState initial.pc v s) := by
  let u := (s.setPState (receivedFlags v)).setPC (sitePC initial.pc 23)
  have cmp : (program initial.pc).evalInst instructions[22]! s = u := by
    change (s.setPState (AddWithCarry32 ((((s.readReg64 (.gpr 9)).setWidth 32).setWidth 64).setWidth 32)
      (~~~0#32) true).2).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 22 23 _ rfl]
    simp [u,receivedFlags,BitVec.zeroExtend,BitVec.setWidth_setWidth]
  have first := retire_at entry 22 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have ct : Cursor initial 23 u := ⟨rfl,cur.live,cur.image⟩
  have test : u.pstate.z = (v == 0#8) := receivedTest v
  have op : (program initial.pc).evalInst instructions[23]! u =
      (u.writeReg64 (.gpr 2) (answerCode v)).advancePC := by
    change (u.writeReg64 (.gpr 2) (if u.pstate.z then 0#64 else 1#64)).advancePC = _
    rw [test]
    rfl
  obtain ⟨second,after⟩ := ct.reg (j := 24) entry 2 (answerCode v) op rfl rfl
  exact ⟨first.append second,after⟩

end Discv5.Timers.ARM64
