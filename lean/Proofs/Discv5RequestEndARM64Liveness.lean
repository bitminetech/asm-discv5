import Proofs.Discv5RequestEndARM64Threshold

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def liveTestTarget (v : BitVec 8) : Site := if v == 0#8 then 34 else 32
def liveTestState (base : Address) (v : BitVec 8) (s : State) :=
  s.setPC (sitePC base (liveTestTarget v))

private theorem test_zero : ∀ v : BitVec 8,
    (((v.zeroExtend 64).setWidth 32).setWidth 64 == 0#64) = (v == 0#8) := by
  decide +kernel

theorem liveTest_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 31 s) (arg : s.readReg64 (.gpr 10) = v.zeroExtend 64) :
    Replay initial.pc (continuation initial) s [mark initial.pc 31] (liveTestState initial.pc v s) ∧
      Cursor initial (liveTestTarget v) (liveTestState initial.pc v s) := by
  have jump : (program initial.pc).evalInst instructions[31]! s = (liveTestState initial.pc v s) := by
    change (if ((s.readReg64 (.gpr 10)).setWidth 32).setWidth 64 == 0#64
      then s.setPC (s.pc + 12) else s.setPC (s.pc + 4#64)) = _
    rw [arg,test_zero,cur.pc,site_edge _ 31 34 _ rfl,site_edge _ 31 32 _ rfl,liveTestState,liveTestTarget]
    split <;> rfl
  have path := retire_at entry 31 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩
end Discv5.RequestEnd.ARM64
