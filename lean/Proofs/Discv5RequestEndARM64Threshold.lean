import Proofs.Discv5RequestEndARM64Timestamp

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def thresholdJump (v : BitVec 8) := decide (v.toNat + 1 < 3)
def thresholdTarget (v : BitVec 8) : Site := if thresholdJump v then 64 else 34
def thresholdTrace (base : Address) : List Access := [mark base 32,mark base 33]

def thresholdFlags (v : BitVec 8) := (AddWithCarry32 ((raised v).setWidth 32) (~~~3#32) true).2

private theorem thresholdTest : ∀ v : BitVec 8, (!(thresholdFlags v).c) = thresholdJump v := by
  decide +kernel

def thresholdState (base : Address) (v : BitVec 8) (s : State) :=
  (s.setPState (thresholdFlags v)).setPC (sitePC base (thresholdTarget v))

theorem threshold_run {initial s : State} {v : BitVec 8} (entry : SaveEntry initial)
    (cur : Cursor initial 32 s) (arg : s.readReg64 (.gpr 9) = raised v) :
    Replay initial.pc (continuation initial) s (thresholdTrace initial.pc) (thresholdState initial.pc v s) ∧
      Cursor initial (thresholdTarget v) (thresholdState initial.pc v s) := by
  let u := (s.setPState (thresholdFlags v)).setPC (sitePC initial.pc 33)
  have cmp : (program initial.pc).evalInst instructions[32]! s = u := by
    change (s.setPState (AddWithCarry32 ((((s.readReg64 (.gpr 9)).setWidth 32).setWidth 64).setWidth 32)
      (~~~3#32) true).2).setPC (s.pc + 4#64) = _
    rw [cur.pc,arg,site_edge _ 32 33 _ rfl]
    simp [u,thresholdFlags]
  have first := retire_at entry 32 cur.image cur.live cur.pc cmp
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at first
  rw [cur.pc] at first
  have test : (!u.pstate.c) = thresholdJump v := thresholdTest v
  have jump : (program initial.pc).evalInst instructions[33]! u = thresholdState initial.pc v s := by
    change (if !u.pstate.c then u.setPC (sitePC initial.pc 33 + 124)
      else u.setPC (sitePC initial.pc 33 + 4#64)) = u.setPC (sitePC initial.pc (thresholdTarget v))
    rw [test,site_edge _ 33 64 _ rfl,site_edge _ 33 34 _ rfl,thresholdTarget]
    split <;> rfl
  have path := retire_at (current := u) entry 33 cur.image cur.live rfl jump
  exact ⟨first.append path,rfl,cur.live,cur.image⟩

end Discv5.RequestEnd.ARM64
