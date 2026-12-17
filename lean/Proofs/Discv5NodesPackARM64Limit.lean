import Proofs.Discv5NodesPackARM64Dispatch

namespace Discv5.NodesPack.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags)

def limitTarget (sum : Address) : Site := if 1000 < sum.toNat then 28 else 25
def limitTrace (base : Address) := [mark base 22,mark base 23,mark base 24]
def checked (base sum : Address) (s : State) :=
  let t := update s 9 sum (sitePC base 23)
  (t.setPState (compareFlags sum 1000)).setPC (sitePC base (limitTarget sum))

theorem limit_run {initial s : State} {sum : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 22 s)
    (add : s.readReg64 (.gpr 25) + s.readReg64 (.gpr 1) = sum) :
    Replay initial.pc (continuation initial) s (limitTrace initial.pc) (checked initial.pc sum s) ∧
    Cursor initial (limitTarget sum) (checked initial.pc sum s) := by
  let t := update s 9 sum (sitePC initial.pc 23)
  let u := (t.setPState (compareFlags sum 1000)).setPC (sitePC initial.pc 24)
  have eff : (program initial.pc).evalInst instructions[22]! s =
      (s.writeReg64 (.gpr 9) sum).advancePC := by
    rw [← add]
    exact Discv5.Action.ARM64.add_gpr initial.pc s (.gpr 9) (.gpr 25) .x1
  obtain ⟨a,ct⟩ := cur.reg (j := 23) entry 9 sum eff rfl rfl
  have step : (program initial.pc).evalInst instructions[23]! t = u := by
    change (t.setPState (compareFlags sum 1000)).setPC (sitePC initial.pc 23 + 4#64) = _
    rw [site_edge _ 23 24 _ rfl]
  have b := retire_at (current := t) entry 23 ct.image ct.live ct.pc step
  have jump : (program initial.pc).evalInst instructions[24]! u = checked initial.pc sum s := by
    change (if ConditionHolds .HI (compareFlags sum 1000) then u.setPC (sitePC initial.pc 24 + 16#64)
      else u.setPC (sitePC initial.pc 24 + 4#64)) = _
    rw [Discv5.ChallengeFind.ARM64.compare_hi,site_edge _ 24 28 _ rfl,site_edge _ 24 25 _ rfl]
    change (if decide (1000 < sum.toNat) then _ else _) = _
    by_cases h : 1000 < sum.toNat
    · rw [if_pos (by simp [h]),checked,limitTarget,if_pos h]; rfl
    · rw [if_neg (by simp [h]),checked,limitTarget,if_neg h]; rfl
  have c := retire_at (current := u) entry 24 ct.image ct.live rfl jump
  exact ⟨a.append (b.append c),rfl,cur.live,cur.image⟩

end Discv5.NodesPack.ARM64
