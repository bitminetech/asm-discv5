import Proofs.Discv5NodesPackARM64Seq

namespace Discv5.NodesPack.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags)

private theorem compare_cc (a b : Address) :
    ConditionHolds .CC (compareFlags a b) = decide (a.toNat < b.toNat) := by
  change (!ConditionHolds .CS (compareFlags a b)) = _
  rw [Discv5.ChallengeFind.ARM64.compare_cs]
  by_cases h : a.toNat < b.toNat
  · simp [h,Nat.not_le.mpr h]
  · simp [h,Nat.le_of_not_gt h]

def repeatTarget (lo hi : Address) : Site := if lo.toNat < hi.toNat then 13 else 38
def repeatTrace (base : Address) := [mark base 36,mark base 37]
def retested (base lo hi : Address) (s : State) :=
  (s.setPState (compareFlags lo hi)).setPC (sitePC base (repeatTarget lo hi))

theorem repeat_run {initial s : State} {lo hi : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 36 s) (idx : s.readReg64 (.gpr 22) = lo) (limit : s.readReg64 (.gpr 19) = hi) :
    Replay initial.pc (continuation initial) s (repeatTrace initial.pc) (retested initial.pc lo hi s) ∧
    Cursor initial (repeatTarget lo hi) (retested initial.pc lo hi s) := by
  let t := (s.setPState (compareFlags lo hi)).setPC (sitePC initial.pc 37)
  have step : (program initial.pc).evalInst instructions[36]! s = t := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 19) .LSL 0) s = _
    rw [Discv5.Action.ARM64.compare_gpr,idx,limit]
    change (s.setPState _).setPC (s.pc+4#64) = _
    rw [cur.pc,site_edge _ 36 37 _ rfl]
  have run := retire_at entry 36 cur.image cur.live cur.pc step
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at run
  rw [cur.pc] at run
  have jump : (program initial.pc).evalInst instructions[37]! t = retested initial.pc lo hi s := by
    change (if ConditionHolds .CC (compareFlags lo hi) then t.setPC (sitePC initial.pc 37 + (-96#64))
      else t.setPC (sitePC initial.pc 37 + 4#64)) = _
    rw [compare_cc,site_edge _ 37 13 (-96#64) rfl,site_edge _ 37 38 4#64 rfl]
    by_cases h : lo.toNat < hi.toNat
    · rw [if_pos (by simp [h]), retested, repeatTarget, if_pos h]
      rfl
    · rw [if_neg (by simp [h]), retested, repeatTarget, if_neg h]
      rfl
  have path := retire_at (current := t) entry 37 cur.image cur.live rfl jump
  exact ⟨run.append path,rfl,cur.live,cur.image⟩

end Discv5.NodesPack.ARM64
