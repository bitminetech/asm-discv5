import Proofs.Discv5NodesPackARM64Calls

namespace Discv5.NodesPack.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags)

def loopTarget (lo hi : Address) : Site := if hi.toNat ≤ lo.toNat then 28 else 17
def selectTrace (base : Address) := [mark base 15,mark base 16]
def tested (base lo hi : Address) (s : State) :=
  (s.setPState (compareFlags lo hi)).setPC (sitePC base (loopTarget lo hi))

theorem select_run {initial s : State} {lo hi : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 15 s) (idx : s.readReg64 (.gpr 22) = lo) (limit : s.readReg64 (.gpr 19) = hi) :
    Replay initial.pc (continuation initial) s (selectTrace initial.pc) (tested initial.pc lo hi s) ∧
    Cursor initial (loopTarget lo hi) (tested initial.pc lo hi s) := by
  let t := (s.setPState (compareFlags lo hi)).setPC (sitePC initial.pc 16)
  have step : (program initial.pc).evalInst instructions[15]! s = t := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 19) .LSL 0) s = _
    rw [Discv5.Action.ARM64.compare_gpr,idx,limit]
    change (s.setPState _).setPC (s.pc+4#64) = _
    rw [cur.pc,site_edge _ 15 16 _ rfl]
  have run := retire_at entry 15 cur.image cur.live cur.pc step
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at run
  rw [cur.pc] at run
  have jump : (program initial.pc).evalInst instructions[16]! t = tested initial.pc lo hi s := by
    change (if ConditionHolds .CS (compareFlags lo hi) then t.setPC (sitePC initial.pc 16 + 48#64)
      else t.setPC (sitePC initial.pc 16 + 4#64)) = _
    rw [Discv5.ChallengeFind.ARM64.compare_cs,site_edge _ 16 28 48#64 rfl,site_edge _ 16 17 4#64 rfl]
    by_cases h : hi.toNat ≤ lo.toNat
    · rw [if_pos (by simp [h]), tested, loopTarget, if_pos h]
      rfl
    · rw [if_neg (by simp [h]), tested, loopTarget, if_neg h]
      rfl
  have path := retire_at (current := t) entry 16 cur.image cur.live rfl jump
  exact ⟨run.append path,rfl,cur.live,cur.image⟩

end Discv5.NodesPack.ARM64
