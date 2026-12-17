import Proofs.Discv5RequestEndARM64Word

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags)

def node_findResultTarget (answer : Address) : Site := if (answer == 0#64) then 64 else 18
def node_findResultTrace (base : Address) := [mark base 17]
def node_findResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (node_findResultTarget answer))

theorem node_findResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (node_findResultTrace initial.pc) (node_findResultState initial.pc answer s) ∧
      Cursor initial (node_findResultTarget answer) (node_findResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[17]! t = (node_findResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 188)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (node_findResultTarget answer))
    rw [test,cur.pc,site_edge _ 17 64 _ rfl,site_edge _ 17 18 _ rfl,node_findResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 17 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def candidate_findResultTarget (answer : Address) : Site := if (answer == 0#64) then 61 else 56
def candidate_findResultTrace (base : Address) := [mark base 55]
def candidate_findResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (candidate_findResultTarget answer))

theorem candidate_findResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 55 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (candidate_findResultTrace initial.pc) (candidate_findResultState initial.pc answer s) ∧
      Cursor initial (candidate_findResultTarget answer) (candidate_findResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[55]! t = (candidate_findResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 24)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (candidate_findResultTarget answer))
    rw [test,cur.pc,site_edge _ 55 61 _ rfl,site_edge _ 55 56 _ rfl,candidate_findResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 55 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.RequestEnd.ARM64
