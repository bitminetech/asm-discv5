import Proofs.Discv5OnFindNodeARM64Word

namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags)

def msg_fieldResultTarget (answer : Address) : Site := if (answer == 0#64) then 101 else 11
def msg_fieldResultTrace (base : Address) := [mark base 10]
def msg_fieldResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (msg_fieldResultTarget answer))

theorem msg_fieldResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 10 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (msg_fieldResultTrace initial.pc) (msg_fieldResultState initial.pc answer s) ∧
      Cursor initial (msg_fieldResultTarget answer) (msg_fieldResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[10]! t = (msg_fieldResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 364)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (msg_fieldResultTarget answer))
    rw [test,cur.pc,site_edge _ 10 101 _ rfl,site_edge _ 10 11 _ rfl,msg_fieldResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 10 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def item_uintResultTarget (answer : Address) : Site := if (answer == 0#64) then 101 else 33
def item_uintResultTrace (base : Address) := [mark base 32]
def item_uintResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (item_uintResultTarget answer))

theorem item_uintResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 32 s) (arg : s.readReg64 (.gpr 1) = answer) :
    Replay initial.pc (continuation initial) s (item_uintResultTrace initial.pc) (item_uintResultState initial.pc answer s) ∧
      Cursor initial (item_uintResultTarget answer) (item_uintResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 1) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[32]! t = (item_uintResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 1) == 0#64 then t.setPC (s.pc + 276)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (item_uintResultTarget answer))
    rw [test,cur.pc,site_edge _ 32 101 _ rfl,site_edge _ 32 33 _ rfl,item_uintResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 32 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.OnFindNode.ARM64
