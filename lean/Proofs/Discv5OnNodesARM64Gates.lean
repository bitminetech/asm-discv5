import Proofs.Discv5OnNodesARM64Word

namespace Discv5.OnNodes.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags)

def item_uintResultTarget (answer : Address) : Site := if (answer == 0#64) then 111 else 17
def item_uintResultTrace (base : Address) := [mark base 16]
def item_uintResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (item_uintResultTarget answer))

theorem item_uintResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 16 s) (arg : s.readReg64 (.gpr 1) = answer) :
    Replay initial.pc (continuation initial) s (item_uintResultTrace initial.pc) (item_uintResultState initial.pc answer s) ∧
      Cursor initial (item_uintResultTarget answer) (item_uintResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 1) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[16]! t = (item_uintResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 1) == 0#64 then t.setPC (s.pc + 380)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (item_uintResultTarget answer))
    rw [test,cur.pc,site_edge _ 16 111 _ rfl,site_edge _ 16 17 _ rfl,item_uintResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 16 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def msg_field_2ResultTarget (answer : Address) : Site := if (answer == 0#64) then 111 else 22
def msg_field_2ResultTrace (base : Address) := [mark base 21]
def msg_field_2ResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (msg_field_2ResultTarget answer))

theorem msg_field_2Result_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 21 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (msg_field_2ResultTrace initial.pc) (msg_field_2ResultState initial.pc answer s) ∧
      Cursor initial (msg_field_2ResultTarget answer) (msg_field_2ResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[21]! t = (msg_field_2ResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 360)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (msg_field_2ResultTarget answer))
    rw [test,cur.pc,site_edge _ 21 111 _ rfl,site_edge _ 21 22 _ rfl,msg_field_2ResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 21 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def request_matchResultTarget (answer : Address) : Site := if (answer == 0#64) then 111 else 35
def request_matchResultTrace (base : Address) := [mark base 34]
def request_matchResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (request_matchResultTarget answer))

theorem request_matchResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 34 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (request_matchResultTrace initial.pc) (request_matchResultState initial.pc answer s) ∧
      Cursor initial (request_matchResultTarget answer) (request_matchResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[34]! t = (request_matchResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 308)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (request_matchResultTarget answer))
    rw [test,cur.pc,site_edge _ 34 111 _ rfl,site_edge _ 34 35 _ rfl,request_matchResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 34 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.OnNodes.ARM64
