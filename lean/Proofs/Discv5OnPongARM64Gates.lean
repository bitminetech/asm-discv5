import Proofs.Discv5OnPongARM64Word

namespace Discv5.OnPong.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags)

def item_uintResultTarget (answer : Address) : Site := if (answer == 0#64) then 92 else 17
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
    change (if s.readReg64 (.gpr 1) == 0#64 then t.setPC (s.pc + 304)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (item_uintResultTarget answer))
    rw [test,cur.pc,site_edge _ 16 92 _ rfl,site_edge _ 16 17 _ rfl,item_uintResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 16 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def request_matchResultTarget (answer : Address) : Site := if (answer == 0#64) then 92 else 27
def request_matchResultTrace (base : Address) := [mark base 26]
def request_matchResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (request_matchResultTarget answer))

theorem request_matchResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 26 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (request_matchResultTrace initial.pc) (request_matchResultState initial.pc answer s) ∧
      Cursor initial (request_matchResultTarget answer) (request_matchResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[26]! t = (request_matchResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 264)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (request_matchResultTarget answer))
    rw [test,cur.pc,site_edge _ 26 92 _ rfl,site_edge _ 26 27 _ rfl,request_matchResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 26 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def msg_field_4ResultTarget (answer : Address) : Site := if (answer == 0#64) then 74 else 32
def msg_field_4ResultTrace (base : Address) := [mark base 31]
def msg_field_4ResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (msg_field_4ResultTarget answer))

theorem msg_field_4Result_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 31 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (msg_field_4ResultTrace initial.pc) (msg_field_4ResultState initial.pc answer s) ∧
      Cursor initial (msg_field_4ResultTarget answer) (msg_field_4ResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[31]! t = (msg_field_4ResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 172)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (msg_field_4ResultTarget answer))
    rw [test,cur.pc,site_edge _ 31 74 _ rfl,site_edge _ 31 32 _ rfl,msg_field_4ResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 31 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def item_uint_6ResultTarget (answer : Address) : Site := if (answer == 0#64) then 74 else 48
def item_uint_6ResultTrace (base : Address) := [mark base 47]
def item_uint_6ResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (item_uint_6ResultTarget answer))

theorem item_uint_6Result_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 47 s) (arg : s.readReg64 (.gpr 1) = answer) :
    Replay initial.pc (continuation initial) s (item_uint_6ResultTrace initial.pc) (item_uint_6ResultState initial.pc answer s) ∧
      Cursor initial (item_uint_6ResultTarget answer) (item_uint_6ResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 1) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[47]! t = (item_uint_6ResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 1) == 0#64 then t.setPC (s.pc + 108)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (item_uint_6ResultTarget answer))
    rw [test,cur.pc,site_edge _ 47 74 _ rfl,site_edge _ 47 48 _ rfl,item_uint_6ResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 47 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def actionResultTarget (answer : Address) : Site := if (answer == 0#64) then 74 else 56
def actionResultTrace (base : Address) := [mark base 55]
def actionResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (actionResultTarget answer))

theorem actionResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 55 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (actionResultTrace initial.pc) (actionResultState initial.pc answer s) ∧
      Cursor initial (actionResultTarget answer) (actionResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[55]! t = (actionResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 76)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (actionResultTarget answer))
    rw [test,cur.pc,site_edge _ 55 74 _ rfl,site_edge _ 55 56 _ rfl,actionResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 55 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def node_findResultTarget (answer : Address) : Site := if (answer == 0#64) then 92 else 82
def node_findResultTrace (base : Address) := [mark base 81]
def node_findResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (node_findResultTarget answer))

theorem node_findResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 81 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (node_findResultTrace initial.pc) (node_findResultState initial.pc answer s) ∧
      Cursor initial (node_findResultTarget answer) (node_findResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[81]! t = (node_findResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 44)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (node_findResultTarget answer))
    rw [test,cur.pc,site_edge _ 81 92 _ rfl,site_edge _ 81 82 _ rfl,node_findResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 81 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.OnPong.ARM64
