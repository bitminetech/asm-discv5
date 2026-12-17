import Proofs.Discv5LookupAdvanceARM64Word

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags)

def request_startResultTarget (answer : Address) : Site := if (answer == 0#64) then 61 else 57
def request_startResultTrace (base : Address) := [mark base 56]
def request_startResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (request_startResultTarget answer))

theorem request_startResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 56 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (request_startResultTrace initial.pc) (request_startResultState initial.pc answer s) ∧
      Cursor initial (request_startResultTarget answer) (request_startResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[56]! t = (request_startResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 20)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (request_startResultTarget answer))
    rw [test,cur.pc,site_edge _ 56 61 _ rfl,site_edge _ 56 57 _ rfl,request_startResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 56 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.LookupAdvance.ARM64
