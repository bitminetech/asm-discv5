import Proofs.Discv5TimersARM64Word

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags)

def request_startResultTarget (answer : Address) : Site := if (answer == 0#64) then 67 else 62
def request_startResultTrace (base : Address) := [mark base 61]
def request_startResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (request_startResultTarget answer))

theorem request_startResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 61 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (request_startResultTrace initial.pc) (request_startResultState initial.pc answer s) ∧
      Cursor initial (request_startResultTarget answer) (request_startResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[61]! t = (request_startResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 24)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (request_startResultTarget answer))
    rw [test,cur.pc,site_edge _ 61 67 _ rfl,site_edge _ 61 62 _ rfl,request_startResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 61 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.Timers.ARM64
