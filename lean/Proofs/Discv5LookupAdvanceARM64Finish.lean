import Proofs.Discv5LookupAdvanceARM64Emit

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def outstandingNext (active held : Address) : Site :=
  if !((active ||| held) == 0#64) then 71 else 66

def outstandingTrace (base : Address) := [mark base 64,mark base 65]
def outstandingState (base active held : Address) (s : State) :=
  update s 9 (active ||| held) (sitePC base (outstandingNext active held))

theorem outstanding_run {initial s : State} {active held : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 64 s) (a : s.readReg64 (.gpr 20) = active)
    (h : s.readReg64 (.gpr 23) = held) :
    Replay initial.pc (continuation initial) s (outstandingTrace initial.pc) (outstandingState initial.pc active held s) ∧
      Cursor initial (outstandingNext active held) (outstandingState initial.pc active held s) := by
  let t := update s 9 (active ||| held) (sitePC initial.pc 65)
  have op : (program initial.pc).evalInst instructions[64]! s =
      (s.writeReg64 (.gpr 9) (active ||| held)).advancePC := by
    change (s.writeReg64 (.gpr 9) (s.readReg64 (.gpr 20) |||
      (s.readReg64 (.gpr 23) <<< (0 : Nat)))).advancePC = _
    rw [BitVec.shiftLeft_zero,a,h]
  obtain ⟨start,ct⟩ := cur.reg (j := 65) entry 9 _ op rfl rfl
  have jump : (program initial.pc).evalInst instructions[65]! t = outstandingState initial.pc active held s := by
    have ne (b : Bool) : (b != true) = !b := by cases b <;> rfl
    change (if ((active ||| held) == 0#64) != true then t.setPC (sitePC initial.pc 65 + 24)
      else t.setPC (sitePC initial.pc 65 + 4#64)) = _
    rw [ne,site_edge _ 65 71 _ rfl,site_edge _ 65 66 _ rfl]
    unfold outstandingState outstandingNext
    split <;> rfl
  have branch := retire_at (current := t) entry 65 ct.image ct.live ct.pc jump
  exact ⟨start.append branch,rfl,ct.live,ct.image⟩

end Discv5.LookupAdvance.ARM64
