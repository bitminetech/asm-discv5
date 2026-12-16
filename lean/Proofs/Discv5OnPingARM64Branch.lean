import Proofs.Discv5OnPingARM64Calls

namespace Discv5.OnPing.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def statusTarget (status : Address) : Site := if status = 0#64 then 33 else 14

def selectTrace (base : Address) := [mark base 13]

def tested (base status : Address) (s : State) := s.setPC (sitePC base (statusTarget status))

theorem select_run {initial s : State} {status : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 13 s) (reg : s.readReg64 .x1 = status) :
    Replay initial.pc (continuation initial) s (selectTrace initial.pc) (tested initial.pc status s) ∧
    Cursor initial (statusTarget status) (tested initial.pc status s) := by
  have step : (program initial.pc).evalInst instructions[13]! s = tested initial.pc status s := by
    change (program initial.pc).evalInst (.cbz .W64 false .x1 80) s = _
    by_cases h : status = 0#64 <;>
      simp [Program.evalInst,execInstWithSvc,State.readReg,reg,h,tested,statusTarget,State.advancePC,
        cur.pc,sitePC,BitVec.add_assoc] <;> rfl
  have path := retire_at entry 13 cur.image cur.live cur.pc step
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.OnPing.ARM64
