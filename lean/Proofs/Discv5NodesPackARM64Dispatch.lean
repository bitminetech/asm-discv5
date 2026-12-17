import Proofs.Discv5NodesPackARM64More

namespace Discv5.NodesPack.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def dispatchTarget (send : Address) : Site := if send = 0#64 then 36 else 30
def dispatchTrace (base : Address) := [mark base 29]
def dispatch (base send : Address) (s : State) := s.setPC (sitePC base (dispatchTarget send))

theorem dispatch_run {initial s : State} {send : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 29 s) (mode : s.readReg64 (.gpr 20) = send) :
    Replay initial.pc (continuation initial) s (dispatchTrace initial.pc) (dispatch initial.pc send s) ∧
    Cursor initial (dispatchTarget send) (dispatch initial.pc send s) := by
  have eff : (program initial.pc).evalInst instructions[29]! s = dispatch initial.pc send s := by
    change (program initial.pc).evalInst (.cbz .W64 false (.gpr 20) 28) s = _
    simp only [Program.evalInst,execInstWithSvc,State.readReg,mode,dispatch,dispatchTarget]
    by_cases h : send = 0#64
    · simp [h,cur.pc,site_edge _ 29 36 28#64 rfl]
    · simp [h,State.advancePC,cur.pc,site_edge _ 29 30 4#64 rfl]
      rfl
  have run := retire_at entry 29 cur.image cur.live cur.pc eff
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at run
  rw [cur.pc] at run
  exact ⟨run,rfl,cur.live,cur.image⟩

end Discv5.NodesPack.ARM64
