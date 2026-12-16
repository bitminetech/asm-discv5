import Proofs.Discv5OnTalkReqARM64Prepare

namespace Discv5.OnTalkReq.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def finishCall (base : Address) (s : State) :=
  let t := update s 28 (s.readReg64 .x0) (sitePC base 8)
  (t.writeReg64 .lr (sitePC base 9)).setPC (childPC base .identifier)

def finishEvents (base : Address) := [mark base 7,mark base 8]

variable {initial s : State}

theorem finish_call (entry : SaveEntry initial) (cur : Cursor initial 7 s) :
    Replay initial.pc (continuation initial) s (finishEvents initial.pc) (finishCall initial.pc s) := by
  obtain ⟨p,c⟩ := cur.reg (j := 8) entry 28 (s.readReg64 .x0)
    (move_gpr initial.pc s (.gpr 28) .x0) rfl rfl
  exact p.append (c.call (j := 9) entry .identifier (-272) rfl rfl rfl)

end Discv5.OnTalkReq.ARM64
