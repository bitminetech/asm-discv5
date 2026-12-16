import Proofs.Discv5ReplyARM64Prepare

namespace Discv5.Reply.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def finishCall (base : Address) (s : State) :=
  let t := update s 28 (s.readReg64 .x0) (sitePC base 8)
  (t.writeReg64 .lr (sitePC base 9)).setPC (childPC base .finishMessage)

def sendCall (base : Address) (s : State) :=
  let work := s.readReg64 (.gpr 28)
  let a := update s 0 work (sitePC base 10)
  let b := update a 1 (work+176) (sitePC base 11)
  let c := update b 2 (work+32) (sitePC base 12)
  (c.writeReg64 .lr (sitePC base 13)).setPC (childPC base .send)

def finishEvents (base : Address) := [mark base 7,mark base 8]
def sendEvents (base : Address) := [mark base 9,mark base 10,mark base 11,mark base 12]

variable {initial s : State}

theorem finish_call (entry : SaveEntry initial) (cur : Cursor initial 7 s) :
    Replay initial.pc (continuation initial) s (finishEvents initial.pc) (finishCall initial.pc s) := by
  obtain ⟨p,c⟩ := cur.reg (j := 8) entry 28 (s.readReg64 .x0)
    (move_gpr initial.pc s (.gpr 28) .x0) rfl rfl
  exact p.append (c.call (j := 9) entry .finishMessage (-4032) rfl rfl rfl)

theorem send_call (entry : SaveEntry initial) (cur : Cursor initial 9 s) :
    Replay initial.pc (continuation initial) s (sendEvents initial.pc) (sendCall initial.pc s) := by
  let a := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 10)
  let b := update a 1 (s.readReg64 (.gpr 28)+176) (sitePC initial.pc 11)
  obtain ⟨p,c⟩ := cur.reg (j := 10) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s .x0 (.gpr 28)) rfl rfl
  obtain ⟨q,d⟩ := c.reg (j := 11) entry 1 (s.readReg64 (.gpr 28)+176)
    (add_imm initial.pc a .x1 (.gpr 28) 176) rfl rfl
  obtain ⟨r,e⟩ := d.reg (j := 12) entry 2 (s.readReg64 (.gpr 28)+32)
    (add_imm initial.pc b .x2 (.gpr 28) 32) rfl rfl
  exact p.append (q.append (r.append (e.call (j := 13) entry .send (-3888) rfl rfl rfl)))

end Discv5.Reply.ARM64
