import Proofs.Discv5NodesPackARM64Prepare

namespace Discv5.NodesPack.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State}

def recordCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 21)
  (t.writeReg64 .lr (sitePC base 22)).setPC (childPC base .record)

def recordEvents (base : Address) : List Access :=
  [mark base 20,mark base 21]

theorem record_call (entry : SaveEntry initial) (cur : Cursor initial 20 s) :
    Replay initial.pc (continuation initial) s (recordEvents initial.pc) (recordCall initial.pc s) := by
  obtain ⟨r0,c1⟩ := cur.reg (j := 21) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  have jump := c1.call (j := 22) entry .record (-292) rfl rfl rfl
  exact r0.append jump

def sendCall (base : Address) (s : State) :=
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC base 31)
  let u := update t 1 (t.readReg64 (.gpr 24)) (sitePC base 32)
  let v := update u 2 (u.readReg64 (.gpr 22)) (sitePC base 33)
  let w := update v 3 (v.readReg64 (.gpr 21)) (sitePC base 34)
  let z := update w 4 (w.readReg64 (.gpr 25)) (sitePC base 35)
  (z.writeReg64 .lr (sitePC base 36)).setPC (childPC base .send)

def sendEvents (base : Address) : List Access :=
  [mark base 30,mark base 31,mark base 32,mark base 33,mark base 34,mark base 35]

theorem send_call (entry : SaveEntry initial) (cur : Cursor initial 30 s) :
    Replay initial.pc (continuation initial) s (sendEvents initial.pc) (sendCall initial.pc s) := by
  let t := update s 0 (s.readReg64 (.gpr 28)) (sitePC initial.pc 31)
  let u := update t 1 (t.readReg64 (.gpr 24)) (sitePC initial.pc 32)
  let v := update u 2 (u.readReg64 (.gpr 22)) (sitePC initial.pc 33)
  let w := update v 3 (v.readReg64 (.gpr 21)) (sitePC initial.pc 34)
  obtain ⟨r0,c1⟩ := cur.reg (j := 31) entry 0 (s.readReg64 (.gpr 28))
    (move_gpr initial.pc s (.gpr 0) (.gpr 28)) rfl rfl
  obtain ⟨r1,c2⟩ := c1.reg (j := 32) entry 1 (t.readReg64 (.gpr 24))
    (move_gpr initial.pc t (.gpr 1) (.gpr 24)) rfl rfl
  obtain ⟨r2,c3⟩ := c2.reg (j := 33) entry 2 (u.readReg64 (.gpr 22))
    (move_gpr initial.pc u (.gpr 2) (.gpr 22)) rfl rfl
  obtain ⟨r3,c4⟩ := c3.reg (j := 34) entry 3 (v.readReg64 (.gpr 21))
    (move_gpr initial.pc v (.gpr 3) (.gpr 21)) rfl rfl
  obtain ⟨r4,c5⟩ := c4.reg (j := 35) entry 4 (w.readReg64 (.gpr 25))
    (move_gpr initial.pc w (.gpr 4) (.gpr 25)) rfl rfl
  have jump := c5.call (j := 36) entry .send (-316) rfl rfl rfl
  exact r0.append (r1.append (r2.append (r3.append (r4.append jump))))

end Discv5.NodesPack.ARM64
