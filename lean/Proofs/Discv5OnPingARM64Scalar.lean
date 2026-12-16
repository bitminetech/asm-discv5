import Proofs.Discv5OnPingARM64Read

namespace Discv5.OnPing.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : State} {work state seq endpoint port : Address}

def sequenceCall (base state seq : Address) (s : State) :=
  let t := update s 9 state (sitePC base 18)
  let u := update t 1 seq (sitePC base 19)
  (u.writeReg64 .lr (sitePC base 20)).setPC (childPC base .scalar)

def sequenceEvents (base work state : Address) : List Access :=
  [⟨sitePC base 17,some (work+8#64,8),none⟩,⟨sitePC base 18,some (state+104#64,8),none⟩,mark base 19]

theorem sequence_call (entry : SaveEntry initial) (cur : Cursor initial 17 s)
    (arg : s.readReg64 (.gpr 28) = work)
    (grant0 : s.mem.canRead (work+8#64) 8 = true)
    (word0 : s.mem.read64 (work+8#64) = state)
    (grant1 : s.mem.canRead (state+104#64) 8 = true)
    (word1 : s.mem.read64 (state+104#64) = seq) :
    Replay initial.pc (continuation initial) s (sequenceEvents initial.pc work state)
      (sequenceCall initial.pc state seq s) := by
  obtain ⟨r0,c1⟩ := cur.readAt (j := 18) entry 9 28 8 work state
    rfl rfl arg grant0 word0
  obtain ⟨r1,c2⟩ := c1.readAt (j := 19) entry 1 9 104 state seq
    rfl rfl rfl grant1 word1
  have jump := c2.call (j := 20) entry .scalar (-13100) rfl rfl rfl
  exact r0.append (r1.append jump)

def portCall (base port : Address) (s : State) :=
  let t := update s 1 port (sitePC base 28)
  (t.writeReg64 .lr (sitePC base 29)).setPC (childPC base .scalar)

def portEvents (base endpoint : Address) : List Access :=
  [⟨sitePC base 27,some (endpoint+0#64,8),none⟩,mark base 28]

theorem port_call (entry : SaveEntry initial) (cur : Cursor initial 27 s)
    (arg : s.readReg64 (.gpr 20) = endpoint)
    (grant0 : s.mem.canRead (endpoint+0#64) 8 = true)
    (word0 : s.mem.read64 (endpoint+0#64) = port) :
    Replay initial.pc (continuation initial) s (portEvents initial.pc endpoint)
      (portCall initial.pc port s) := by
  obtain ⟨r0,c1⟩ := cur.readAt (j := 28) entry 1 20 0 endpoint port
    rfl rfl arg grant0 word0
  have jump := c1.call (j := 29) entry .scalar (-13136) rfl rfl rfl
  exact r0.append jump

end Discv5.OnPing.ARM64
