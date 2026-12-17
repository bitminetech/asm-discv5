import Proofs.Discv5NodesPackX86_64Prepare

namespace Discv5.NodesPack.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {initial s : Cpu}

def recordCall (base : Address) (s : Cpu) :=
  let t := movePC s .rdi (s.regs.r15) (sitePC base 19)
  (t.push .q (sitePC base 20)).setRip (childPC base .record)

def recordEvents (base sp : Address) : List Access :=
  [event base 18,⟨sitePC base 19,5,none,some (sp-8,8)⟩]

theorem record_call (entry : SaveEntry initial) (cur : Cursor initial 18 s)
    (valid : canonical (childPC initial.rip .record) = true) :
    Replay initial.rip (continuation initial) s (recordEvents initial.rip s.regs.rsp) (recordCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 19) entry .rdi .r15 3 rfl rfl
  have jump := c1.call (j := 20) entry .record (-258) rfl rfl rfl valid
  exact r0.append jump

def sendCall (base : Address) (s : Cpu) :=
  (s.push .q (sitePC base 35)).setRip (childPC base .send)

def sendEvents (base sp : Address) : List Access :=
  [⟨sitePC base 34,5,none,some (sp-8,8)⟩]

theorem send_call (entry : SaveEntry initial) (cur : Cursor initial 34 s)
    (valid : canonical (childPC initial.rip .send) = true) :
    Replay initial.rip (continuation initial) s (sendEvents initial.rip s.regs.rsp) (sendCall initial.rip s) := by
  have jump := cur.call (j := 35) entry .send (-265) rfl rfl rfl valid
  exact jump

end Discv5.NodesPack.X86_64
