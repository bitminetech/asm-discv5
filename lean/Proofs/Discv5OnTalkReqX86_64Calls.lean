import Proofs.Discv5OnTalkReqX86_64Prepare

namespace Discv5.OnTalkReq.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def finishCall (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with r15 := s.regs.rdi}}
  (t.push .q (sitePC base 9)).setRip (childPC base .identifier)

def finishEvents (base sp : Address) : List Access :=
  [event base 7,⟨sitePC base 8,5,none,some (sp-8,8)⟩]


variable {initial s : Cpu}

theorem finish_call (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (valid : canonical (childPC initial.rip .identifier) = true) :
    Replay initial.rip (continuation initial) s (finishEvents initial.rip s.regs.rsp)
      (finishCall initial.rip s) := by
  obtain ⟨p,c⟩ := cur.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  have q := c.call (j := 9) entry .identifier (-230) rfl rfl rfl valid
  simpa only [finishCall,movePC,Regs.get,Regs.set] using p.append q

end Discv5.OnTalkReq.X86_64
