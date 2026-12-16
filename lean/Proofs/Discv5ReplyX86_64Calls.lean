import Proofs.Discv5ReplyX86_64Prepare

namespace Discv5.Reply.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def finishCall (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with r15 := s.regs.rdi}}
  (t.push .q (sitePC base 9)).setRip (childPC base .finishMessage)

def sendCall (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with
    rdi := s.regs.r15, rsi := s.regs.r15 + 176, rdx := s.regs.r15 + 32}}
  (t.push .q (sitePC base 13)).setRip (childPC base .send)

def finishEvents (base sp : Address) : List Access :=
  [event base 7,⟨sitePC base 8,5,none,some (sp-8,8)⟩]

def sendEvents (base sp : Address) : List Access :=
  [event base 9,event base 10,event base 11,⟨sitePC base 12,5,none,some (sp-8,8)⟩]

variable {initial s : Cpu}

theorem finish_call (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (valid : canonical (childPC initial.rip .finishMessage) = true) :
    Replay initial.rip (continuation initial) s (finishEvents initial.rip s.regs.rsp)
      (finishCall initial.rip s) := by
  obtain ⟨p,c⟩ := cur.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  have q := c.call (j := 9) entry .finishMessage (-3430) rfl rfl rfl valid
  simpa only [finishCall,movePC,Regs.get,Regs.set] using p.append q

theorem send_call (entry : SaveEntry initial) (cur : Cursor initial 9 s)
    (valid : canonical (childPC initial.rip .send) = true) :
    Replay initial.rip (continuation initial) s (sendEvents initial.rip s.regs.rsp)
      (sendCall initial.rip s) := by
  obtain ⟨p,c⟩ := cur.moveAt (j := 10) entry .rdi .r15 3 rfl rfl
  obtain ⟨q,d⟩ := c.leaAt (j := 11) entry .rsi .r15 176 7 rfl rfl
  obtain ⟨r,e⟩ := d.leaAt (j := 12) entry .rdx .r15 32 4 rfl rfl
  have f := e.call (j := 13) entry .send (-3305) rfl rfl rfl valid
  simpa only [sendCall,movePC,Regs.get,Regs.set] using p.append (q.append (r.append f))

end Discv5.Reply.X86_64
