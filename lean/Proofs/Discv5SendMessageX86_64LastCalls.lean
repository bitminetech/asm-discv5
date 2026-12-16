import Proofs.Discv5SendMessageX86_64Flag

namespace Discv5.SendMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def probeTrace (base sp : Address) : List Access :=
  [event base 58,event base 59,event base 60,⟨sitePC base 61,5,none,some (sp-8,8)⟩]

def sendProbe (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := s.regs.r14, rsi := s.regs.r12 + 24, rdx := 4}}
  (t.push .q (sitePC base 62)).setRip (childPC base .random)

theorem send_probe {initial s : Cpu} (entry : SaveEntry initial) (c58 : Cursor initial 58 s)
    (valid : canonical (childPC initial.rip .random) = true) :
    Replay initial.rip (continuation initial) s (probeTrace initial.rip s.regs.rsp) (sendProbe initial.rip s) := by
  obtain ⟨r58,c59⟩ := c58.moveAt (j := 59) entry .rdi .r14 3 rfl rfl
  obtain ⟨r59,c60⟩ := c59.leaAt (j := 60) entry .rsi .r12 24 5 rfl rfl
  obtain ⟨r60,c61⟩ := c60.countAt (j := 61) entry 4 rfl rfl rfl
  have r61 := c61.call (j := 62) entry .random (-8938) rfl rfl rfl valid
  have run := r58.append (r59.append (r60.append (r61)))
  simpa only [sendProbe,movePC,Regs.get,Regs.set] using run

def sendTrace (base sp : Address) : List Access :=
  [event base 76,event base 77,⟨sitePC base 78,5,none,some (sp-8,8)⟩]

def sendSend (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := s.regs.r15, rsi := s.regs.rbp}}
  (t.push .q (sitePC base 79)).setRip (childPC base .send)

theorem send_send {initial s : Cpu} (entry : SaveEntry initial) (c76 : Cursor initial 76 s)
    (valid : canonical (childPC initial.rip .send) = true) :
    Replay initial.rip (continuation initial) s (sendTrace initial.rip s.regs.rsp) (sendSend initial.rip s) := by
  obtain ⟨r76,c77⟩ := c76.moveAt (j := 77) entry .rdi .r15 3 rfl rfl
  obtain ⟨r77,c78⟩ := c77.moveAt (j := 78) entry .rsi .rbp 3 rfl rfl
  have r78 := c78.call (j := 79) entry .send (-3036) rfl rfl rfl valid
  have run := r76.append (r77.append (r78))
  simpa only [sendSend,movePC,Regs.get,Regs.set] using run

end Discv5.SendMessage.X86_64
