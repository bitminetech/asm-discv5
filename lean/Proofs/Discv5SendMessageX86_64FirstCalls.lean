import Proofs.Discv5SendMessageX86_64Flag

namespace Discv5.SendMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def ivTrace (base sp : Address) : List Access :=
  [event base 13,event base 14,event base 15,⟨sitePC base 16,5,none,some (sp-8,8)⟩]

def sendIv (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := s.regs.r14, rsi := s.regs.r13 + 0, rdx := 16}}
  (t.push .q (sitePC base 17)).setRip (childPC base .random)

theorem send_iv {initial s : Cpu} (entry : SaveEntry initial) (c13 : Cursor initial 13 s)
    (valid : canonical (childPC initial.rip .random) = true) :
    Replay initial.rip (continuation initial) s (ivTrace initial.rip s.regs.rsp) (sendIv initial.rip s) := by
  obtain ⟨r13,c14⟩ := c13.moveAt (j := 14) entry .rdi .r14 3 rfl rfl
  obtain ⟨r14,c15⟩ := c14.leaAt (j := 15) entry .rsi .r13 0 4 rfl rfl
  obtain ⟨r15,c16⟩ := c15.countAt (j := 16) entry 16 rfl rfl rfl
  have r16 := c16.call (j := 17) entry .random (-8731) rfl rfl rfl valid
  have run := r13.append (r14.append (r15.append (r16)))
  simpa only [sendIv,movePC,Regs.get,Regs.set] using run

def sourceTrace (base sp : Address) : List Access :=
  [event base 17,event base 18,event base 19,⟨sitePC base 20,5,none,some (sp-8,8)⟩]

def sendSource (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := s.regs.r13 + 40, rsi := s.regs.r14 + 72, rdx := 32}}
  (t.push .q (sitePC base 21)).setRip (childPC base .copy)

theorem send_source {initial s : Cpu} (entry : SaveEntry initial) (c17 : Cursor initial 17 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s (sourceTrace initial.rip s.regs.rsp) (sendSource initial.rip s) := by
  obtain ⟨r17,c18⟩ := c17.leaAt (j := 18) entry .rdi .r13 40 4 rfl rfl
  obtain ⟨r18,c19⟩ := c18.leaAt (j := 19) entry .rsi .r14 72 4 rfl rfl
  obtain ⟨r19,c20⟩ := c19.countAt (j := 20) entry 32 rfl rfl rfl
  have r20 := c20.call (j := 21) entry .copy (-9357) rfl rfl rfl valid
  have run := r17.append (r18.append (r19.append (r20)))
  simpa only [sendSource,movePC,Regs.get,Regs.set] using run

def findTrace (base sp : Address) : List Access :=
  [event base 21,event base 22,event base 23,⟨sitePC base 24,5,none,some (sp-8,8)⟩]

def sendFind (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := s.regs.r15, rsi := s.regs.rbx, rdx := s.regs.rbp}}
  (t.push .q (sitePC base 25)).setRip (childPC base .find)

theorem send_find {initial s : Cpu} (entry : SaveEntry initial) (c21 : Cursor initial 21 s)
    (valid : canonical (childPC initial.rip .find) = true) :
    Replay initial.rip (continuation initial) s (findTrace initial.rip s.regs.rsp) (sendFind initial.rip s) := by
  obtain ⟨r21,c22⟩ := c21.moveAt (j := 22) entry .rdi .r15 3 rfl rfl
  obtain ⟨r22,c23⟩ := c22.moveAt (j := 23) entry .rsi .rbx 3 rfl rfl
  obtain ⟨r23,c24⟩ := c23.moveAt (j := 24) entry .rdx .rbp 3 rfl rfl
  have r24 := c24.call (j := 25) entry .find (-2539) rfl rfl rfl valid
  have run := r21.append (r22.append (r23.append (r24)))
  simpa only [sendFind,movePC,Regs.get,Regs.set] using run

end Discv5.SendMessage.X86_64
