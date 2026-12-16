import Proofs.Discv5SendMessageX86_64Flag

namespace Discv5.SendMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def countTrace (base sp : Address) : List Access :=
  [event base 34,event base 35,⟨sitePC base 36,5,none,some (sp-8,8)⟩]

def sendCount (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := s.regs.r13 + 16, rdx := 4}}
  (t.push .q (sitePC base 37)).setRip (childPC base .storeBE)

theorem send_count {initial s : Cpu} (entry : SaveEntry initial) (c34 : Cursor initial 34 s)
    (valid : canonical (childPC initial.rip .storeBE) = true) :
    Replay initial.rip (continuation initial) s (countTrace initial.rip s.regs.rsp) (sendCount initial.rip s) := by
  obtain ⟨r34,c35⟩ := c34.leaAt (j := 35) entry .rdi .r13 16 4 rfl rfl
  obtain ⟨r35,c36⟩ := c35.countAt (j := 36) entry 4 rfl rfl rfl
  have r36 := c36.call (j := 37) entry .storeBE (-9242) rfl rfl rfl valid
  have run := r34.append (r35.append (r36))
  simpa only [sendCount,movePC,Regs.get,Regs.set] using run

def suffixTrace (base sp : Address) : List Access :=
  [event base 37,event base 38,event base 39,⟨sitePC base 40,5,none,some (sp-8,8)⟩]

def sendSuffix (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := s.regs.r14, rsi := s.regs.r13 + 20, rdx := 8}}
  (t.push .q (sitePC base 41)).setRip (childPC base .random)

theorem send_suffix {initial s : Cpu} (entry : SaveEntry initial) (c37 : Cursor initial 37 s)
    (valid : canonical (childPC initial.rip .random) = true) :
    Replay initial.rip (continuation initial) s (suffixTrace initial.rip s.regs.rsp) (sendSuffix initial.rip s) := by
  obtain ⟨r37,c38⟩ := c37.moveAt (j := 38) entry .rdi .r14 3 rfl rfl
  obtain ⟨r38,c39⟩ := c38.leaAt (j := 39) entry .rsi .r13 20 4 rfl rfl
  obtain ⟨r39,c40⟩ := c39.countAt (j := 40) entry 8 rfl rfl rfl
  have r40 := c40.call (j := 41) entry .random (-8827) rfl rfl rfl valid
  have run := r37.append (r38.append (r39.append (r40)))
  simpa only [sendSuffix,movePC,Regs.get,Regs.set] using run

def nonceTrace (base sp : Address) : List Access :=
  [event base 46,event base 47,event base 48,⟨sitePC base 49,5,none,some (sp-8,8)⟩]

def sendNonce (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := s.regs.r14, rsi := s.regs.r13 + 16, rdx := 12}}
  (t.push .q (sitePC base 50)).setRip (childPC base .random)

theorem send_nonce {initial s : Cpu} (entry : SaveEntry initial) (c46 : Cursor initial 46 s)
    (valid : canonical (childPC initial.rip .random) = true) :
    Replay initial.rip (continuation initial) s (nonceTrace initial.rip s.regs.rsp) (sendNonce initial.rip s) := by
  obtain ⟨r46,c47⟩ := c46.moveAt (j := 47) entry .rdi .r14 3 rfl rfl
  obtain ⟨r47,c48⟩ := c47.leaAt (j := 48) entry .rsi .r13 16 4 rfl rfl
  obtain ⟨r48,c49⟩ := c48.countAt (j := 49) entry 12 rfl rfl rfl
  have r49 := c49.call (j := 50) entry .random (-8867) rfl rfl rfl valid
  have run := r46.append (r47.append (r48.append (r49)))
  simpa only [sendNonce,movePC,Regs.get,Regs.set] using run

end Discv5.SendMessage.X86_64
