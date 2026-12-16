import Proofs.Discv5NodesRecordX86_64SelfLoan

import Proofs.Discv5ChallengeFindX86_64Data

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.ChallengeFind.X86_64 (testRax)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def identifierTrace (l : Layout) (base : Address) : List Access :=
  [event base 69,event base 70,event base 71,event base 72,⟨sitePC base 73,5,none,some (l.childSP,8)⟩]

def sendIdentifier (l : Layout) (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with r13 := l.view.base, rdi := l.view.base, rsi := l.output.base, rdx := 32}}
  (t.push .q (sitePC base 74)).setRip (childPC base .copy)

theorem send_identifier {initial s : Cpu} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 69 s)
    (work : s.regs.r15 = l.workspace.base)
    (sp : s.regs.rsp = l.saved.base) (target : l.target = .x86_64)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s (identifierTrace l initial.rip) (sendIdentifier l initial.rip s) := by
  obtain ⟨r69,c70⟩ := cursor.leaAt (j := 70) entry .r13 .r15 13168 7 rfl rfl
  obtain ⟨r70,c71⟩ := c70.moveAt (j := 71) entry .rdi .r13 3 rfl rfl
  obtain ⟨r71,c72⟩ := c71.leaAt (j := 72) entry .rsi .r15 2264 7 rfl rfl
  obtain ⟨r72,c73⟩ := c72.countAt (j := 73) entry 32 rfl rfl rfl
  have r73 := c73.call (j := 74) entry .copy (-14306) rfl rfl rfl valid
  have full := r69.append (r70.append (r71.append (r72.append r73)))
  have link : s.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [target] at eq
    rw [sp]
    exact eq
  simp only [sendIdentifier,movePC,Regs.get,Regs.set,work] at full ⊢
  rw [link] at full
  exact full

def keyTrace (l : Layout) (base : Address) : List Access :=
  [event base 74,event base 75,event base 76,⟨sitePC base 77,5,none,some (l.childSP,8)⟩]

def sendKey (l : Layout) (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := l.view.base+32#64, rsi := l.workspace.base+2296#64, rdx := 33}}
  (t.push .q (sitePC base 78)).setRip (childPC base .copy)

theorem send_key {initial s : Cpu} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 74 s)
    (work : s.regs.r15 = l.workspace.base)
    (buffer : s.regs.r13 = l.view.base)
    (sp : s.regs.rsp = l.saved.base) (target : l.target = .x86_64)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s (keyTrace l initial.rip) (sendKey l initial.rip s) := by
  obtain ⟨r74,c75⟩ := cursor.leaAt (j := 75) entry .rdi .r13 32 4 rfl rfl
  obtain ⟨r75,c76⟩ := c75.leaAt (j := 76) entry .rsi .r15 2296 7 rfl rfl
  obtain ⟨r76,c77⟩ := c76.countAt (j := 77) entry 33 rfl rfl rfl
  have r77 := c77.call (j := 78) entry .copy (-14327) rfl rfl rfl valid
  have full := r74.append (r75.append (r76.append r77))
  have link : s.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [target] at eq
    rw [sp]
    exact eq
  simp only [sendKey,movePC,Regs.get,Regs.set,work,buffer] at full ⊢
  rw [link] at full
  exact full

end Discv5.NodesRecord.X86_64
