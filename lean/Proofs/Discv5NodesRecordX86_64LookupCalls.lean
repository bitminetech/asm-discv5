import Proofs.Discv5NodesRecordX86_64SelfLoan

import Proofs.Discv5ChallengeFindX86_64Data

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.ChallengeFind.X86_64 (testRax)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def findTrace (l : Layout) (base : Address) : List Access :=
  [event base 80,event base 81,⟨sitePC base 82,5,none,some (l.childSP,8)⟩]

def sendFind (l : Layout) (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := l.lookup, rsi := l.view.base}}
  (t.push .q (sitePC base 83)).setRip (childPC base .find)

theorem send_find {initial s : Cpu} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 80 s)
    (row : s.regs.r12 = l.lookup)
    (buffer : s.regs.r13 = l.view.base)
    (sp : s.regs.rsp = l.saved.base) (target : l.target = .x86_64)
    (valid : canonical (childPC initial.rip .find) = true) :
    Replay initial.rip (continuation initial) s (findTrace l initial.rip) (sendFind l initial.rip s) := by
  obtain ⟨r80,c81⟩ := cursor.moveAt (j := 81) entry .rdi .r12 3 rfl rfl
  obtain ⟨r81,c82⟩ := c81.moveAt (j := 82) entry .rsi .r13 3 rfl rfl
  have r82 := c82.call (j := 83) entry .find (-3239) rfl rfl rfl valid
  have full := r80.append (r81.append r82)
  have link : s.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [target] at eq
    rw [sp]
    exact eq
  simp only [sendFind,movePC,Regs.get,Regs.set,row,buffer] at full ⊢
  rw [link] at full
  exact full

def emitTrace (l : Layout) (base : Address) : List Access :=
  [event base 85,⟨sitePC base 86,5,none,some (l.childSP,8)⟩]

def sendEmit (l : Layout) (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := l.workspace.base}}
  (t.push .q (sitePC base 87)).setRip (childPC base .emit)

theorem send_emit {initial s : Cpu} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 85 s)
    (work : s.regs.r15 = l.workspace.base)
    (sp : s.regs.rsp = l.saved.base) (target : l.target = .x86_64)
    (valid : canonical (childPC initial.rip .emit) = true) :
    Replay initial.rip (continuation initial) s (emitTrace l initial.rip) (sendEmit l initial.rip s) := by
  obtain ⟨r85,c86⟩ := cursor.moveAt (j := 86) entry .rdi .r15 3 rfl rfl
  have r86 := c86.call (j := 87) entry .emit (-4164) rfl rfl rfl valid
  have full := r85.append r86
  have link : s.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [target] at eq
    rw [sp]
    exact eq
  simp only [sendEmit,movePC,Regs.get,Regs.set,work] at full ⊢
  rw [link] at full
  exact full

def insertTrace (l : Layout) (base : Address) : List Access :=
  [event base 88,event base 89,event base 90,⟨sitePC base 91,5,none,some (l.childSP,8)⟩]

def sendInsert (l : Layout) (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := l.workspace.base, rsi := l.lookup, rdx := l.view.base}}
  (t.push .q (sitePC base 92)).setRip (childPC base .insert)

theorem send_insert {initial s : Cpu} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 88 s)
    (work : s.regs.r15 = l.workspace.base)
    (row : s.regs.r12 = l.lookup)
    (buffer : s.regs.r13 = l.view.base)
    (sp : s.regs.rsp = l.saved.base) (target : l.target = .x86_64)
    (valid : canonical (childPC initial.rip .insert) = true) :
    Replay initial.rip (continuation initial) s (insertTrace l initial.rip) (sendInsert l initial.rip s) := by
  obtain ⟨r88,c89⟩ := cursor.moveAt (j := 89) entry .rdi .r15 3 rfl rfl
  obtain ⟨r89,c90⟩ := c89.moveAt (j := 90) entry .rsi .r12 3 rfl rfl
  obtain ⟨r90,c91⟩ := c90.moveAt (j := 91) entry .rdx .r13 3 rfl rfl
  have r91 := c91.call (j := 92) entry .insert (-3111) rfl rfl rfl valid
  have full := r88.append (r89.append (r90.append r91))
  have link : s.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [target] at eq
    rw [sp]
    exact eq
  simp only [sendInsert,movePC,Regs.get,Regs.set,work,row,buffer] at full ⊢
  rw [link] at full
  exact full

def addTrace (l : Layout) (base : Address) : List Access :=
  [event base 92,event base 93,event base 94,⟨sitePC base 95,5,none,some (l.childSP,8)⟩]

def sendAdd (l : Layout) (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := l.workspace.base, rsi := l.output.base, rdx := l.record.base}}
  (t.push .q (sitePC base 96)).setRip (childPC base .addNode)

theorem send_add {initial s : Cpu} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 92 s)
    (work : s.regs.r15 = l.workspace.base)
    (sp : s.regs.rsp = l.saved.base) (target : l.target = .x86_64)
    (valid : canonical (childPC initial.rip .addNode) = true) :
    Replay initial.rip (continuation initial) s (addTrace l initial.rip) (sendAdd l initial.rip s) := by
  obtain ⟨r92,c93⟩ := cursor.moveAt (j := 93) entry .rdi .r15 3 rfl rfl
  obtain ⟨r93,c94⟩ := c93.leaAt (j := 94) entry .rsi .r15 2264 7 rfl rfl
  obtain ⟨r94,c95⟩ := c94.leaAt (j := 95) entry .rdx .r15 10688 7 rfl rfl
  have r95 := c95.call (j := 96) entry .addNode (-5853) rfl rfl rfl valid
  have full := r92.append (r93.append (r94.append r95))
  have link : s.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [target] at eq
    rw [sp]
    exact eq
  simp only [sendAdd,movePC,Regs.get,Regs.set,work] at full ⊢
  rw [link] at full
  exact full

end Discv5.NodesRecord.X86_64
