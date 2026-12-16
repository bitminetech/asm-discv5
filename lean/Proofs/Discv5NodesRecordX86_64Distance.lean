import Proofs.Discv5NodesRecordX86_64Port

import Proofs.Discv5ChallengeFindX86_64Data

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.ChallengeFind.X86_64 (testRax)

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def distanceTrace (l : Layout) (base : Address) : List Access :=
  [event base 49,event base 50,⟨sitePC base 51,5,none,some (l.childSP,8)⟩]

def sendDistance (l : Layout) (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := l.request.base, rsi := l.output.base}}
  (t.push .q (sitePC base 52)).setRip (childPC base .distance)

theorem send_distance {initial s : Cpu} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 49 s) (work : s.regs.r15 = l.workspace.base)
    (request : s.regs.rbp = l.request.base)
    (sp : s.regs.rsp = l.saved.base) (target : l.target = .x86_64)
    (valid : canonical (childPC initial.rip .distance) = true) :
    Replay initial.rip (continuation initial) s (distanceTrace l initial.rip)
      (sendDistance l initial.rip s) := by
  obtain ⟨r49,c50⟩ := cursor.moveAt (j := 50) entry .rdi .rbp 3 rfl rfl
  obtain ⟨r50,c51⟩ := c50.leaAt (j := 51) entry .rsi .r15 2264 7 rfl rfl
  have r51 := c51.call (j := 52) entry .distance (-14128) rfl rfl rfl valid
  have full := r49.append (r50.append r51)
  have link : s.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [target] at eq
    rw [sp]
    exact eq
  simp only [sendDistance,movePC,Regs.get,Regs.set,work,request] at full ⊢
  rw [link] at full
  exact full

end Discv5.NodesRecord.X86_64
