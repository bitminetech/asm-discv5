import Proofs.Discv5SendMessageX86_64Session

namespace Discv5.SendMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def matchedTrace (base sp : Address) : List Access :=
  [event base 41,⟨sitePC base 42,4,none,some (sp,8)⟩,event base 43,
   ⟨sitePC base 44,5,none,some (sp+8,8)⟩,event base 45]

def matched (base : Address) (s : Cpu) :=
  let a := movePC s .rax (s.regs.r12+72) (sitePC base 42)
  let b := putWord a (sitePC base 43) s.regs.rsp (s.regs.r12+72)
  let c := movePC b .rax (s.regs.r15+5472) (sitePC base 44)
  putWord c (sitePC base 65) (s.regs.rsp+8) (s.regs.r15+5472)

theorem matched_run {initial s : Cpu} (entry : SaveEntry initial) (c41 : Cursor initial 41 s)
    (first : ∀ j < 8, ¬(callerCode initial).Contains (s.regs.rsp+BitVec.ofNat 64 j))
    (second : ∀ j < 8, ¬(callerCode initial).Contains (s.regs.rsp+8+BitVec.ofNat 64 j))
    (target : canonical (sitePC initial.rip 65) = true) :
    Replay initial.rip (continuation initial) s (matchedTrace initial.rip s.regs.rsp) (matched initial.rip s) ∧
    Cursor initial 65 (matched initial.rip s) := by
  obtain ⟨r41,c42⟩ := c41.leaAt (j := 42) entry .rax .r12 72 5 rfl rfl
  obtain ⟨r42,c43⟩ := c42.store (j := 43) entry .rsp 0 s.regs.rsp (s.regs.r12+72) 4
    (BitVec.add_zero _) (.inr ⟨.rax,rfl,rfl⟩) rfl first
  obtain ⟨r43,c44⟩ := c43.leaAt (j := 44) entry .rax .r15 5472 7 rfl rfl
  obtain ⟨r44,c45⟩ := c44.store (j := 45) entry .rsp 8 (s.regs.rsp+8) (s.regs.r15+5472) 5
    rfl (.inr ⟨.rax,rfl,rfl⟩) rfl second
  let t := (matched initial.rip s).setRip (sitePC initial.rip 45)
  change Cursor initial 45 t at c45
  have jump : step (instructionAt 45) t = matched initial.rip s := by
    have edge : t.rip+BitVec.ofNat 64 2+104#64 = sitePC initial.rip 65 := by
      rw [c45.pc,BitVec.add_assoc,site_add _ 45 65 _ rfl]
    change step ⟨.jmp (.rel 104#64),2⟩ t = _
    rw [step_jmp_rel 104#64 c45.live (by rw [edge]; exact target),edge]
    rfl
  have r45 := c45.instruction entry jump (show observe t (instructionAt 45) = event initial.rip 45 from rfl)
  exact ⟨r41.append (r42.append (r43.append (r44.append r45))),rfl,c45.live,c45.image⟩

def unmatchedTrace (base sp : Address) : List Access :=
  [event base 62,⟨sitePC base 63,4,none,some (sp,8)⟩,⟨sitePC base 64,5,none,some (sp+8,8)⟩]

def unmatched (base : Address) (s : Cpu) :=
  let a := movePC s .rax (s.regs.r15+13064) (sitePC base 63)
  let b := putWord a (sitePC base 64) s.regs.rsp (s.regs.r15+13064)
  putWord b (sitePC base 65) (s.regs.rsp+8) s.regs.r12

theorem unmatched_run {initial s : Cpu} (entry : SaveEntry initial) (c62 : Cursor initial 62 s)
    (first : ∀ j < 8, ¬(callerCode initial).Contains (s.regs.rsp+BitVec.ofNat 64 j))
    (second : ∀ j < 8, ¬(callerCode initial).Contains (s.regs.rsp+8+BitVec.ofNat 64 j)) :
    Replay initial.rip (continuation initial) s (unmatchedTrace initial.rip s.regs.rsp) (unmatched initial.rip s) ∧
    Cursor initial 65 (unmatched initial.rip s) := by
  obtain ⟨r62,c63⟩ := c62.leaAt (j := 63) entry .rax .r15 13064 7 rfl rfl
  obtain ⟨r63,c64⟩ := c63.store (j := 64) entry .rsp 0 s.regs.rsp (s.regs.r15+13064) 4
    (BitVec.add_zero _) (.inr ⟨.rax,rfl,rfl⟩) rfl first
  obtain ⟨r64,c65⟩ := c64.store (j := 65) entry .rsp 8 (s.regs.rsp+8) s.regs.r12 5
    rfl (.inr ⟨.r12,rfl,rfl⟩) rfl second
  exact ⟨r62.append (r63.append r64),c65⟩

end Discv5.SendMessage.X86_64
