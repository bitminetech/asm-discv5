import Proofs.Discv5SendMessageX86_64FinalCalls

import Proofs.Discv5ChallengeFindX86_64Data

namespace Discv5.SendMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.ChallengeFind.X86_64 (testRax)

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def statusTarget (status : Address) : Site := if status = 0#64 then 76 else 79

def statusTrace (base : Address) := [event base 74,event base 75]

def statusBranch (base : Address) (s : Cpu) :=
  testRax s (sitePC base (statusTarget s.regs.rax))

theorem status_branch {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 74 s)
    (canonicalExit : canonical (sitePC initial.rip 79) = true) :
    Replay initial.rip (continuation initial) s (statusTrace initial.rip) (statusBranch initial.rip s) ∧
    Cursor initial (statusTarget s.regs.rax) (statusBranch initial.rip s) := by
  let t := testRax s (sitePC initial.rip 75)
  have effect : step (instructionAt 74) s = t := by
    change step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s = _
    rw [step_test_reg_reg .q .rax .rax cursor.live,cursor.pc,site_add _ 74 75 3#64 rfl]
    simp [t,testRax,Cpu.getReg,Regs.get]
  have r74 := cursor.instruction entry effect (show observe s (instructionAt 74) = event initial.rip 74 from
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cursor.pc)
  have c75 : Cursor initial 75 t := ⟨rfl,cursor.live,cursor.image⟩
  have flag : t.flags.zf = (s.regs.rax == 0#64) := by
    simp [t,testRax,Flags.logic,Flags.fromResult,Value.isZero]
  have jump : step (instructionAt 75) t = statusBranch initial.rip s := by
    have ok (_ : Cc.ne.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 2 + 11) = true := by
      rw [c75.pc,BitVec.add_assoc,site_add _ 75 79 _ rfl]
      exact canonicalExit
    change step ⟨.jcc .ne 11,2⟩ t = t.setRip (sitePC initial.rip (statusTarget s.regs.rax))
    rw [step_jcc .ne 11 c75.live ok]
    have high : Cc.ne.eval t.flags = !(s.regs.rax == 0#64) := congrArg Bool.not flag
    rw [high,statusTarget]
    by_cases h : s.regs.rax = 0#64
    · rw [if_neg (by simp [h]),if_pos h,c75.pc,site_add _ 75 76 _ rfl]
      rfl
    · rw [if_pos (by simp [h]),if_neg h,c75.pc,BitVec.add_assoc,site_add _ 75 79 _ rfl]
      rfl
  have r75 := c75.instruction entry jump (show observe t (instructionAt 75) = event initial.rip 75 from rfl)
  exact ⟨r74.append r75,rfl,cursor.live,cursor.image⟩

def returnPtr (base : Address) (s : Cpu) :=
  movePC s .rax (s.regs.r13 + 16) (sitePC base 80)

theorem nonce_pointer {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 79 s) :
    Replay initial.rip (continuation initial) s [event initial.rip 79] (returnPtr initial.rip s) ∧
    Cursor initial 80 (returnPtr initial.rip s) :=
  cursor.leaAt (j := 80) entry .rax .r13 16 4 rfl rfl

end Discv5.SendMessage.X86_64
