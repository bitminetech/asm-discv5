import Proofs.Discv5NodesRecordX86_64LookupCalls

import Proofs.Discv5ChallengeFindX86_64Data

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.ChallengeFind.X86_64 (testRax)
open Discv5.NodeAdd.X86_64 (Access continuation)


set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def testR12 (s : Cpu) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.r12 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

def lookupTarget (status : Address) : Site := if status ≠ 0#64 then 80 else 92

def lookupBranchTrace (base : Address) := [event base 78,event base 79]

def lookupBranch (base : Address) (s : Cpu) :=
  testR12 s (sitePC base (lookupTarget s.regs.r12))

theorem lookup_branch {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 78 s)
    (canonicalExit : canonical (sitePC initial.rip 92) = true) :
    Replay initial.rip (continuation initial) s (lookupBranchTrace initial.rip) (lookupBranch initial.rip s) ∧
    Cursor initial (lookupTarget s.regs.r12) (lookupBranch initial.rip s) := by
  let t := testR12 s (sitePC initial.rip 79)
  have effect : step (instructionAt 78) s = t := by
    change step ⟨.bin .test .q (.reg .r12) (.reg .r12),3⟩ s = _
    rw [step_test_reg_reg .q .r12 .r12 cursor.live,cursor.pc,site_add _ 78 79 3#64 rfl]
    simp [t,testR12,Cpu.getReg,Regs.get]
  have r78 := cursor.instruction entry effect (show observe s (instructionAt 78) = event initial.rip 78 from
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cursor.pc)
  have c79 : Cursor initial 79 t := ⟨rfl,cursor.live,cursor.image⟩
  have flag : t.flags.zf = (s.regs.r12 == 0#64) := by
    simp [t,testR12,Flags.logic,Flags.fromResult,Value.isZero]
  have jump : step (instructionAt 79) t = lookupBranch initial.rip s := by
    have ok (_ : Cc.e.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 2 + 43) = true := by
      rw [c79.pc,BitVec.add_assoc,site_add _ 79 92 _ rfl]
      exact canonicalExit
    change step ⟨.jcc .e 43,2⟩ t = t.setRip (sitePC initial.rip (lookupTarget s.regs.r12))
    rw [step_jcc .e 43 c79.live ok]
    have high : Cc.e.eval t.flags = (s.regs.r12 == 0#64) := flag
    rw [high,lookupTarget]
    by_cases h : s.regs.r12 ≠ 0#64
    · rw [if_neg (by simp [h]),if_pos h,c79.pc,site_add _ 79 80 _ rfl]
      rfl
    · rw [if_pos (by simp [(show s.regs.r12 = 0#64 from Classical.byContradiction h)]),if_neg h,c79.pc,BitVec.add_assoc,site_add _ 79 92 _ rfl]
      rfl
  have r79 := c79.instruction entry jump (show observe t (instructionAt 79) = event initial.rip 79 from rfl)
  exact ⟨r78.append r79,rfl,cursor.live,cursor.image⟩

def findTarget (status : Address) : Site := if status = 0#64 then 85 else 92

def findBranchTrace (base : Address) := [event base 83,event base 84]

def findBranch (base : Address) (s : Cpu) :=
  testRax s (sitePC base (findTarget s.regs.rax))

theorem find_branch {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 83 s)
    (canonicalExit : canonical (sitePC initial.rip 92) = true) :
    Replay initial.rip (continuation initial) s (findBranchTrace initial.rip) (findBranch initial.rip s) ∧
    Cursor initial (findTarget s.regs.rax) (findBranch initial.rip s) := by
  let t := testRax s (sitePC initial.rip 84)
  have effect : step (instructionAt 83) s = t := by
    change step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s = _
    rw [step_test_reg_reg .q .rax .rax cursor.live,cursor.pc,site_add _ 83 84 3#64 rfl]
    simp [t,testRax,Cpu.getReg,Regs.get]
  have r83 := cursor.instruction entry effect (show observe s (instructionAt 83) = event initial.rip 83 from
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cursor.pc)
  have c84 : Cursor initial 84 t := ⟨rfl,cursor.live,cursor.image⟩
  have flag : t.flags.zf = (s.regs.rax == 0#64) := by
    simp [t,testRax,Flags.logic,Flags.fromResult,Value.isZero]
  have jump : step (instructionAt 84) t = findBranch initial.rip s := by
    have ok (_ : Cc.ne.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 2 + 27) = true := by
      rw [c84.pc,BitVec.add_assoc,site_add _ 84 92 _ rfl]
      exact canonicalExit
    change step ⟨.jcc .ne 27,2⟩ t = t.setRip (sitePC initial.rip (findTarget s.regs.rax))
    rw [step_jcc .ne 27 c84.live ok]
    have high : Cc.ne.eval t.flags = !(s.regs.rax == 0#64) := congrArg Bool.not flag
    rw [high,findTarget]
    by_cases h : s.regs.rax = 0#64
    · rw [if_neg (by simp [h]),if_pos h,c84.pc,site_add _ 84 85 _ rfl]
      rfl
    · rw [if_pos (by simp [h]),if_neg h,c84.pc,BitVec.add_assoc,site_add _ 84 92 _ rfl]
      rfl
  have r84 := c84.instruction entry jump (show observe t (instructionAt 84) = event initial.rip 84 from rfl)
  exact ⟨r83.append r84,rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.X86_64
