import Proofs.Discv5NodesRecordX86_64ScanStart

import Proofs.Discv5ChallengeFindX86_64Data

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)


set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def testRcx (s : Cpu) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.rcx (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

def countTarget (status : Address) : Site := if status ≠ 0#64 then 56 else 96

def countBranchTrace (base : Address) := [event base 54,event base 55]

def countBranch (base : Address) (s : Cpu) :=
  testRcx s (sitePC base (countTarget s.regs.rcx))

theorem count_branch {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 54 s)
    (canonicalExit : canonical (sitePC initial.rip 96) = true) :
    Replay initial.rip (continuation initial) s (countBranchTrace initial.rip) (countBranch initial.rip s) ∧
    Cursor initial (countTarget s.regs.rcx) (countBranch initial.rip s) := by
  let t := testRcx s (sitePC initial.rip 55)
  have effect : step (instructionAt 54) s = t := by
    change step ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩ s = _
    rw [step_test_reg_reg .q .rcx .rcx cursor.live,cursor.pc,site_add _ 54 55 3#64 rfl]
    simp [t,testRcx,Cpu.getReg,Regs.get]
  have r54 := cursor.instruction entry effect (show observe s (instructionAt 54) = event initial.rip 54 from
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cursor.pc)
  have c55 : Cursor initial 55 t := ⟨rfl,cursor.live,cursor.image⟩
  have flag : t.flags.zf = (s.regs.rcx == 0#64) := by
    simp [t,testRcx,Flags.logic,Flags.fromResult,Value.isZero]
  have jump : step (instructionAt 55) t = countBranch initial.rip s := by
    have ok (_ : Cc.e.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 6 + 166) = true := by
      rw [c55.pc,BitVec.add_assoc,site_add _ 55 96 _ rfl]
      exact canonicalExit
    change step ⟨.jcc .e 166,6⟩ t = t.setRip (sitePC initial.rip (countTarget s.regs.rcx))
    rw [step_jcc .e 166 c55.live ok]
    have high : Cc.e.eval t.flags = (s.regs.rcx == 0#64) := flag
    rw [high,countTarget]
    by_cases h : s.regs.rcx ≠ 0#64
    · rw [if_neg (by simp [h]),if_pos h,c55.pc,site_add _ 55 56 _ rfl]
      rfl
    · rw [if_pos (by simp [(show s.regs.rcx = 0#64 from Classical.byContradiction h)]),if_neg h,c55.pc,BitVec.add_assoc,site_add _ 55 96 _ rfl]
      rfl
  have r55 := c55.instruction entry jump (show observe t (instructionAt 55) = event initial.rip 55 from rfl)
  exact ⟨r54.append r55,rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.X86_64
