import Proofs.Discv5NodesRecordX86_64Select

import Proofs.Discv5ChallengeFindX86_64Data

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.ChallengeFind.X86_64 (testRax)

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def endpointTarget (status : Address) : Site := if status ≠ 0#64 then 47 else 96

def endpointBranchTrace (base : Address) := [event base 45,event base 46]

def endpointBranch (base : Address) (s : Cpu) :=
  testRax s (sitePC base (endpointTarget s.regs.rax))

theorem endpoint_branch {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 45 s)
    (canonicalExit : canonical (sitePC initial.rip 96) = true) :
    Replay initial.rip (continuation initial) s (endpointBranchTrace initial.rip) (endpointBranch initial.rip s) ∧
    Cursor initial (endpointTarget s.regs.rax) (endpointBranch initial.rip s) := by
  let t := testRax s (sitePC initial.rip 46)
  have effect : step (instructionAt 45) s = t := by
    change step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s = _
    rw [step_test_reg_reg .q .rax .rax cursor.live,cursor.pc,site_add _ 45 46 3#64 rfl]
    simp [t,testRax,Cpu.getReg,Regs.get]
  have r45 := cursor.instruction entry effect (show observe s (instructionAt 45) = event initial.rip 45 from
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cursor.pc)
  have c46 : Cursor initial 46 t := ⟨rfl,cursor.live,cursor.image⟩
  have flag : t.flags.zf = (s.regs.rax == 0#64) := by
    simp [t,testRax,Flags.logic,Flags.fromResult,Value.isZero]
  have jump : step (instructionAt 46) t = endpointBranch initial.rip s := by
    have ok (_ : Cc.e.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 6 + 221) = true := by
      rw [c46.pc,BitVec.add_assoc,site_add _ 46 96 _ rfl]
      exact canonicalExit
    change step ⟨.jcc .e 221,6⟩ t = t.setRip (sitePC initial.rip (endpointTarget s.regs.rax))
    rw [step_jcc .e 221 c46.live ok]
    have high : Cc.e.eval t.flags = (s.regs.rax == 0#64) := flag
    rw [high,endpointTarget]
    by_cases h : s.regs.rax ≠ 0#64
    · rw [if_neg (by simp [h]),if_pos h,c46.pc,site_add _ 46 47 _ rfl]
      rfl
    · rw [if_pos (by simp [(show s.regs.rax = 0#64 from Classical.byContradiction h)]),if_neg h,c46.pc,BitVec.add_assoc,site_add _ 46 96 _ rfl]
      rfl
  have r46 := c46.instruction entry jump (show observe t (instructionAt 46) = event initial.rip 46 from rfl)
  exact ⟨r45.append r46,rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.X86_64
