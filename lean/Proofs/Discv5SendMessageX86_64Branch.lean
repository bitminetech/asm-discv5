import Proofs.Discv5SendMessageX86_64Status

import Proofs.Discv5ChallengeFindX86_64Data

namespace Discv5.SendMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)


set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def testSlot (s : Cpu) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.r12 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

def sessionTarget (status : Address) : Site := if status ≠ 0#64 then 28 else 46

def sessionBranchTrace (base : Address) := [event base 26,event base 27]

def sessionBranch (base : Address) (s : Cpu) :=
  testSlot s (sitePC base (sessionTarget s.regs.r12))

theorem session_branch {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 26 s)
    (canonicalExit : canonical (sitePC initial.rip 46) = true) :
    Replay initial.rip (continuation initial) s (sessionBranchTrace initial.rip) (sessionBranch initial.rip s) ∧
    Cursor initial (sessionTarget s.regs.r12) (sessionBranch initial.rip s) := by
  let t := testSlot s (sitePC initial.rip 27)
  have effect : step (instructionAt 26) s = t := by
    change step ⟨.bin .test .q (.reg .r12) (.reg .r12),3⟩ s = _
    rw [step_test_reg_reg .q .r12 .r12 cursor.live,cursor.pc,site_add _ 26 27 3#64 rfl]
    simp [t,testSlot,Cpu.getReg,Regs.get]
  have r26 := cursor.instruction entry effect (show observe s (instructionAt 26) = event initial.rip 26 from
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cursor.pc)
  have c27 : Cursor initial 27 t := ⟨rfl,cursor.live,cursor.image⟩
  have flag : t.flags.zf = (s.regs.r12 == 0#64) := by
    simp [t,testSlot,Flags.logic,Flags.fromResult,Value.isZero]
  have jump : step (instructionAt 27) t = sessionBranch initial.rip s := by
    have ok (_ : Cc.e.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 2 + 79) = true := by
      rw [c27.pc,BitVec.add_assoc,site_add _ 27 46 _ rfl]
      exact canonicalExit
    change step ⟨.jcc .e 79,2⟩ t = t.setRip (sitePC initial.rip (sessionTarget s.regs.r12))
    rw [step_jcc .e 79 c27.live ok]
    have high : Cc.e.eval t.flags = (s.regs.r12 == 0#64) := flag
    rw [high,sessionTarget]
    by_cases h : s.regs.r12 ≠ 0#64
    · rw [if_neg (by simp [h]),if_pos h,c27.pc,site_add _ 27 28 _ rfl]
      rfl
    · rw [if_pos (by simp [(show s.regs.r12 = 0#64 from Classical.byContradiction h)]),if_neg h,c27.pc,BitVec.add_assoc,site_add _ 27 46 _ rfl]
      rfl
  have r27 := c27.instruction entry jump (show observe t (instructionAt 27) = event initial.rip 27 from rfl)
  exact ⟨r26.append r27,rfl,cursor.live,cursor.image⟩

def saveSlot (base : Address) (s : Cpu) := movePC s .r12 s.regs.rax (sitePC base 26)

theorem save_slot {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 25 s) :
    Replay initial.rip (continuation initial) s [event initial.rip 25] (saveSlot initial.rip s) ∧
    Cursor initial 26 (saveSlot initial.rip s) :=
  cursor.moveAt (j := 26) entry .r12 .rax 3 rfl rfl

end Discv5.SendMessage.X86_64
