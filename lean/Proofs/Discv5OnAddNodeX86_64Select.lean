import Proofs.Discv5OnAddNodeX86_64Prelude

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation observe)
open Discv5.ChallengeFind.X86_64 (testRax)

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def statusTarget (status : Address) : Site := if status = 0#64 then 27 else 31

def selectTrace (base : Address) := [event base 25,event base 26]

def tested (base : Address) (s : Cpu) :=
  testRax s (sitePC base (statusTarget s.regs.rax))

theorem select_run {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 25 s)
    (canonicalExit : canonical (sitePC initial.rip 31) = true) :
    Replay initial.rip (continuation initial) s (selectTrace initial.rip) (tested initial.rip s) ∧
    Cursor initial (statusTarget s.regs.rax) (tested initial.rip s) := by
  let t := testRax s (sitePC initial.rip 26)
  have effect : step (instructionAt 25) s = t := by
    change step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s = _
    rw [step_test_reg_reg .q .rax .rax cursor.live,cursor.pc,site_add _ 25 26 3#64 rfl]
    simp [t,testRax,Cpu.getReg,Regs.get]
  have r25 := cursor.instruction entry effect (show observe s (instructionAt 25) = event initial.rip 25 from
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cursor.pc)
  have c26 : Cursor initial 26 t := ⟨rfl,cursor.live,cursor.image⟩
  have flag : t.flags.zf = (s.regs.rax == 0#64) := by
    simp [t,testRax,Flags.logic,Flags.fromResult,Value.isZero]
  have jump : step (instructionAt 26) t = tested initial.rip s := by
    have ok (_ : Cc.ne.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 2 + 18) = true := by
      rw [c26.pc,BitVec.add_assoc,site_add _ 26 31 _ rfl]
      exact canonicalExit
    change step ⟨.jcc .ne 18,2⟩ t = t.setRip (sitePC initial.rip (statusTarget s.regs.rax))
    rw [step_jcc .ne 18 c26.live ok]
    have high : Cc.ne.eval t.flags = !(s.regs.rax == 0#64) := congrArg Bool.not flag
    rw [high,statusTarget]
    by_cases h : s.regs.rax = 0#64
    · rw [if_neg (by simp [h]),if_pos h,c26.pc,site_add _ 26 27 _ rfl]
      rfl
    · rw [if_pos (by simp [h]),if_neg h,c26.pc,BitVec.add_assoc,site_add _ 26 31 _ rfl]
      rfl
  have r26 := c26.instruction entry jump (show observe t (instructionAt 26) = event initial.rip 26 from rfl)
  exact ⟨r25.append r26,rfl,cursor.live,cursor.image⟩

def nodeTrace (l : Layout) (base : Address) : List Access :=
  [event base 27,event base 28,event base 29,⟨sitePC base 30,5,none,some (l.childSP,8)⟩]

def sendNode (l : Layout) (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := l.workspace.base, rsi := l.output.base, rdx := l.record.base}}
  (t.push .q (sitePC base 31)).setRip (childPC base .addNode)

theorem send_node {initial s : Cpu} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 27 s) (work : s.regs.r15 = l.workspace.base)
    (record : s.regs.r12 = l.record.base) (sp : s.regs.rsp = l.saved.base)
    (target : l.target = .x86_64) (valid : canonical (childPC initial.rip .addNode) = true) :
    Replay initial.rip (continuation initial) s (nodeTrace l initial.rip) (sendNode l initial.rip s) := by
  obtain ⟨r27,c28⟩ := cursor.moveAt (j := 28) entry .rdi .r15 3 rfl rfl
  obtain ⟨r28,c29⟩ := c28.leaAt (j := 29) entry .rsi .r15 2264 7 rfl rfl
  obtain ⟨r29,c30⟩ := c29.moveAt (j := 30) entry .rdx .r12 3 rfl rfl
  have r30 := c30.call (j := 31) entry .addNode (-8051) rfl rfl rfl valid
  have full := r27.append (r28.append (r29.append r30))
  have link : s.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [target] at eq
    rw [sp]
    exact eq
  simp only [sendNode,movePC,Regs.get,Regs.set,record,work] at full ⊢
  rw [link] at full
  exact full

end Discv5.OnAddNode.X86_64
