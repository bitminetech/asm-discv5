import Proofs.Discv5NodesRecordX86_64Prelude

import Proofs.Discv5ChallengeFindX86_64Data

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.ChallengeFind.X86_64 (testRax)

set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

def statusTarget (status : Address) : Site := if status = 0#64 then 42 else 96

def selectTrace (base : Address) := [event base 40,event base 41]

def selectedStatus (base : Address) (s : Cpu) :=
  testRax s (sitePC base (statusTarget s.regs.rax))

theorem select_run {initial s : Cpu} (entry : SaveEntry initial) (cursor : Cursor initial 40 s)
    (canonicalExit : canonical (sitePC initial.rip 96) = true) :
    Replay initial.rip (continuation initial) s (selectTrace initial.rip) (selectedStatus initial.rip s) ∧
    Cursor initial (statusTarget s.regs.rax) (selectedStatus initial.rip s) := by
  let t := testRax s (sitePC initial.rip 41)
  have effect : step (instructionAt 40) s = t := by
    change step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s = _
    rw [step_test_reg_reg .q .rax .rax cursor.live,cursor.pc,site_add _ 40 41 3#64 rfl]
    simp [t,testRax,Cpu.getReg,Regs.get]
  have r40 := cursor.instruction entry effect (show observe s (instructionAt 40) = event initial.rip 40 from
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cursor.pc)
  have c41 : Cursor initial 41 t := ⟨rfl,cursor.live,cursor.image⟩
  have flag : t.flags.zf = (s.regs.rax == 0#64) := by
    simp [t,testRax,Flags.logic,Flags.fromResult,Value.isZero]
  have jump : step (instructionAt 41) t = selectedStatus initial.rip s := by
    have ok (_ : Cc.ne.eval t.flags = true) : canonical (t.rip + BitVec.ofNat 64 6 + 249) = true := by
      rw [c41.pc,BitVec.add_assoc,site_add _ 41 96 _ rfl]
      exact canonicalExit
    change step ⟨.jcc .ne 249,6⟩ t = t.setRip (sitePC initial.rip (statusTarget s.regs.rax))
    rw [step_jcc .ne 249 c41.live ok]
    have high : Cc.ne.eval t.flags = !(s.regs.rax == 0#64) := congrArg Bool.not flag
    rw [high,statusTarget]
    by_cases h : s.regs.rax = 0#64
    · rw [if_neg (by simp [h]),if_pos h,c41.pc,site_add _ 41 42 _ rfl]
      rfl
    · rw [if_pos (by simp [h]),if_neg h,c41.pc,BitVec.add_assoc,site_add _ 41 96 _ rfl]
      rfl
  have r41 := c41.instruction entry jump (show observe t (instructionAt 41) = event initial.rip 41 from rfl)
  exact ⟨r40.append r41,rfl,cursor.live,cursor.image⟩

def endpointTrace (l : Layout) (base : Address) : List Access :=
  [event base 42,event base 43,⟨sitePC base 44,5,none,some (l.childSP,8)⟩]

def sendEndpoint (l : Layout) (base : Address) (s : Cpu) :=
  let t : Cpu := {s with regs := {s.regs with rdi := l.output.base, rsi := l.workspace.base+13240#64}}
  (t.push .q (sitePC base 45)).setRip (childPC base .endpoint)

theorem send_endpoint {initial s : Cpu} {l : Layout} (entry : SaveEntry initial)
    (cursor : Cursor initial 42 s) (work : s.regs.r15 = l.workspace.base)
    (sp : s.regs.rsp = l.saved.base) (target : l.target = .x86_64)
    (valid : canonical (childPC initial.rip .endpoint) = true) :
    Replay initial.rip (continuation initial) s (endpointTrace l initial.rip)
      (sendEndpoint l initial.rip s) := by
  obtain ⟨r42,c43⟩ := cursor.leaAt (j := 43) entry .rdi .r15 2264 7 rfl rfl
  obtain ⟨r43,c44⟩ := c43.leaAt (j := 44) entry .rsi .r15 13240 7 rfl rfl
  have r44 := c44.call (j := 45) entry .endpoint (-7463) rfl rfl rfl valid
  have full := r42.append (r43.append r44)
  have link : s.regs.rsp-8#64 = l.childSP := by
    have eq := Layout.savedSP l
    rw [target] at eq
    rw [sp]
    exact eq
  simp only [sendEndpoint,movePC,Regs.get,Regs.set,work] at full ⊢
  rw [link] at full
  exact full

end Discv5.NodesRecord.X86_64
