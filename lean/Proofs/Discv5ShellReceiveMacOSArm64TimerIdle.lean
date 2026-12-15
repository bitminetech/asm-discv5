import Proofs.Discv5ShellReceiveMacOSArm64RestoreCancel

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

def afterRestore : Instr := .cbz .W32 true (.gpr 22) 88

theorem branch (h : Active c s) (pc : s.pc = sitePC c.base 158) :
    let dest := if s.readReg .W32 (.gpr 22) = 0 then 159 else 180
    Segment c.base c.stop s [observe afterRestore s] (s.setPC (sitePC c.base dest)) := by
  have run := h.step pc afterRestore (by decide) (by decide +kernel)
  dsimp only
  have target : (linkedProgram c.base).evalInst afterRestore s =
      s.setPC (sitePC c.base (if s.readReg .W32 (.gpr 22) = 0 then 159 else 180)) := by
    change (if (s.readReg .W32 (.gpr 22) == 0#64) != true then _ else _) = _
    split
    · rename_i ready
      have nonzero : s.readReg .W32 (.gpr 22) ≠ 0 := by
        intro zero
        rw [zero] at ready; contradiction
      rw [if_neg nonzero]
      change s.setPC (s.pc + 88#64) = _
      rw [pc]; simp [sitePC,BitVec.add_assoc]
    · rename_i idle
      have zero : s.readReg .W32 (.gpr 22) = 0 := by simpa using idle
      rw [if_pos zero]
      change s.setPC (s.pc + 4#64) = _
      rw [pc]; simp [sitePC,BitVec.add_assoc]
  rw [target] at run
  exact run

theorem idle_dispatch (h : Active c s) (pc : s.pc = sitePC c.base 158)
    (noneReady : s.readReg .W32 (.gpr 22) = 0) :
    ∃ tr t, tr.length = 3 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      t.pc = sitePC c.base 212 ∧ Frame s t ∧ t.readReg64 (.gpr 9) = s.readReg64 (.gpr 23) := by
  let u := s.setPC (sitePC c.base 159)
  have first := branch h pc
  dsimp only at first
  rw [if_pos noneReady] at first
  have a : Active c u := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  let ins : Instr := .logicalShift .W64 .ORR (.gpr 9) .xzr (.gpr 23) .LSL 0
  have second := a.step (n := 159) rfl ins (by decide) (by decide +kernel)
  let v := (u.writeReg64 (.gpr 9) (u.readReg64 (.gpr 23))).advancePC
  have move : (linkedProgram c.base).evalInst ins u = v :=
    Discv5.Action.ARM64.move_gpr c.base u (.gpr 9) (.gpr 23)
  rw [move] at second
  have b : Active c v := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have vpc : v.pc = sitePC c.base 160 := advance (s := u) (c := c) (n := 159) rfl
  have last := b.step vpc (.b 208) (by decide) (by decide +kernel)
  let t := (linkedProgram c.base).evalInst (.b 208) v
  have f : Frame s t := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,t,rfl,(first.append second).append last,h.keep f h.live,?_,f,rfl⟩
  change v.pc + 208#64 = _
  rw [vpc]; simp [sitePC,BitVec.add_assoc]

theorem idle_exit (h : Active c s) (pc : s.pc = sitePC c.base 158)
    (noneReady : s.readReg .W32 (.gpr 22) = 0)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (code : UInt64) (value : s.readReg64 (.gpr 23) = code.toBitVec) :
    ∃ tr out, tr.length = 14 ∧ Segment c.base c.stop s tr out ∧ Reloaded s out ∧
      out.mem = idleBytes s.mem c.event code.toBitVec ∧ EventImage out.mem c.event (.idle code) := by
  obtain ⟨front,t,n,path,a,site,f,reg⟩ := idle_dispatch h pc noneReady
  have loans : IdleLoans c.base c.stop t.mem t.sp (t.readReg64 (.gpr 21)) := by
    rw [a.stack,a.event]; exact a.loans.idle
  obtain ⟨tail,k,run,memory,_⟩ := idle_return_segment (s := t) loans.image a.live site
    (fun i => loans.outside (idleSlot i)) (fun i => loans.outside (returnSlot i))
    loans.separate loans.writable a.aligned loans.saved
  rw [reg,value] at memory
  have apart : EventApart t := by unfold EventApart; rw [a.stack,a.event]; exact safe
  have rest := f.saved.reload (idle_reloaded (t := idleWritten t) (code := code.toBitVec) a.live rfl apart memory)
  rw [a.event,f.memory] at memory
  refine ⟨_,_,?_,path.append run,rest,memory,?_⟩
  · simp [n,k]
  · change EventImage (returnState (idleWritten t)).mem _ _
    rw [memory]; exact idle_image _ _ _

end Timer

end Discv5.ShellReceive.MacOS.ARM64
