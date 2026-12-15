import Proofs.Discv5ShellReceiveMacOSArm64IdleData

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


theorem idle_dispatch_stage (h : Active c s) (pc : s.pc = sitePC c.base 158)
    (noneReady : s.readReg .W32 (.gpr 22) = 0)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ tr t, tr.length = 3 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      t.pc = sitePC c.base 212 ∧ Frame s t ∧ t.readReg64 (.gpr 9) = s.readReg64 (.gpr 23) ∧
      Stage watch c s t l l 3 [] := by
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
  have stage : Stage watch c s t l l 3 [] := by
    apply Stage.silent ((first.append second).append last) current area f.memory rfl
    intro o m
    simp only [List.mem_append,List.mem_singleton] at m
    rcases m with (rfl|rfl)|rfl <;> exact ⟨rfl,rfl⟩
  refine ⟨_,t,rfl,(first.append second).append last,h.keep f h.live,?_,f,rfl,stage⟩
  change v.pc + 208#64 = _
  rw [vpc]; simp [sitePC,BitVec.add_assoc]

theorem idle_exit_stage (h : Active c s) (pc : s.pc = sitePC c.base 158)
    (noneReady : s.readReg .W32 (.gpr 22) = 0)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (code : UInt64) (value : s.readReg64 (.gpr 23) = code.toBitVec)
    (current : LoadedAt c s l) (area : LoadArea watch c) (output : IdleArea watch c) :
    ∃ tr out, tr.length = 14 ∧ Segment c.base c.stop s tr out ∧ Reloaded s out ∧
      out.mem = idleBytes s.mem c.event code.toBitVec ∧ EventImage out.mem c.event (.idle code) ∧
      Stage watch c s out l l 14 [] := by
  obtain ⟨front,t,n,path,a,site,f,reg,lead⟩ := idle_dispatch_stage h pc noneReady current area
  have loans : IdleLoans c.base c.stop t.mem t.sp (t.readReg64 (.gpr 21)) := by
    rw [a.stack,a.event]; exact a.loans.idle
  obtain ⟨tail,k,run,memory,_⟩ := idle_return_segment (s := t) loans.image a.live site
    (fun i => loans.outside (idleSlot i)) (fun i => loans.outside (returnSlot i))
    loans.separate loans.writable a.aligned loans.saved
  have last := idle_return_stage a site lead.loaded area output
  rw [reg,value] at memory
  have apart : EventApart t := by unfold EventApart; rw [a.stack,a.event]; exact safe
  have rest := f.saved.reload (idle_reloaded (t := idleWritten t) (code := code.toBitVec) a.live rfl apart memory)
  rw [a.event,f.memory] at memory
  refine ⟨_,_,?_,path.append run,rest,memory,?_,lead.append last⟩
  · simp [n,k]
  · change EventImage (returnState (idleWritten t)).mem _ _
    rw [memory]; exact idle_image _ _ _

end Timer

end Discv5.ShellReceive.MacOS.ARM64
