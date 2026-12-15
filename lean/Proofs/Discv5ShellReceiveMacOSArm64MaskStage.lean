import Proofs.Discv5ShellReceiveMacOSArm64LookupStage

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


def maskCheck (c : Context) (slot : Nat) (old : CancelState) (abi : ABICompletion) : Contract :=
  expects (.common .cancellationState) (.common (.cancelState 0 0))
    c.sp (sitePC c.base (slot+3)) abi
    (fun dest reply => reply = setCancelReturn c.process dest.mem 0 (cancelWord old))

theorem mask_stage {slot : Nat} (i : GuardSite slot) (h : Active c s)
    (pc : s.pc = sitePC c.base slot) (old : CancelState) (abi : ABICompletion)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ trace t, GuardRun i c s old abi trace t ∧ trace.length = 6 ∧ Active c t ∧
      t.pc = sitePC c.base (slot+3) ∧ Frame s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      Stage watch c s t l (l.advance c i.site.image) 14 [maskCheck c slot old abi] := by
  let u := (s.writeReg32 .x0 0).advancePC
  have first := h.step pc _ (by have := i.fit; omega) i.mode
  have a : Active c u := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nextPC : u.pc = sitePC c.base (slot+1) := advance pc
  have second := a.step nextPC _ i.fit i.null
  have frame : Frame s (guardArgs s) := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  have site : (guardArgs s).pc = sitePC c.base (slot+2) := advance nextPC
  have active := h.keep frame h.live
  obtain ⟨stub,t,n,call,post⟩ := invoke i.site active site (.common (.cancelState 0 0)) rfl abi
    (setCancelReturn c.process s.mem 0 (cancelWord old))
  obtain ⟨live,f⟩ := active.unchanged post rfl
  have lead : Stage watch c s (guardArgs s) l l 2 [] := by
    apply Stage.silent (first.append second) current area rfl rfl
    intro o m
    simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact ⟨rfl,rfl⟩
  have last := Invocation.cancel_visit (old := old) (ptr := 0) (mode := 0)
    call active lead.loaded area (.inl rfl)
  refine ⟨_,t,⟨_,stub,rfl,first.append second,call⟩,?_,live,post.pc,
    frame.trans f,post.ready,post.error,lead.append last.stage⟩
  simp [n]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
