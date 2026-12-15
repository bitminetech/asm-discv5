import Proofs.Discv5ShellReceiveMacOSArm64MaskStage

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


def restoreCheck (c : Context) (old : CancelState) (abi : ABICompletion) : Contract :=
  expects (.common .cancellationState) (.common (.cancelState (cancelWord old) 0))
    c.sp (sitePC c.base 158) abi (fun dest reply => reply = restoreReply c dest)

theorem restore_lead {old : CancelState} (h : Active c s) (saved : SavedMode c s old)
    (pc : s.pc = sitePC c.base 155) (current : LoadedAt c s l) (area : LoadArea watch c) :
    Stage watch c s (restoreArgs s) l l 2 [] := by
  let ins : Instr := .ldr .W32 .W32 false .x0 (.Offset .sp 224)
  have first := h.step pc ins (by decide) (by decide +kernel)
  have effect : (linkedProgram c.base).evalInst ins s = loadMode s :=
    localLoad32 c.base s .x0 224 h.aligned (by rw [h.stack]; exact saved.grant)
  rw [effect] at first
  have a : Active c (loadMode s) := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have p : (loadMode s).pc = sitePC c.base 156 := advance pc
  have second := a.step p (.moveWide .W64 .MOVZ .x1 0 0) (by decide) (by decide +kernel)
  have frame : Frame s (restoreArgs s) := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  apply Stage.segment (first.append second) current (current.same frame.memory) area
  intro addr allowed o m
  simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · have frame : Apart addr s.sp 272 := by rw [h.stack]; exact (area.data _ allowed).1
    exact DataApart.load (frame.subspan 224 4 (by decide))
  · exact DataApart.quiet

theorem restore_stage {old : CancelState} (h : Active c s) (saved : SavedMode c s old)
    (pc : s.pc = sitePC c.base 155) (abi : ABICompletion)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ trace t, RestoreRun c s old abi trace t ∧ trace.length = 6 ∧ Active c t ∧
      t.pc = sitePC c.base 158 ∧ Frame s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      Stage watch c s t l (l.advance c Service.restore.image) 14 [restoreCheck c old abi] := by
  obtain ⟨front,n,path,active,site,frame,args,ready,err⟩ := restore_setup h saved pc
  obtain ⟨stub,t,m,call,post⟩ :=
    invoke Service.restore active site _ args abi (restoreReply c s)
  obtain ⟨out,f⟩ := active.unchanged post rfl
  have lead := restore_lead h saved pc current area
  have last := Invocation.cancel_visit (old := .disabled) (ptr := 0) (mode := cancelWord old)
    call active lead.loaded area (.inl rfl)
  refine ⟨_,t,⟨front,stub,rfl,path,call⟩,?_,out,post.pc,frame.trans f,
    post.ready.trans ready,post.error.trans err,lead.append last.stage⟩
  simp [n,m]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
