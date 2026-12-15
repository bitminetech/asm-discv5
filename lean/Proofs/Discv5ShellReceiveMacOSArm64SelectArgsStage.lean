import Proofs.Discv5ShellReceiveMacOSArm64SetStage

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


open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Zero.ARM64 (fill)
variable {p : Address} {x y : BitVec 32} {old : CancelState} {q : Queue}

def selectEnableCheck (c : Context) (old : CancelState) (abi : ABICompletion) : Contract :=
  expects (.common .cancellationState) (.common (.cancelState (cancelWord old) 0))
    c.sp (sitePC c.base 126) abi (fun dest reply => reply = restoreReply c dest)

theorem select_enable_lead {old : CancelState} (h : Active c s) (saved : SavedMode c s old)
    (pc : s.pc = sitePC c.base 123) (current : LoadedAt c s l) (area : LoadArea watch c) :
    Stage watch c s (restoreArgs s) l l 2 [] := by
  let ins : Instr := .ldr .W32 .W32 false .x0 (.Offset .sp 224)
  have first := h.step pc ins (by decide) (by decide +kernel)
  have effect : (linkedProgram c.base).evalInst ins s = loadMode s :=
    localLoad32 c.base s .x0 224 h.aligned (by rw [h.stack]; exact saved.grant)
  rw [effect] at first
  have a : Active c (loadMode s) := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have p : (loadMode s).pc = sitePC c.base 124 := advance pc
  have second := a.step p (.moveWide .W64 .MOVZ .x1 0 0) (by decide) (by decide +kernel)
  have frame : Frame s (restoreArgs s) := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  apply Stage.segment (first.append second) current (current.same frame.memory) area
  intro addr allowed o m
  simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · have frame : Apart addr s.sp 272 := by rw [h.stack]; exact (area.data _ allowed).1
    exact DataApart.load (frame.subspan 224 4 (by decide))
  · exact DataApart.quiet

theorem select_enable_stage {old : CancelState} (h : Active c s) (saved : SavedMode c s old)
    (pc : s.pc = sitePC c.base 123) (abi : ABICompletion)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ trace t, EnableSelectRun c s old abi trace t ∧ trace.length = 6 ∧ Active c t ∧
      t.pc = sitePC c.base 126 ∧ Frame s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.readReg32 (.gpr 24) = s.readReg32 (.gpr 24) ∧
      Stage watch c s t l (l.advance c Service.enableSelect.image) 14 [selectEnableCheck c old abi] := by
  obtain ⟨front,n,path,active,site,frame,args,ready,err,high⟩ := enable_setup h saved pc
  obtain ⟨stub,t,m,call,post⟩ :=
    invoke Service.enableSelect active site _ args abi (restoreReply c s)
  obtain ⟨out,f⟩ := active.unchanged post rfl
  have lead := select_enable_lead h saved pc current area
  have last := Invocation.cancel_visit (old := .disabled) (ptr := 0) (mode := cancelWord old)
    call active lead.loaded area (.inl rfl)
  refine ⟨_,t,⟨front,stub,rfl,path,call⟩,?_,out,post.pc,frame.trans f,
    post.ready.trans ready,post.error.trans err,?_,lead.append last.stage⟩
  · simp [n,m]
  · exact (congrArg (BitVec.truncate 32) (post.kept 24 (by decide) (by decide))).trans high

theorem select_args_stage (h : Active c s) (pc : s.pc = sitePC c.base 126)
    (fd : s.readReg32 (.gpr 24) = highFD x y) (read : s.mem.canRead (c.sp+264) 8 = true)
    (saved : s.mem.read64 (c.sp+264) = p) (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ trace t, trace.length = 5 ∧ Segment c.base c.stop s trace t ∧ Active c t ∧
      t.pc = sitePC c.base 131 ∧ Frame s t ∧ request (.common .select) t = waitSet p x y ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      Stage watch c s t l l 5 [] := by
  let a := put32 s 0 (highFD x y+1)
  let b := (a.writeReg64 .x1 p).advancePC
  let d := (b.writeReg64 .x2 0).advancePC
  let e := (d.writeReg64 (.gpr 3) 0).advancePC
  let t := (e.writeReg64 (.gpr 4) 0).advancePC
  have one := h.step pc (plusOne 24) (by decide) (by decide +kernel)
  rw [plus_one _ _ _ fd] at one
  have ha : Active c a := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have na : a.pc = sitePC c.base 127 := advance pc
  have ins : (linkedProgram c.base).evalInst (.ldr .W64 .X64 false .x1 (.Offset .sp 264)) a = b := by
    have word : a.mem.read64 (a.sp+264) = p := by rw [ha.stack]; exact saved
    unfold b
    rw [← word]
    exact stackLoad64 c.base a .x1 264 ha.aligned (by rw [ha.stack];exact read)
  have two := ha.step na (.ldr .W64 .X64 false .x1 (.Offset .sp 264)) (by decide) (by decide +kernel)
  rw [ins] at two
  have hb : Active c b := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nb : b.pc = sitePC c.base 128 := advance na
  have three := hb.step nb (.moveWide .W64 .MOVZ .x2 0 0) (by decide) (by decide +kernel)
  have hd : Active c d := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nd : d.pc = sitePC c.base 129 := advance nb
  have four := hd.step nd (.moveWide .W64 .MOVZ (.gpr 3) 0 0) (by decide) (by decide +kernel)
  have he : Active c e := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have ne : e.pc = sitePC c.base 130 := advance nd
  have five := he.step ne (.moveWide .W64 .MOVZ (.gpr 4) 0 0) (by decide) (by decide +kernel)
  have f : Frame s t := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,t,rfl,(((one.append two).append three).append four).append five,h.keep f h.live,
    advance ne,f,?_,rfl,rfl,?_⟩
  · change Request.common (.select (UInt32.ofBitVec (a.readReg32 (.gpr 0))) p 0 0 0) = _
    rw [show a.readReg32 (.gpr 0) = _ from placed_low s 0 _ (by decide),width_exact];rfl

  refine Stage.segment ((((one.append two).append three).append four).append five)
    current (current.same f.memory) area ?_
  intro addr m o j
  have frame : Apart addr a.sp 272 := by rw [ha.stack];exact (area.data _ m).1
  simp only [List.mem_append,List.mem_singleton] at j
  rcases j with (((rfl|rfl)|rfl)|rfl)|rfl
  · exact DataApart.quiet
  · exact DataApart.load (frame.subspan 264 8 (by decide))
  all_goals exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.ARM64
