import Proofs.Discv5ShellReceiveMacOSArm64PollStage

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


def lookupCheck (c : Context) (n : Nat) (abi : ABICompletion) : Contract :=
  expects (.common .errnoPointer) (.common .errno) c.sp (sitePC c.base (n+1)) abi
    (fun dest reply => reply.value = c.process.errnoAddress ∧ reply.memory = dest.mem)

theorem errno_read_stage {slot : Nat} (access : Loads slot) (h : Active c s)
    (pc : s.pc = sitePC c.base (slot+1)) (ptr : s.readReg64 .x0 = c.process.errnoAddress)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    let t := storeError s
    ∃ tr, tr.length = 2 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      t.pc = sitePC c.base (slot+3) ∧ Frame s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = (s.mem.read32 c.process.errnoAddress).zeroExtend 64 ∧
      Stage watch c s t l l 2 [] := by
  have first := h.step pc loadErrno (by have := access.fits; omega) access.load
  rw [load_errno_execution _ _ (by rw [ptr];exact h.loans.readable)] at first
  have act : Active c (readErrno s) := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nextPC : (readErrno s).pc = sitePC c.base (slot+2) := advance pc
  have second := act.step nextPC capture access.fits access.move
  rw [capture_execution] at second
  have frame : Frame s (storeError s) := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,rfl,first.append second,h.keep frame h.live,advance nextPC,frame,rfl,?_,?_⟩
  · rw [← ptr]; rfl
  · apply Stage.segment (first.append second) current (current.same frame.memory) area
    intro addr allowed o m
    simp only [List.singleton_append,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · have apart := (area.data _ allowed).2
      rw [← ptr] at apart
      apply DataApart.load
      simpa [evalAddrMode,MemWidth.bytes] using apart
    · exact DataApart.quiet

theorem lookup_stage {n : Nat} (i : ErrnoSite n) (access : Loads n) (h : Active c s)
    (pc : s.pc = sitePC c.base n) (abi : ABICompletion)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ trace t, LookupRun c i s abi trace t ∧ trace.length = 6 ∧ Active c t ∧
      t.pc = sitePC c.base (n+3) ∧ Frame s t ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = (s.mem.read32 c.process.errnoAddress).zeroExtend 64 ∧
      Stage watch c s t l (l.advance c i.image) 14 [lookupCheck c n abi] := by
  obtain ⟨stub,v,m,call,post⟩ := invoke i h pc (.common .errno) rfl abi (errnoPointer c s)
  obtain ⟨a,f⟩ := h.unchanged post rfl
  have first := (call.lookup_visit h current area).stage
  obtain ⟨path,k,run,act,dest,frame,ready,val,last⟩ :=
    errno_read_stage access a post.pc post.value first.loaded area
  rw [f.memory] at val
  refine ⟨_,_,⟨stub,v,path,rfl,call,run⟩,?_,act,dest,f.trans frame,ready.trans post.ready,val,first.append last⟩
  simp [m,k]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
