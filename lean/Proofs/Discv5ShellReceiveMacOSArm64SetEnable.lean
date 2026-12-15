import Proofs.Discv5ShellReceiveMacOSArm64SetRun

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

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

theorem enable_setup {old : CancelState} (h : Active c s) (saved : SavedMode c s old)
    (pc : s.pc = sitePC c.base 123) :
    let v := restoreArgs s
    ∃ tr, tr.length = 2 ∧ Segment c.base c.stop s tr v ∧ Active c v ∧
      v.pc = sitePC c.base 125 ∧ Frame s v ∧
      request (.common .cancellationState) v = .common (.cancelState (cancelWord old) 0) ∧
      v.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      v.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      v.readReg32 (.gpr 24) = s.readReg32 (.gpr 24) := by
  let ins : Instr := .ldr .W32 .W32 false .x0 (.Offset .sp 224)
  have first := h.step pc ins (by decide) (by decide +kernel)
  have effect : (linkedProgram c.base).evalInst ins s = loadMode s :=
    localLoad32 c.base s .x0 224 h.aligned (by rw [h.stack]; exact saved.grant)
  rw [effect] at first
  have a : Active c (loadMode s) := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have p : (loadMode s).pc = sitePC c.base 124 := advance pc
  have second := a.step p (.moveWide .W64 .MOVZ .x1 0 0) (by decide) (by decide +kernel)
  have frame : Frame s (restoreArgs s) := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,rfl,first.append second,h.keep frame h.live,advance p,frame,?_,rfl,rfl,rfl⟩
  have value : s.mem.read32 (s.sp + 224) = (cancelWord old).toBitVec := by
    rw [h.stack]; exact saved.value
  unfold restoreArgs loadMode
  rw [value]
  cases old <;> rfl

def EnableSelectRun (c : Context) (s : State) (old : CancelState) (abi : ABICompletion)
    (trace : List Observation) (t : State) :=
  ∃ a b, trace = a ++ [observe (invocationInstruction Service.enableSelect.image) (restoreArgs s)] ++ b ∧
    Segment c.base c.stop s a (restoreArgs s) ∧
    Invocation c Service.enableSelect (restoreArgs s) (.common (.cancelState (cancelWord old) 0))
      abi (restoreReply c s) b t

theorem enable_select {old : CancelState} (h : Active c s) (saved : SavedMode c s old)
    (pc : s.pc = sitePC c.base 123) (abi : ABICompletion) :
    ∃ trace t, EnableSelectRun c s old abi trace t ∧ trace.length = 6 ∧ Active c t ∧
      t.pc = sitePC c.base 126 ∧ Frame s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.readReg32 (.gpr 24) = s.readReg32 (.gpr 24) := by
  obtain ⟨front,n,path,active,site,frame,args,ready,err,high⟩ := enable_setup h saved pc
  obtain ⟨stub,t,m,call,post⟩ :=
    invoke Service.enableSelect active site _ args abi (restoreReply c s)
  obtain ⟨out,f⟩ := active.unchanged post rfl
  refine ⟨_,t,⟨front,stub,rfl,path,call⟩,?_,out,post.pc,frame.trans f,
    post.ready.trans ready,post.error.trans err,?_⟩
  · simp [n,m]
  · exact (congrArg (BitVec.truncate 32) (post.kept 24 (by decide) (by decide))).trans high

end Timer

end Discv5.ShellReceive.MacOS.ARM64
