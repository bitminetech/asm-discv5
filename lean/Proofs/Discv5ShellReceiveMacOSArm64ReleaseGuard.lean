import Proofs.Discv5ShellReceiveMacOSArm64LocalClose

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

def guardArgs (s : State) := (((s.writeReg32 .x0 0).advancePC).writeReg64 .x1 0).advancePC

structure GuardSite (slot : Nat) where
  site : Service.Site (slot+2) (.common .cancellationState)
  fit : slot+1 < Linked.words.length
  mode : decode (Linked.words[slot]'(by have := fit; omega)) = some (.moveWide .W32 .MOVZ .x0 0 0)
  null : decode (Linked.words[slot+1]'fit) = some (.moveWide .W64 .MOVZ .x1 0 0)

def releaseGuard : GuardSite 147 :=
  ⟨Service.disableRelease,by decide,by decide +kernel,by decide +kernel⟩

def allocationGuard : GuardSite 97 :=
  ⟨Service.disableAllocate,by decide,by decide +kernel,by decide +kernel⟩

def GuardRun {slot : Nat} (i : GuardSite slot) (c : Context) (s : State) (old : CancelState)
    (abi : ABICompletion) (trace : List Observation) (t : State) :=
  ∃ path stub, trace = path ++ [observe (invocationInstruction i.site.image) (guardArgs s)] ++ stub ∧
    Segment c.base c.stop s path (guardArgs s) ∧
    Invocation c i.site (guardArgs s) (.common (.cancelState 0 0)) abi
      (setCancelReturn c.process s.mem 0 (cancelWord old)) stub t

theorem guard_run {slot : Nat} (i : GuardSite slot) (h : Active c s)
    (pc : s.pc = sitePC c.base slot) (old : CancelState) (abi : ABICompletion) :
    ∃ trace t, GuardRun i c s old abi trace t ∧ trace.length = 6 ∧ Active c t ∧
      t.pc = sitePC c.base (slot+3) ∧ Frame s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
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
  refine ⟨_,t,⟨_,stub,rfl,first.append second,call⟩,?_,live,post.pc,
    frame.trans f,post.ready,post.error⟩
  simp [n]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
