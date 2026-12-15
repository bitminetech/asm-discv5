import Proofs.Discv5ShellReceiveMacOSArm64ReleaseSpace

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

structure ReleaseABI where
  guard : ABICompletion
  close : ABICompletion
  result : Cleanup.CloseResult
  restore : ABICompletion

def ReleaseRun (c : Context) (s : State) (old : CancelState) (q : Queue) (abi : ReleaseABI)
    (tr : List Observation) (t : State) :=
  ∃ g p k a v w,
    tr = g ++ p ++ k ++ a ∧ GuardRun releaseGuard c s old abi.guard g v ∧
    Segment c.base c.stop v p (closeReady v) ∧
    (closeReady v).mem.read64 (c.process.thread+8) = q.previousHandler.toBitVec ∧
    (closeReady v).mem.read32 (c.sp+208) = q.fd.toBitVec.truncate 32 ∧
    LocalRun c (closeReady v) abi.close abi.result k w ∧
    RestoreRun c w old abi.restore a t

variable {old : CancelState} {q : Queue}

theorem release_run (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 147)
    (space : ReleaseSpace c s.mem old q) (abi : ReleaseABI) :
    ∃ tr t, ReleaseRun c s old q abi tr t ∧ tr.length = 25 ∧ Active c t ∧
      t.pc = sitePC c.base 158 ∧ SavedFrame s t ∧ Kept s t ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.mem = released c s.mem abi.result ∧
      t.mem.read64 (c.process.thread+8) = q.previousHandler.toBitVec := by
  obtain ⟨front,v,run,n,active,site,f,count,err⟩ := guard_run releaseGuard h pc old abi.guard
  obtain ⟨path,k,pop,awake,atCall,arg,args,ready,code,writes⟩ :=
    unlink_run active site (by rw [f.memory]; exact space.pop)
  rw [f.memory] at writes
  obtain ⟨buf,fd,oldHead⟩ := space.unlinked
  rw [← writes] at buf fd oldHead
  obtain ⟨tail,w,body,m,ok,restorePC,kept,ready',code',mem⟩ :=
    close_direct a awake atCall arg buf abi.close abi.result
  rw [writes] at mem
  have mode := released_mode a space abi.result (t := w) mem
  obtain ⟨final,t,back,l,act,dest,frame,flags,error⟩ := restore ok mode restorePC abi.restore
  have result : t.mem = released c s.mem abi.result := frame.memory.trans mem
  refine ⟨_,t,⟨front,path,tail,final,v,w,rfl,run,pop,oldHead,fd,body,back⟩,?_,act,dest,
    released_saved a h act space abi.result result,((f.args.trans args).trans kept).trans frame.args,
    flags.trans (ready'.trans (ready.trans count)),error.trans (code'.trans (code.trans err)),result,?_⟩
  · simp [n,k,m,l]
  · rw [result]; exact released_head space abi.result

def ReleaseIdle (c : Context) (s : State) (old : CancelState) (q : Queue) (abi : ReleaseABI)
    (trace : List Observation) (out : State) :=
  ∃ front t tail, trace = front ++ tail ∧ ReleaseRun c s old q abi front t ∧ Segment c.base c.stop t tail out

theorem release_idle (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 147)
    (space : ReleaseSpace c s.mem old q) (abi : ReleaseABI)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (noneReady : s.readReg64 (.gpr 22) = 0)
    (code : UInt64) (err : s.readReg64 (.gpr 23) = code.toBitVec) :
    ∃ trace out, ReleaseIdle c s old q abi trace out ∧ trace.length = 39 ∧
      Reloaded s out ∧ out.mem = idleBytes (released c s.mem abi.result) c.event code.toBitVec ∧
      EventImage out.mem c.event (.idle code) := by
  obtain ⟨front,v,path,n,act,site,saved,_,count,error,mem,_⟩ := release_run a h pc space abi
  have zero : v.readReg .W32 (.gpr 22) = 0 := by
    change pollWord (v.readReg64 (.gpr 22)) = _
    rw [count,noneReady]; rfl
  obtain ⟨tail,out,k,run,rest,bytes,event⟩ := idle_exit act site zero safe code (error.trans err)
  rw [mem] at bytes
  exact ⟨_,out,⟨front,v,tail,rfl,path,run⟩,by simp [n,k],saved.reload rest,bytes,event⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
