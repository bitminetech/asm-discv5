import Proofs.Discv5ShellReceiveMacOSArm64IdleResultStage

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


open Discv5.ShellReceive (Event)
variable {old : CancelState} {q : Queue} {origin due : Nat}


def Loader.failedOpen (l : Loader) (c : Context) :=
  ((l.acquire c).advance c Service.openErrno.image).advance c Service.restore.image

def failedOpenChecks (c : Context) (old : CancelState) (abi : FailureABI) (r : QueueOutput) :=
  queueChecks c old abi.acquire r ++ [lookupCheck c 162 abi.lookup,restoreCheck c old abi.restore]

theorem no_queue_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 41)
    (read : s.mem.canRead (c.sp + 224) 4 = true)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (old : CancelState) (abi : FailureABI) (r : QueueOutput) (failed : r.failed)
    (current : LoadedAt c s l) (area : LoadArea watch c) (output : IdleArea watch c) :
    ∃ trace out, NoQueueRun c s old abi r trace out ∧ trace.length = 39 ∧ Reloaded s out ∧
      out.mem = idleBytes (queueMemory c s old r) c.event (r.errno.toBitVec.zeroExtend 64) ∧
      EventImage out.mem c.event (nativeIdle r.errno) ∧
      Stage watch c s out l (l.failedOpen c) 71 (failedOpenChecks c old abi r) := by
  obtain ⟨front,t,run,n,got,first⟩ := acquire_stage a h pc read old abi.acquire r current area
  have site := got.pc
  rw [queueDest,QueueOutput.sign failed,if_pos rfl] at site
  obtain ⟨zero,k,step,act,addr,f,ready⟩ := clear_ready got.active site
  have second := Stage.silent step first.loaded area f.memory k (by
    obtain ⟨rest,rfl,empty,_⟩ := step.uncons ⟨161,by decide⟩ site got.active.loans.idle.image
      (ins := .moveWide .W32 .MOVZ (.gpr 22) 0 0) (by decide +kernel) (n := 0) k
    rw [List.eq_nil_of_length_eq_zero empty]
    intro o mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl,rfl⟩)
  obtain ⟨stub,v,call,m,after,hop,g,count,code,third⟩ :=
    lookup_stage Service.openErrno loads_queue act addr abi.lookup second.loaded area
  rw [f.memory,got.errno] at code
  obtain ⟨backward,active,j⟩ := back_to_restore after hop
  have jump := Stage.silent backward third.loaded area j.memory (n := 1) rfl (by
    intro o mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl,rfl⟩)
  obtain ⟨reset,w,restoreRun,len,final,dest,l,flags,error,restorePath⟩ :=
    restore_stage active (got.mode.keep ((f.trans g).trans j)) rfl abi.restore jump.loaded area
  have clear : w.readReg64 (.gpr 22) = 0 := flags.trans (count.trans ready)
  have empty : w.readReg .W32 (.gpr 22) = 0 := by
    change pollWord (w.readReg64 (.gpr 22)) = _
    rw [clear]; rfl
  have val : w.readReg64 (.gpr 23) = (UInt64.ofNat r.errno.toNat).toBitVec := by
    refine (error.trans code).trans ?_
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  obtain ⟨tail,out,q,finish,restored,mem,image,last⟩ :=
    idle_exit_stage final dest empty safe _ val restorePath.loaded area output
  have frame := ((f.trans g).trans j).trans l
  rw [frame.memory,got.memory] at mem
  refine ⟨_,out,⟨front,zero,stub,reset,tail,t,v,w,rfl,run,step,call,backward,restoreRun,finish⟩,
    ?_,got.saved.reload (frame.saved.reload restored),?_,image,?_⟩
  · simp [n,k,m,len,q]
  · rw [mem]
    have eq : (UInt64.ofNat r.errno.toNat).toBitVec = r.errno.toBitVec.zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    rw [eq]
  · exact first.append (second.append (third.append (jump.append (restorePath.append last))))

end Timer

end Discv5.ShellReceive.MacOS.ARM64
