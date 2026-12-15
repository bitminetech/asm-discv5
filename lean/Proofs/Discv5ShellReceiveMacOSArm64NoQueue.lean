import Proofs.Discv5ShellReceiveMacOSArm64Acquire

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

def clearCount (s : State) := (s.writeReg32 (.gpr 22) 0).advancePC

theorem clear_ready (h : Active c s) (pc : s.pc = sitePC c.base 161) :
    let t := clearCount s
    ∃ tr, tr.length = 1 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      t.pc = sitePC c.base 162 ∧ Frame s t ∧ t.readReg64 (.gpr 22) = 0 := by
  have path := h.step pc (.moveWide .W32 .MOVZ (.gpr 22) 0 0) (by decide) (by decide +kernel)
  have f : Frame s (clearCount s) := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  exact ⟨_,rfl,path,h.keep f h.live,advance pc,f,rfl⟩

def back : Instr := .b (-40)

theorem back_to_restore (h : Active c s) (pc : s.pc = sitePC c.base 165) :
    let t := s.setPC (sitePC c.base 155)
    Segment c.base c.stop s [observe back s] t ∧ Active c t ∧ Frame s t := by
  have path := h.step pc back (by decide) (by decide +kernel)
  have target : (linkedProgram c.base).evalInst back s = s.setPC (sitePC c.base 155) := by
    change s.setPC (s.pc + (-40#64)) = _
    rw [pc]; simp [sitePC,BitVec.add_assoc]
  rw [target] at path
  have f : Frame s (s.setPC (sitePC c.base 155)) := ⟨rfl,Kept.of_regs rfl,rfl⟩
  exact ⟨path,h.keep f h.live,f⟩

structure FailureABI where
  acquire : QueueABI
  lookup : ABICompletion
  restore : ABICompletion

def NoQueueRun (c : Context) (s : State) (old : CancelState) (abi : FailureABI)
    (r : QueueOutput) (trace : List Observation) (out : State) : Prop :=
  ∃ a b d e f t v w,
    trace = a ++ b ++ d ++ [observe back v] ++ e ++ f ∧
    AcquireRun c s old abi.acquire r a t ∧ Segment c.base c.stop t b (clearCount t) ∧
    LookupRun c Service.openErrno (clearCount t) abi.lookup d v ∧
    Segment c.base c.stop v [observe back v] (v.setPC (sitePC c.base 155)) ∧
    RestoreRun c (v.setPC (sitePC c.base 155)) old abi.restore e w ∧
    Segment c.base c.stop w f out

theorem no_queue (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 41)
    (read : s.mem.canRead (c.sp + 224) 4 = true)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (old : CancelState) (abi : FailureABI) (r : QueueOutput) (failed : r.failed) :
    ∃ trace out, NoQueueRun c s old abi r trace out ∧ trace.length = 39 ∧ Reloaded s out ∧
      out.mem = idleBytes (queueMemory c s old r) c.event (r.errno.toBitVec.zeroExtend 64) ∧
      EventImage out.mem c.event (nativeIdle r.errno) := by
  obtain ⟨front,t,run,n,got⟩ := acquire a h pc read old abi.acquire r
  have site := got.pc
  rw [queueDest,QueueOutput.sign failed,if_pos rfl] at site
  obtain ⟨zero,k,step,act,addr,f,ready⟩ := clear_ready got.active site
  obtain ⟨stub,v,call,m,after,hop,g,count,code⟩ :=
    lookup Service.openErrno loads_queue act addr abi.lookup
  rw [f.memory,got.errno] at code
  obtain ⟨backward,active,j⟩ := back_to_restore after hop
  obtain ⟨reset,w,restoreRun,len,final,dest,l,flags,error⟩ :=
    restore active (got.mode.keep ((f.trans g).trans j)) rfl abi.restore
  have clear : w.readReg64 (.gpr 22) = 0 := flags.trans (count.trans ready)
  have empty : w.readReg .W32 (.gpr 22) = 0 := by
    change pollWord (w.readReg64 (.gpr 22)) = _
    rw [clear]; rfl
  have val : w.readReg64 (.gpr 23) = (UInt64.ofNat r.errno.toNat).toBitVec := by
    refine (error.trans code).trans ?_
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  obtain ⟨tail,out,q,finish,restored,mem,image⟩ := idle_exit final dest empty safe _ val
  have frame := ((f.trans g).trans j).trans l
  rw [frame.memory,got.memory] at mem
  refine ⟨_,out,⟨front,zero,stub,reset,tail,t,v,w,rfl,run,step,call,backward,restoreRun,finish⟩,
    ?_,got.saved.reload (frame.saved.reload restored),?_,image⟩
  · simp [n,k,m,len,q]
  · rw [mem]
    have eq : (UInt64.ofNat r.errno.toNat).toBitVec = r.errno.toBitVec.zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    rw [eq]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
