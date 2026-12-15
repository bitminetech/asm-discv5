import Proofs.Discv5ShellReceiveMacOSArm64SelectAllocate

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

def DropDisabled (c : Context) (s : State) (old : CancelState) (q : Queue)
    (get : ABICompletion) (abi : ReleaseABI) (tr : List Observation) (out : State) :=
  ∃ front v w release u tail,
    tr = front ++ [observe (.b 28) v] ++ release ++ tail ∧
    LookupRun c Service.allocationErrno s get front v ∧
    Segment c.base c.stop v [observe (.b 28) v] w ∧ DisabledRelease c w old q abi release u ∧
    Segment c.base c.stop u tail out

theorem drop_disabled (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 140)
    (space : ReleaseSpace c s.mem old q) (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (clear : s.readReg64 (.gpr 22) = 0) (err : UInt32) (value : s.mem.read32 c.process.errnoAddress = err.toBitVec)
    (get : ABICompletion) (abi : ReleaseABI) :
    ∃ trace out, DropDisabled c s old q get abi trace out ∧ trace.length = 40 ∧
      Reloaded s out ∧ EventImage out.mem c.event (nativeIdle err) := by
  obtain ⟨front,v,call,n,act,site,f,flags,code⟩ := lookup Service.allocationErrno loads_alloc h pc get
  have branchPC : v.pc = sitePC c.base 143 := site
  have skip := act.step branchPC (.b 28) (by decide) (by decide +kernel)
  let w := v.setPC (v.pc+28)
  have g : Frame v w := ⟨rfl,Kept.of_regs rfl,rfl⟩
  have nextPC : w.pc = sitePC c.base 150 := by
    change v.pc+28 = _
    rw [branchPC]; simp [sitePC,BitVec.add_assoc]
  obtain ⟨release,u,run,k,live,atExit,saved,_,count,error,_,_⟩ :=
    release_disabled a (act.keep g act.live) nextPC (by rw [g.memory,f.memory];exact space) abi
  have low : u.readReg .W32 (.gpr 22) = 0 := by
    change pollWord (u.readReg64 (.gpr 22)) = _
    rw [count,show w.readReg64 (.gpr 22) = _ from flags,clear]; rfl
  have result : u.readReg64 (.gpr 23) = (UInt64.ofNat err.toNat).toBitVec := by
    rw [error,show w.readReg64 (.gpr 23) = _ from code,value]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  obtain ⟨tail,out,m,path,restored,_,image⟩ := idle_exit live atExit low safe _ result
  exact ⟨_,out,⟨front,v,w,release,u,tail,rfl,call,skip,run,path⟩,by simp [n,k,m],
    (saved_trans (f.trans g).saved saved).reload restored,image⟩

def allocFailure (c : Context) (s : State) (err : UInt32) :=
  allocateSetReturn c.process s.mem none (4 * countWords c s) err

def NoSet (c : Context) (s : State) (old : CancelState) (q : Queue) (err : UInt32)
    (choice : SetABI) (get : ABICompletion) (abi : ReleaseABI) (tr : List Observation) (out : State) :=
  ∃ front v tail, tr = front ++ tail ∧ AllocateRun c s old choice (allocFailure c s err) front v ∧
    DropDisabled c v old q get abi tail out

theorem no_set (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 97)
    (space : ReleaseSpace c s.mem old q) (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (clear : s.readReg64 (.gpr 22) = 0) (first : s.mem.canRead (c.sp+200) 4 = true)
    (err : UInt32) (choice : SetABI) (get : ABICompletion) (abi : ReleaseABI) :
    ∃ trace out, NoSet c s old q err choice get abi trace out ∧ trace.length = 58 ∧
      Reloaded s out ∧ EventImage out.mem c.event (nativeIdle err) := by
  obtain ⟨front,v,alloc,n,live,site,_,mem,_,_,count,_⟩ :=
    allocate h pc first space.close.queue old choice (allocFailure c s err) (h.loans.word a.errno err.toBitVec)
  have f : Changes (working c) s.mem v.mem := by
    rw [mem]
    exact (Changes.refl (working c) s.mem).word err.toBitVec (a := c.process.errnoAddress)
      (fun i hi => .inr (.inr ⟨i,hi,rfl⟩))
  have value : v.mem.read32 c.process.errnoAddress = err.toBitVec := by
    rw [mem]; exact read_errno_write _ _ _
  obtain ⟨tail,out,path,k,restored,image⟩ :=
    drop_disabled a live site (space.preserve a f) safe (count.trans clear) err value get abi
  exact ⟨_,out,⟨front,v,tail,rfl,alloc,path⟩,by simp [n,k],(working_saved a h live f).reload restored,image⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
