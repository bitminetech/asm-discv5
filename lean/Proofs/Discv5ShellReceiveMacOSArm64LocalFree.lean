import Proofs.Discv5ShellReceiveMacOSArm64FreeClose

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

open Cleanup (FreeClose FreeABI Scratch CloseResult closeWrites)

structure HeapClose (c : Context) (m : Memory) (p : Address) : Prop where
  queue : m.canRead (c.sp+208) 4 = true
  bitmap : m.canRead (c.sp+264) 8 = true
  pointer : m.read64 (c.sp+264) = p
  nonnull : p ≠ 0
  frame : m.canWrite c.sp 272 = true
  scratch : Scratch c m c.sp

def LocalFree (c : Context) (s : State) (p : Address) (free : FreeABI)
    (abi : ABICompletion) (r : CloseResult) (tr : List Observation) (t : State) :=
  ∃ tail, tr = [observe (.bl LocalCall.cleanup.displacement) s] ++ tail ∧
    Segment c.base c.stop s [observe (.bl LocalCall.cleanup.displacement) s] (child c.base s) ∧
    Cleanup.descriptor (child c.base s) = s.mem.read32 (c.sp+208) ∧
    FreeClose c (child c.base s) p free abi r tail t

theorem local_free (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 154)
    (arg : s.readReg64 .x0 = c.sp+208) (buf : HeapClose c s.mem p)
    (free : FreeABI) (abi : ABICompletion) (r : CloseResult) :
    ∃ tr t, LocalFree c s p free abi r tr t ∧ tr.length = 16 ∧ Active c t ∧ t.pc = sitePC c.base 155 ∧
      Kept s t ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ Changes (closeWrites c c.sp) s.mem t.mem := by
  obtain ⟨run,entry,start,ret,sp,mem,ptr,kept,count,error⟩ := child_call h pc arg
  let v := child c.base s
  have addr : v.readReg64 .x0 + 56 = c.sp+264 := by
    rw [show v.readReg64 .x0 = _ from ptr,BitVec.add_assoc];rfl
  have bytes : v.mem = s.mem := mem
  have stack : v.sp = c.sp := sp.trans h.stack
  have bitmap : v.mem.canRead (v.readReg64 .x0 + 56) 8 = true := by
    rw [addr,bytes]; exact buf.bitmap
  have fd : v.mem.canRead (v.readReg64 .x0) 4 = true := by
    rw [show v.readReg64 .x0 = _ from ptr,bytes]; exact buf.queue
  have word : Cleanup.bitmapWord v = p := by rw [Cleanup.bitmapWord,addr,bytes];exact buf.pointer
  have access : Access c v.mem := by rw [bytes]; exact ⟨h.loans,buf.frame⟩
  have align : v.spAligned = true := by unfold State.spAligned;rw [sp];exact h.aligned
  obtain ⟨trace,t,path,n,f,acc,writes⟩ := Cleanup.free_close entry start bitmap fd p word buf.nonnull
    access a align (by rw [bytes,stack];exact buf.scratch) free abi r
  have args : Kept v t := ⟨f.saved 19 (by decide) (by decide),
    f.saved 20 (by decide) (by decide),f.saved 21 (by decide) (by decide)⟩
  have active := h.replace (f.stack.trans sp) (kept.trans args) f.live acc.loans
  refine ⟨_,t,⟨trace,rfl,run,?_,path⟩,?_,active,f.pc.trans ret,kept.trans args,
    (f.saved 22 (by decide) (by decide)).trans count,(f.saved 23 (by decide) (by decide)).trans error,?_⟩
  · rw [Cleanup.descriptor,ptr,mem]
  · simp [n]
  · rw [← bytes,← stack]; exact writes

end Timer

end Discv5.ShellReceive.MacOS.ARM64
