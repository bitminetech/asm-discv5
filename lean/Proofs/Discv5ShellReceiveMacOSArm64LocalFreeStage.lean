import Proofs.Discv5ShellReceiveMacOSArm64FreeCloseStage
import Proofs.Discv5ShellReceiveMacOSArm64LocalFree

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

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

variable {l : Loader}

theorem local_free_stage (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 154)
    (arg : s.readReg64 .x0 = c.sp+208) (buf : HeapClose c s.mem p)
    (free : FreeABI) (abi : ABICompletion) (r : CloseResult)
    (current : LoadedAt c s l) (load : LoadArea watch c) (room : NestedArea c) (write : NestedWrite c s.mem) :
    ∃ tr t, LocalFree c s p free abi r tr t ∧ tr.length = 16 ∧ Active c t ∧ t.pc = sitePC c.base 155 ∧
      Kept s t ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ Changes (closeWrites c c.sp) s.mem t.mem ∧
      Stage watch c s t l ((l.nested c Cleanup.freeSite.image).advance c Cleanup.closeImage) 32
        [freeCheck c p free, closeCheck c (UInt32.ofBitVec (s.mem.read32 (c.sp+208))) (sitePC c.base 155) abi r] := by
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
  have lead : Stage watch c s v l l 1 [] := by
    apply Stage.silent run current load mem rfl
    intro o m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,rfl⟩
  obtain ⟨trace,t,path,n,f,acc,writes,last⟩ := Cleanup.free_close_stage entry start bitmap fd p word buf.nonnull
    access a align (by rw [bytes,stack];exact buf.scratch) free abi r (parcel_frame load ptr) stack lead.loaded load room
      (by rw [bytes];exact write)
  rw [Cleanup.descriptor,ptr,mem,ret] at last
  have args : Kept v t := ⟨f.saved 19 (by decide) (by decide),
    f.saved 20 (by decide) (by decide),f.saved 21 (by decide) (by decide)⟩
  have active := h.replace (f.stack.trans sp) (kept.trans args) f.live acc.loans
  refine ⟨_,t,⟨trace,rfl,run,?_,path⟩,?_,active,f.pc.trans ret,kept.trans args,
    (f.saved 22 (by decide) (by decide)).trans count,(f.saved 23 (by decide) (by decide)).trans error,?_,lead.append last⟩
  · rw [Cleanup.descriptor,ptr,mem]
  · simp [n]
  · rw [← bytes,← stack]; exact writes

end Timer

end Discv5.ShellReceive.MacOS.ARM64
