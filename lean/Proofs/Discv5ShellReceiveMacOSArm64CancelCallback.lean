import Proofs.Discv5ShellReceiveMacOSArm64Cancellation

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


open Now (stackBase)
variable {table : DescriptorTable} {f : Fallback samples due q}
    {completion : SelectCompletion due samples.origin} {out : SelectOutput completion} {tr : Trace}


structure CallbackExit (c : Context) (s t : State) (q : Queue) : Prop where
  restored : Cleanup.Restored s t
  writes : Changes (closeWrites c s.sp) s.mem t.mem
  head : t.mem.read64 (c.process.thread+8) = q.handler.toBitVec
  previous : t.mem.read64 (c.sp+248) = q.previousHandler.toBitVec
  readable : t.mem.canRead (c.sp+248) 8 = true
  writable : t.mem.canWrite (c.process.thread+8) 8 = true
  removed : (unlinked c t.mem).read64 (c.process.thread+8) = q.previousHandler.toBitVec

theorem Dispatch.finish (d : Dispatch c m s) (h : Handler c m q p) (a : Area c)
    (tls : ∀ i < 8, Apart (c.process.thread+8+BitVec.ofNat 64 i) c.process.errnoAddress 4)
    (result : Cleanup.Restored s t) (writes : Changes (closeWrites c s.sp) s.mem t.mem) :
    CallbackExit c s t q := by
  have prev : t.mem.read64 (c.sp+248) = q.previousHandler.toBitVec := by
    refine Eq.trans (same_word ?_) h.previous
    intro i hi
    have frame : Within c.sp 272 (c.sp+248+BitVec.ofNat 64 i) :=
      ⟨248+i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl⟩
    refine (writes.cells _ ?_).trans (d.effect.cells _ (fun x => x.1 frame))
    rintro (spill|⟨j,hj,eq⟩)
    · exact d.frame _ frame spill
    · apply a.tls (248+i) (by omega) j hj
      rw [← eq,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  refine ⟨result,writes,?_,prev,writes.readable _ _ (d.effect.readable _ _ h.readPrev),
    (writes.writable _ _).trans ((d.effect.writable _ _).trans h.writeHead),?_⟩
  · refine Eq.trans (same_word ?_) h.head
    intro i hi
    have head : Within (c.process.thread+8) 8 (c.process.thread+8+BitVec.ofNat 64 i) := ⟨i,hi,rfl⟩
    refine (writes.cells _ ?_).trans (d.effect.cells _ (fun x => x.2 head))
    rintro (spill|⟨j,hj,eq⟩)
    · exact d.thread _ head spill
    · exact tls i hi j hj eq.symm
  · exact (read64_write64 ..).trans prev

def CallbackRun (c : Context) (s : State) (q : Queue) (p : Address)
    (free : FreeABI) (abi : ReleaseABI) (trace : List Observation) (t : State) :=
  Cleanup.descriptor s = timerFD q ∧
    if p = 0 then Cleanup.DirectRun c s abi.close abi.result trace t ∧ trace.length = 8
    else FreeClose c s p free abi.close abi.result trace t ∧ trace.length = 15

theorem cancel_callback (d : Dispatch c m s) (h : Handler c m q p) (a : Area c)
    (slide : (c.base - Linked.base) &&& 0xfff#64 = 0)
    (tls : ∀ i < 8, Apart (c.process.thread+8+BitVec.ofNat 64 i) c.process.errnoAddress 4)
    (free : FreeABI) (abi : ReleaseABI) :
    ∃ trace t, CallbackRun c s q p free abi trace t ∧ trace.length ≤ 15 ∧ CallbackExit c s t q := by
  obtain ⟨entry,pc,arg⟩ := d.enter h slide
  obtain ⟨bitmap,fd,ptr,word⟩ := d.parcel h arg
  by_cases empty : p = 0
  · obtain ⟨trace,t,run,n,f,writes⟩ :=
      Cleanup.direct entry pc bitmap fd (ptr.trans empty) abi.close abi.result
    refine ⟨trace,t,⟨word,by rw [if_pos empty];exact ⟨run,n⟩⟩,by omega,d.finish h a tls f ?_⟩
    rw [writes]
    exact (Changes.refl _ _).word _ (fun i hi => .inr ⟨i,hi,rfl⟩)
  · obtain ⟨trace,t,run,n,f,_,writes⟩ := Cleanup.free_close entry pc bitmap fd p ptr empty
      d.access a d.aligned d.scratch free abi.close abi.result
    exact ⟨trace,t,⟨word,by rw [if_neg empty];exact ⟨run,n⟩⟩,by omega,d.finish h a tls f writes⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
