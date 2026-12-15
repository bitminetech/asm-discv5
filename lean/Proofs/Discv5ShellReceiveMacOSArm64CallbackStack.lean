import Proofs.Discv5ShellReceiveMacOSArm64FreeCloseStage
import Proofs.Discv5ShellReceiveMacOSArm64CancelCallback
import Proofs.Discv5ShellReceiveMacOSArm64LocalFreeStage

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


variable {m : Memory} {q : Queue} {p : Address}

/-- libSystem may deliver the callback on its own aligned stack. The
dispatcher preserves the live record, and the loader's reserved bytes do
not overlap its descriptor or bitmap. -/
structure CallbackLoad (watch : Address → Prop) (c : Context) (s : State) (l : Loader) : Prop where
  current : LoadedAt (callbackContext c s.sp) s l
  area : LoadArea watch (callbackContext c s.sp)
  parcel : ParcelReads watch (callbackContext c s.sp) s
  room : NestedArea (callbackContext c s.sp)
  write : NestedWrite (callbackContext c s.sp) s.mem

def callbackChecks (c : Context) (s : State) (q : Queue) (p : Address) (free : Cleanup.FreeABI)
    (abi : ReleaseABI) :=
  let d := callbackContext c s.sp
  let close := closeCheck d (UInt32.ofBitVec (timerFD q)) (s.readReg64 .lr) abi.close abi.result
  if p = 0 then [close] else [freeCheck d p free,close]

theorem Dispatch.loaded (d : Dispatch c m s) (h : Handler c m q p) (a : Area c)
    (slide : (c.base - Linked.base) &&& 0xfff#64 = 0)
    (tls : ∀ i < 8, Apart (c.process.thread+8+BitVec.ofNat 64 i) c.process.errnoAddress 4)
    (load : CallbackLoad watch c s l) (free : Cleanup.FreeABI) (abi : ReleaseABI) :
    ∃ trace t k, CallbackRun c s q p free abi trace t ∧ trace.length ≤ 15 ∧ CallbackExit c s t q ∧
      Stage watch (callbackContext c s.sp) s t l k 31 (callbackChecks c s q p free abi) := by
  obtain ⟨entry,pc,arg⟩ := d.enter h slide
  obtain ⟨bitmap,fd,ptr,word⟩ := d.parcel h arg
  by_cases empty : p = 0
  · obtain ⟨trace,t,run,n,f,writes,stage⟩ :=
      direct_stage (callback_entry_at entry s.sp) pc bitmap fd (ptr.trans empty)
        abi.close abi.result load.parcel rfl load.current load.area
    refine ⟨trace,t,l.advance (callbackContext c s.sp) Cleanup.closeImage,⟨word,?_⟩,by omega,d.finish h a tls f ?_,?_⟩
    · rw [if_pos empty]
      obtain ⟨front,v,tail,eq,path,close⟩ := run
      exact ⟨⟨front,v,tail,eq,path,Cleanup.finish_at_stack close c.sp⟩,n⟩
    · rw [writes]
      exact (Changes.refl _ _).word _ (fun i hi => .inr ⟨i,hi,rfl⟩)
    · rw [callbackChecks,if_pos empty,← word]
      exact stage.widen (by decide)
  · obtain ⟨trace,t,run,n,f,_,writes,stage⟩ :=
      Cleanup.free_close_stage entry pc bitmap fd p ptr empty d.access a d.aligned d.scratch free
        abi.close abi.result load.parcel rfl load.current load.area load.room load.write
    refine ⟨trace,t,(l.nested (callbackContext c s.sp) Cleanup.freeSite.image).advance
      (callbackContext c s.sp) Cleanup.closeImage,⟨word,by rw [if_neg empty];exact ⟨run,n⟩⟩,by omega,d.finish h a tls f writes,?_⟩
    rw [callbackChecks,if_neg empty,← word]
    exact stage

end Timer

end Discv5.ShellReceive.MacOS.ARM64
