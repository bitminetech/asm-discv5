import Proofs.Discv5ShellReceiveMacOSArm64ReceiveOverlay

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


open Discv5.ShellReceive (packetCapacity senderCapacity eventCapacity)
open Discv5.ShellSockaddr.ARM64 (Within)
variable {req : ReceiveRequest}

def receiveWrite (c : Context) (a : Address) :=
  localWrite c a ∨ Within c.event eventCapacity a

structure ReceiveArea (watch : Address → Prop) (c : Context) : Prop where
  data : PayloadArea watch c
  keep : ∀ j ∈ armImages, ∀ pending, (pending = true → j.eager = false) →
    Binding.Footprint (c.base-Linked.base) j pending (fun a => ¬ receiveWrite c a)

theorem receive_changes (args : request (.common .receive) s = receiveArg c req)
    (cap : req.capacity = packetCapacity) (reply : NativeReceive req) :
    Changes (receiveWrite c) s.mem (receiveReturn c.process s reply).memory := by
  obtain ⟨x,y,z⟩ := receive_addresses args
  have frame : Changes.Allows (receiveWrite c) c.sp 272 := fun i hi => .inl (.inl ⟨i,hi,rfl⟩)
  have event : Changes.Allows (receiveWrite c) c.event eventCapacity := fun i hi => .inr ⟨i,hi,rfl⟩
  have tls : Changes.Allows (receiveWrite c) c.process.errnoAddress 4 :=
    fun i hi => .inl (.inr ⟨i,hi,rfl⟩)
  have bytes (data : List UInt8) :
      Changes (receiveWrite c) s.mem (s.mem.writeBytes (c.event+56) ((data.take req.capacity).map UInt8.toBitVec)) := by
    apply (Changes.refl _ _).bytes
    apply event.part 56
    simp only [List.length_map,List.length_take,cap]
    unfold packetCapacity eventCapacity
    omega
  have prepare {m : Memory} (h : Changes (receiveWrite c) s.mem m) :
      Changes (receiveWrite c) s.mem
        (reply.returnedLength.elim (partialWrite m (c.sp+64) reply.senderBytes)
          (fun len => (partialWrite m (c.sp+64) reply.senderBytes).write32 (c.sp+192) len.toBitVec)) := by
    have copied := h.sparse reply.senderBytes (frame.part 64 senderCapacity (by decide))
    cases reply.returnedLength with
    | none => exact copied
    | some k => exact copied.word _ (frame.part 192 4 (by decide))
  simp only [receiveReturn,ordinaryReturn,x,y,z]
  cases reply.reply with
  | transferred packet => exact prepare (bytes packet.bytes)
  | failed err touched =>
    have data := (Changes.refl _ s.mem).sparse touched (event.part 56 packetCapacity (by decide))
    exact (prepare data).word _ tls
  | oversized _ => exact prepare (.refl _ _)

theorem loaded_receive {v : State} (current : LoadedAt c v l) (area : LoadArea watch c)
    (output : ReceiveArea watch c) (args : request (.common .receive) v = receiveArg c req)
    (cap : req.capacity = packetCapacity) (reply : NativeReceive req) (abi : ABICompletion) :
    LoadedAt c (completedReceive c.base c.exports c.process v abi reply) (l.advance c receiveImport) := by
  refine ⟨current.table.after_call (Binding.table_space _ _ area.stack) receiveSite.member
    output.keep ?_,current.support_after receiveSite⟩
  exact receive_changes args cap reply

end Timer

end Discv5.ShellReceive.MacOS.ARM64
