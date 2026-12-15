import Proofs.Discv5ShellReceiveMacOSTailClear
import Proofs.Discv5ShellReceiveMacOSArm64PayloadOverlay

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
variable {edits : ByteEdits} {req : ReceiveRequest}

structure PayloadArea (watch : Address → Prop) (c : Context) : Prop where
  loader : ∀ a, Binding.LoaderByte (c.base-Linked.base) c.sp a → Apart a c.event eventCapacity
  header : ∀ a, watch a → Apart a c.event 56

theorem receive_addresses (args : request (.common .receive) s = receiveArg c req) :
    s.readReg64 .x1 = c.event+56 ∧ s.readReg64 (.gpr 4) = c.sp+64 ∧
    s.readReg64 (.gpr 5) = c.sp+192 := by
  simp only [request,receiveArg,Request.common.injEq,X86_64.NativeRequest.datagram.injEq] at args
  exact ⟨args.2.1,args.2.2.2.2.1,args.2.2.2.2.2⟩

theorem receive_overlay (reply : NativeReceive req) (cap : req.capacity = packetCapacity)
    (a : request (.common .receive) s = receiveArg c req)
    (b : request (.common .receive) t = receiveArg c req)
    (mem : t.mem = Binding.overlay edits s.mem)
    (supported : Binding.Supported (c.base-Linked.base) c.sp edits)
    (area : LoadArea watch c) (payload : PayloadArea watch c) :
    Binding.replyWith edits (receiveReturn c.process s reply) = receiveReturn c.process t reply := by
  obtain ⟨x,y,z⟩ := receive_addresses a
  obtain ⟨x',y',z'⟩ := receive_addresses b
  have data : ∀ w ∈ edits, Apart w.1 (c.event+56) packetCapacity :=
    fun w m => (payload.loader _ (supported w m)).subspan 56 _ (by decide)
  have source : ∀ w ∈ edits, Apart w.1 (c.sp+64) senderCapacity :=
    fun w m => (area.data _ (.inl (supported w m))).1.subspan 64 _ (by decide)
  have size : ∀ w ∈ edits, Apart w.1 (c.sp+192) 4 :=
    fun w m => (area.data _ (.inl (supported w m))).1.subspan 192 _ (by decide)
  have error : ∀ w ∈ edits, Apart w.1 c.process.errnoAddress 4 :=
    fun w m => (area.data _ (.inl (supported w m))).2
  have taken (bytes : List UInt8) : ∀ w ∈ edits, Apart w.1 (c.event+56)
      ((bytes.take req.capacity).map UInt8.toBitVec).length := by
    intro w m j hj
    simp only [List.length_map,List.length_take,cap] at hj
    exact data w m j (by omega)
  simp only [receiveReturn,x,y,z,x',y',z',mem,ordinaryReturn,Binding.replyWith]
  cases reply.reply <;> cases reply.returnedLength <;>
    simp only [Option.elim_none,Option.elim_some,
      overlay_payload _ _ _ (taken _),overlay_partial _ _ _ data,overlay_partial _ _ _ source,
      Binding.overlay_dword _ _ _ _ size,Binding.overlay_dword _ _ _ _ error]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
