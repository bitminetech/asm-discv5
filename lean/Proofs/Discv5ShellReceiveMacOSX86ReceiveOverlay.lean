import Proofs.Discv5ShellReceiveMacOSTailClear
import Proofs.Discv5ShellReceiveMacOSX86PayloadOverlay

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive (ReceiveRequest packetCapacity senderCapacity eventCapacity)
open Discv5.ShellReceive.X86_64.Linux (writeBytes writePartial)
variable {edits : ByteEdits} {req : ReceiveRequest}

structure PayloadArea (watch : Val → Prop) (s : Cpu) : Prop where
  loader : ∀ a, Binding.LoaderByte s.rip (sp s-8) a → ApartBytes s.regs.rdx a eventCapacity
  header : ∀ a, watch a → ApartBytes s.regs.rdx a 56

theorem receive_addresses (args : request .receive u = receiveArg s req) :
    u.regs.rsi = s.regs.rdx+56 ∧ u.regs.r8 = sp s+16 ∧ u.regs.r9 = sp s+144 := by
  simp only [request,receiveArg,NativeRequest.datagram.injEq] at args
  exact ⟨args.2.1,args.2.2.2.2.1,args.2.2.2.2.2⟩

theorem overlay_field {m n : Mem} (mem : Binding.SameBytes (Binding.overlay edits m) n)
    {addr : Val} (apart : ∀ w ∈ edits, ApartBytes addr w.1 4) (v : Val) :
    Binding.SameBytes (Binding.overlay edits (m.writeSize .d addr v)) (n.writeSize .d addr v) := by
  have h := mem.writeN addr v 4
  rw [Binding.overlay_write _ _ _ _ _ apart] at h
  exact h


def withSender (m : Mem) (base len : Val) (bytes : List (Fin senderCapacity × UInt8))
    (size : Option UInt32) :=
  let sender := writePartial m base bytes
  match size with
  | some n => sender.writeSize .d len (n.toBitVec.zeroExtend 64)
  | none => sender

theorem sender_overlay {m n : Mem} (mem : Binding.SameBytes (Binding.overlay edits m) n)
    {addr ptr : Val} (source : ∀ w ∈ edits, ApartBytes addr w.1 senderCapacity)
    (len : ∀ w ∈ edits, ApartBytes ptr w.1 4)
    (bytes : List (Fin senderCapacity × UInt8)) (size : Option UInt32) :
    Binding.SameBytes (Binding.overlay edits (withSender m addr ptr bytes size))
      (withSender n addr ptr bytes size) := by
  have h := overlay_partial mem addr bytes source
  cases size with
  | none => exact h
  | some k => exact overlay_field h len (k.toBitVec.zeroExtend 64)

theorem errno_overlay {m n : Mem} (mem : Binding.SameBytes (Binding.overlay edits m) n)
    (error : ∀ w ∈ edits, ApartBytes p.errnoAddress w.1 4) (value : Val) (err : Option UInt32) :
    Binding.SameReply (Binding.replyWith edits (ordinaryReturn p m value err))
      (ordinaryReturn p n value err) := by
  cases err with
  | none => exact ⟨rfl,mem⟩
  | some k => exact ⟨rfl,overlay_field mem error (k.toBitVec.zeroExtend 64)⟩

theorem receive_overlay (reply : NativeReceive req) (cap : req.capacity = packetCapacity)
    (a : request .receive u = receiveArg s req)
    (b : request .receive v = receiveArg s req)
    (mem : Binding.SameBytes (Binding.overlay edits u.mem) v.mem)
    (supported : Binding.Supported s.rip (sp s-8) edits)
    (area : LoadArea watch s p) (payload : PayloadArea watch s) :
    Binding.SameReply (Binding.replyWith edits (receiveReturn p u reply)) (receiveReturn p v reply) := by
  obtain ⟨x,y,z⟩ := receive_addresses a
  obtain ⟨x',y',z'⟩ := receive_addresses b
  have data : ∀ w ∈ edits, ApartBytes (s.regs.rdx+56) w.1 packetCapacity :=
    fun w m => part_frame (payload.loader _ (supported w m)) 56 _ (by decide)
  have source : ∀ w ∈ edits, ApartBytes (sp s+16) w.1 senderCapacity :=
    fun w m => part_frame (area.data _ (.inl (supported w m))).2.1 16 _ (by decide)
  have size : ∀ w ∈ edits, ApartBytes (sp s+144) w.1 4 :=
    fun w m => part_frame (area.data _ (.inl (supported w m))).2.1 144 _ (by decide)
  have error : ∀ w ∈ edits, ApartBytes p.errnoAddress w.1 4 :=
    fun w m => (area.data _ (.inl (supported w m))).2.2
  have taken (bytes : List UInt8) :
      Binding.SameBytes (Binding.overlay edits (writeBytes u.mem (s.regs.rdx+56) (bytes.take req.capacity)))
        (writeBytes v.mem (s.regs.rdx+56) (bytes.take req.capacity)) := by
    refine overlay_payload mem (s.regs.rdx+56) (bytes.take req.capacity) 0 ?_
    intro w m j _ hj
    simp only [List.length_take,cap,Nat.zero_add] at hj
    exact data w m j (by omega)
  unfold receiveReturn
  refine errno_overlay ?_ error _ _
  simp only [NativeReceive.memory,x,y,z,x',y',z']
  cases reply.reply with
  | transferred packet =>
    exact sender_overlay (taken packet.bytes) source size reply.senderBytes reply.returnedLength
  | failed _ touches =>
    exact sender_overlay (overlay_partial mem _ touches data) source size reply.senderBytes reply.returnedLength
  | oversized _ =>
    exact sender_overlay mem source size reply.senderBytes reply.returnedLength

end Timer

end Discv5.ShellReceive.MacOS.X86_64
