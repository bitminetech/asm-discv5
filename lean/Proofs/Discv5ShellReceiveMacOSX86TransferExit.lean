import Proofs.Discv5ShellReceiveMacOSX86SenderFrame

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellEndpoint.X86_64 (Entry Completed EventGranted Frame readEndpoint)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Zero.X86_64 (Grants)

structure DeliveryLoans (s u : Cpu) (process : ProcessView) (exports : String → Val) : Prop where
  receive : ReceiveLoans s u process exports
  forward : u.flags.df = false
  sender : u.regs.r8 = u.regs.rsp + 16
  child : canonical (LocalCall.target s.rip .endpoint) = true
  unsupported : canonical (s.rip + 874) = true
  jump : canonical (s.rip + 896) = true
  fields : EndpointSeparate s u.regs.r12
  header : Excludes s (HeaderApart u.regs.r12)
  packet : Excludes s (PacketApart u.regs.r12)
  padding : ∀ len : Val, len ≤ 1280 → Excludes s (fun a =>
    ApartBytes (u.regs.r12 + (len + 56)) a (padCount len))

theorem transferred_fits {req : ReceiveRequest} (reply : NativeReceive req)
    (packet : Datagram) (transferred : reply.reply = .transferred packet)
    (capacity : req.capacity = packetCapacity) :
    reply.value ≤ 1280 ∧ reply.value.toNat = (packet.bytes.take req.capacity).length := by
  simp only [NativeReceive.value, transferred, List.length_take, capacity, packetCapacity]
  have h : min 1280 packet.bytes.length ≤ 1280 := Nat.min_le_left ..
  change min 1280 packet.bytes.length % 2^64 ≤ 1280 ∧ min 1280 packet.bytes.length % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨h, rfl⟩

theorem receive_transferred_exit {s u : Cpu} {req : ReceiveRequest} {exports : String → Val}
    {process : ProcessView} (grant : DeliveryLoans s u process exports)
    (live : u.ms = none) (pc : u.rip = s.rip + 783)
    (volatile : NativeVolatile) (reply : NativeReceive req) (packet : Datagram)
    (transferred : reply.reply = .transferred packet)
    (sender : SenderReceipt (atReceive exports u) reply) (capacity : req.capacity = packetCapacity)
    (g : Grants) (entry : Entry .macos g
      (senderChild (completedReceive exports process u volatile reply))) :
    let r := completedReceive exports process u volatile reply
    let api := atReceive exports u
    let child := senderChild r
    ∃ front suffix tail t out,
      Segment s.rip (continuation s) u [observe u (importedCall receiveImport)] (beforeReceiveStub u) ∧
      ImportedExec s.rip receiveImport (beforeReceiveStub u)
        [observe (beforeReceiveStub u) (ripJump (receiveImport.pointerSlot - (receiveImport.trampoline + 6)))]
        api ∧ api.rip = exports "_recvfrom" ∧
      Segment s.rip (continuation s) r front child ∧ front.length = 6 ∧
      child.rip = LocalCall.target s.rip .endpoint ∧
      Discv5.ShellEndpoint.X86_64.continuation child = LocalCall.link s.rip .endpoint ∧
      Completed .macos (LocalCall.target s.rip .endpoint) (LocalCall.link s.rip .endpoint) child suffix t ∧
      (∀ obs ∈ suffix, EventGranted .macos g child obs) ∧ suffix.length ≤ 28 ∧
      Segment s.rip (continuation s) t tail out ∧ tail.length ≤ 30 ∧ Restored s out ∧
      Frame child t.mem ∧ t.regs.rax = (reference packet.sender).1 ∧
      readEndpoint t.mem (u.regs.r12 + 16) = (reference packet.sender).2 ∧
      t.regs.r14 = reply.value ∧ t.regs.r12 = u.regs.r12 ∧ out.mem = senderMemory t := by
  let h := grant.receive
  let r := completedReceive exports process u volatile reply
  have away : u.rip ≠ continuation s := by rw [pc]; exact h.outside 153
  have stable := receive_transfer_stable h live pc reply packet transferred capacity
  have landing : canonical (pcAt s.rip 154 + 3 + 2 + 73) = true := by
    change canonical (s.rip + 788#64 + 3 + 2 + 73) = true
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using h.landing
  obtain ⟨front, suffix, t, call, stub, name, setup, k, done, grants, bound, next, stack,
      status, address, frame, preserved, length, event⟩ :=
    native_transfer_to_endpoint volatile packet transferred sender capacity grant.sender
      h.stable.image h.stable.imports h.target h.imports pc live away stable.image
      (fun i _ _ => h.outside i) landing grant.child g entry
  obtain ⟨_, _, _, rpc, rsp, active, _, memory⟩ :=
    receive_native_segment h.stable.image h.stable.imports h.target h.imports pc live away process volatile reply
  have saved : Stable s exports r.mem := by
    rw [show r.mem = _ from memory, receive_success_copyout _ _ _ packet transferred]
    exact stable
  have ptr : r.regs.r12 = u.regs.r12 :=
    (receive_api_state (exports := exports) live pc h.target).2.2.2.2
  have forward : r.flags.df = false := by
    change (atReceive exports u).flags.df = false
    unfold atReceive beforeReceiveStub
    rw [import_execution s.rip receiveImport u live pc h.target]
    exact grant.forward
  obtain ⟨resumed, df⟩ := sender_frame (r := r) rpc active grant.child entry done frame saved
    (by rw [ptr]; exact grant.fields)
    (by rw [show r.regs.rsp = _ from rsp]; exact h.buffers.map (fun _ x => x.link))
  have fit : t.regs.r14 ≤ 1280 := length ▸ (transferred_fits reply packet transferred capacity).1
  have loans : OutputLoans s t :=
    ⟨⟨resumed.image,resumed.saved⟩, stack.trans h.sp, df.trans forward, h.outside, grant.unsupported,
      grant.jump, h.valid, by rw [event]; exact grant.header, by rw [event]; exact grant.packet,
      by rw [event]; exact grant.padding _ fit⟩
  obtain ⟨tail, out, final, n, _, restored, bytes⟩ := sender_finished loans next preserved.1 fit
  obtain ⟨childPC, childRet, _⟩ := sender_link rpc active grant.child
  exact ⟨front, suffix, tail, t, out, call, stub, name, setup, k, childPC, childRet, done, grants, bound, final,
    n, restored, frame, status, address, length, event, bytes⟩

end Discv5.ShellReceive.MacOS.X86_64
