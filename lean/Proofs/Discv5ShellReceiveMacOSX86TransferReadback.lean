import Proofs.Discv5ShellReceiveMacOSX86TransferImage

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

open Discv5.ShellReceive.X86_64.Linux (PayloadBytes EventImage idle_header_image)
open Discv5.ShellReceive (received eventCapacity)
open Discv5.ShellEndpoint.X86_64 (outputRegion output)
open Discv5.Baseline (Region)

theorem payload_after_endpoint {s r t : Cpu} {bytes : List UInt8}
    (pc : r.rip = pcAt s.rip 154) (live : r.ms = none)
    (target : canonical (LocalCall.target s.rip .endpoint) = true)
    (length : bytes.length ≤ packetCapacity)
    (room : r.regs.r12.toNat + eventCapacity ≤ 2^64)
    (loans : PayloadLoans r) (copy : PayloadBytes r.mem r.regs.r12 bytes)
    (frame : Frame (senderChild r) t.mem) :
    PayloadBytes t.mem r.regs.r12 bytes := by
  obtain ⟨_, _, mem, ptr, _⟩ := sender_link pc live target
  intro i hi
  have fit := Nat.lt_of_lt_of_le hi length
  have apart : ¬ (outputRegion (senderChild r)).Contains
      (r.regs.r12 + BitVec.ofNat 64 (56+i)) := by
    unfold outputRegion output
    rw [ptr]
    change ¬ ((r.regs.r12 + 16).toNat ≤ _ ∧ _ < (r.regs.r12 + 16).toNat + 32)
    unfold eventCapacity at room
    unfold packetCapacity at fit
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
    change ¬ ((r.regs.r12.toNat + 16) % 2^64 ≤ _ ∧
      _ < (r.regs.r12.toNat + 16) % 2^64 + 32)
    omega
  rw [frame _ apart, mem, (loans i fit).link.read]
  exact copy i hi

theorem transfer_payload {s u t : Cpu} {req : ReceiveRequest}
    {exports : String → Val} {process : ProcessView} (grant : DeliveryLoans s u process exports)
    (live : u.ms = none) (pc : u.rip = s.rip + 783)
    (volatile : NativeVolatile) (reply : NativeReceive req) (packet : Datagram)
    (transfer : reply.reply = .transferred packet) (capacity : req.capacity = packetCapacity)
    (event : u.regs.r12 = s.regs.rdx) (ptr : u.regs.rsi = u.regs.r12 + 56)
    (size : u.regs.r9 = u.regs.rsp + 144) (apart : PayloadLoans u)
    (room : u.regs.r12.toNat + eventCapacity ≤ 2^64)
    (frame : Frame (senderChild (completedReceive exports process u volatile reply)) t.mem) :
    PayloadBytes t.mem s.regs.rdx (packet.bytes.take req.capacity) := by
  let h := grant.receive
  let r := completedReceive exports process u volatile reply
  obtain ⟨_, data, source, len, dest⟩ :=
    receive_api_state (exports := exports) live pc h.target
  have copied := transfer_data (u := atReceive exports u) reply packet transfer capacity
    u.regs.r12 (data.trans ptr) (by
      intro i hi
      rw [source, len, size, grant.sender]
      exact ⟨(apart i hi).sender, (apart i hi).length⟩)
  have away : u.rip ≠ continuation s := by rw [pc]; exact h.outside 153
  obtain ⟨_, _, _, rpc, rsp, active, _, mem⟩ :=
    receive_native_segment h.stable.image h.stable.imports h.target h.imports pc live away process volatile reply
  have output : r.regs.r12 = u.regs.r12 := dest
  have bound : (packet.bytes.take req.capacity).length ≤ packetCapacity := by
    rw [List.length_take, capacity]; exact Nat.min_le_left ..
  have safe : PayloadLoans r := by
    intro i hi
    rw [output]
    obtain ⟨a, b, c⟩ := apart i hi
    constructor <;> rw [show r.regs.rsp = _ from rsp] <;> assumption
  have dataIn : PayloadBytes r.mem r.regs.r12 (packet.bytes.take req.capacity) := by
    rw [output, show r.mem = _ from mem, receive_success_copyout process _ _ packet transfer]
    exact copied
  have kept := payload_after_endpoint (s := s) (r := r) (t := t) rpc active grant.child
    bound (by rw [output]; exact room) safe dataIn frame
  rw [output, event] at kept
  exact kept

theorem transfer_readback {s u t out : Cpu} {req : ReceiveRequest}
    {exports : String → Val} {process : ProcessView} (grant : DeliveryLoans s u process exports)
    (live : u.ms = none) (pc : u.rip = s.rip + 783)
    (volatile : NativeVolatile) (reply : NativeReceive req) (packet : Datagram)
    (transfer : reply.reply = .transferred packet) (capacity : req.capacity = packetCapacity)
    (event : u.regs.r12 = s.regs.rdx) (ptr : u.regs.rsi = u.regs.r12 + 56)
    (size : u.regs.r9 = u.regs.rsp + 144) (apart : PayloadLoans u)
    (room : u.regs.r12.toNat + eventCapacity ≤ 2^64)
    (frame : Frame (senderChild (completedReceive exports process u volatile reply)) t.mem)
    (status : t.regs.rax = (reference packet.sender).1)
    (address : readEndpoint t.mem (u.regs.r12 + 16) = (reference packet.sender).2)
    (length : t.regs.r14 = reply.value) (base : t.regs.r12 = u.regs.r12)
    (memory : out.mem = senderMemory t) :
    EventImage s out (received .macos req reply.reply) := by
  have kept := transfer_payload (t := t) grant live pc volatile reply packet transfer capacity
    event ptr size apart room frame
  rw [event] at address
  exact sender_image reply packet transfer capacity status address length (base.trans event) kept memory

end Discv5.ShellReceive.MacOS.X86_64
