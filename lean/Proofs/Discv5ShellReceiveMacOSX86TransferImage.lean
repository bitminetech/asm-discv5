import Proofs.Discv5ShellReceiveMacOSX86TransferExit
import Proofs.Discv5ShellReceiveX86_64LinuxDeliver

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

open Discv5.ShellReceive.X86_64.Linux
  (PayloadBytes EventImage idle_header_image read_packet_image padded_count_nat writePartial writeBytes)
open Discv5.ShellReceive (received senderCapacity eventCapacity)
open Discv5.Bucket.X86_64 (writeN_outside)

structure PayloadApart (u : Cpu) (a : Val) : Prop where
  sender : ApartBytes (u.regs.rsp + 16) a senderCapacity
  length : ApartBytes (u.regs.rsp + 144) a 4
  link : WordApart (u.regs.rsp - 8) a

def PayloadLoans (u : Cpu) := ∀ i < packetCapacity,
  PayloadApart u (u.regs.r12 + BitVec.ofNat 64 (56 + i))

theorem transfer_data {u : Cpu} {req : ReceiveRequest}
    (reply : NativeReceive req) (packet : Datagram) (transfer : reply.reply = .transferred packet)
    (capacity : req.capacity = packetCapacity) (base : Val)
    (ptr : u.regs.rsi = base + 56)
    (apart : ∀ i < packetCapacity, let a := base + BitVec.ofNat 64 (56 + i)
      ApartBytes u.regs.r8 a senderCapacity ∧ ApartBytes u.regs.r9 a 4) :
    PayloadBytes (reply.memory u) base (packet.bytes.take req.capacity) := by
  intro i hi
  let bytes := packet.bytes.take req.capacity
  have n : bytes.length ≤ packetCapacity := by simp [bytes, capacity, Nat.min_le_left]
  have fit : i < packetCapacity := Nat.lt_of_lt_of_le hi n
  let a := base + BitVec.ofNat 64 (56+i)
  let data := writeBytes u.mem u.regs.rsi bytes
  have value : data.read a = bytes[i].toBitVec := by
    have actual := transfer_bytes u.mem u.regs.rsi bytes 0 i hi (by unfold packetCapacity at n; omega)
    have addr : a = u.regs.rsi + BitVec.ofNat 64 (0+i) := by
      rw [ptr, Nat.zero_add, BitVec.add_assoc, show (56 : Val) = BitVec.ofNat 64 56 by rfl,
        ← BitVec.ofNat_add]
    rw [addr]; exact actual
  obtain ⟨first, second⟩ := apart i fit
  let sender := writePartial data u.regs.r8 reply.senderBytes
  have before : sender.read a = bytes[i].toBitVec :=
    (partial_outside data reply.senderBytes first).trans value
  simp only [NativeReceive.memory, transfer]
  cases reply.returnedLength with
  | none => exact before
  | some len => exact (writeN_outside sender _ _ (len.toBitVec.zeroExtend 64) 4 second).trans before

theorem sender_image {s t out : Cpu} {req : ReceiveRequest}
    (reply : NativeReceive req) (packet : Datagram) (transfer : reply.reply = .transferred packet)
    (capacity : req.capacity = packetCapacity)
    (status : t.regs.rax = (reference packet.sender).1)
    (address : readEndpoint t.mem (s.regs.rdx + 16) = (reference packet.sender).2)
    (length : t.regs.r14 = reply.value) (event : t.regs.r12 = s.regs.rdx)
    (copy : PayloadBytes t.mem s.regs.rdx (packet.bytes.take req.capacity))
    (memory : out.mem = senderMemory t) :
    EventImage s out (received .macos req reply.reply) := by
  rw [transfer]
  simp only [received]
  rw [senderMemory, status, event, length] at memory
  by_cases zero : (reference packet.sender).1 = 0
  · rw [if_pos zero] at memory ⊢
    exact idle_header_image s out t.mem 47 memory
  · rw [if_neg zero] at memory ⊢
    obtain ⟨bounded, size⟩ := transferred_fits reply packet transfer capacity
    apply read_packet_image s out t.mem _ _ (by simp [capacity, Nat.min_le_left]) copy address
    have l : BitVec.ofNat 64 (packet.bytes.take req.capacity).length = reply.value := by
      rw [← size, BitVec.ofNat_toNat]; rfl
    have count : padCount reply.value = Discv5.ShellReceive.tailPadding
        (packet.bytes.take req.capacity).length := by
      rw [← size]; exact padded_count_nat _ bounded
    rw [memory, deliveredMemory, count, BitVec.ofNat_add, l,
      BitVec.add_comm (BitVec.ofNat 64 56)]
    rfl

end Discv5.ShellReceive.MacOS.X86_64
