import Proofs.Discv5ShellReceiveMacOSArm64EventImage
import Proofs.Discv5ShellReceiveMacOSArm64CopyoutFrame

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity eventCapacity tailPadding)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellEndpoint.ARM64 (Completed Granted Frame Preserved readEndpoint)

open Discv5.ShellReceive (received senderCapacity)
open Discv5.ShellReceive.ARM64.Linux (payload_value payload_written)

def PayloadApart (sp dest : Address) : Prop :=
  ∀ i < packetCapacity, let p := dest + BitVec.ofNat 64 (56+i)
    Apart p (sp + 64) senderCapacity ∧ Apart p (sp + 192) 4

theorem transfer_data {req : ReceiveRequest} (s : State) (process : ProcessView)
    (reply : NativeReceive req) (packet : Datagram) (transfer : reply.reply = .transferred packet)
    (size : req.capacity = packetCapacity) (dest : Address)
    (payload : s.readReg64 .x1 = dest + 56)
    (source : s.readReg64 (.gpr 4) = s.sp + 64) (len : s.readReg64 (.gpr 5) = s.sp + 192)
    (apart : PayloadApart s.sp dest) :
    PayloadBytes (receiveReturn process s reply).memory dest (packet.bytes.take req.capacity) := by
  intro i
  let bytes := packet.bytes.take req.capacity
  have limit : bytes.length ≤ packetCapacity := by
    simp only [bytes, List.length_take, size]; exact Nat.min_le_left ..
  let p := dest + BitVec.ofNat 64 (56+i.val)
  let data := s.mem.writeBytes (dest + 56) (bytes.map UInt8.toBitVec)
  let sender := partialWrite data (s.sp+64) reply.senderBytes
  have value : data.read8 p = bytes[i].toBitVec := by
    have written := payload_value s.mem (dest + 56) bytes
      (by unfold packetCapacity at limit; omega) i
    rw [payload_written, BitVec.add_assoc] at written
    unfold p
    rw [BitVec.ofNat_add]; exact written
  obtain ⟨first, second⟩ := apart i.val (Nat.lt_of_lt_of_le i.isLt limit)
  have same : sender.cells p = data.cells p := partial_outside data reply.senderBytes first
  have keep : (receiveReturn process s reply).memory.cells p = data.cells p := by
    simp only [receiveReturn, transfer, ordinaryReturn, Option.elim_none, source, len, payload]
    cases reply.returnedLength with
    | none => exact same
    | some n => exact (word_outside sender n.toBitVec second).trans same
  change (receiveReturn process s reply).memory.read8 p = _
  unfold Memory.read8
  rw [keep]
  exact value

theorem payload_after_endpoint {base : Address} {r t : State} {bytes : List UInt8}
    (pc : r.pc = sitePC base receiveSignSlot.val) (frame : Frame (senderChild base r) t)
    (bound : bytes.length ≤ packetCapacity)
    (data : PayloadBytes r.mem (r.readReg64 (.gpr 21)) bytes) :
    PayloadBytes t.mem (r.readReg64 (.gpr 21)) bytes := by
  have stable := sender_frame pc frame
  intro i
  have separate : ¬ Within (r.readReg64 (.gpr 21) + 16) 32
      (r.readReg64 (.gpr 21) + BitVec.ofNat 64 (56+i.val)) := by
    rintro ⟨k, hk, hit⟩
    change _ = r.readReg64 (.gpr 21) + 16#64 + BitVec.ofNat 64 k at hit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at hit
    have same := congrArg BitVec.toNat hit
    have hi := i.isLt
    unfold packetCapacity at bound
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 56+i.val < 2^64),
      Nat.mod_eq_of_lt (by omega : 16+k < 2^64)] at same
    omega
  unfold Memory.read8
  rw [stable.1 _ separate]
  exact data i

theorem sender_image {req : ReceiveRequest} {t : State}
    (reply : NativeReceive req) (packet : Datagram) (transfer : reply.reply = .transferred packet)
    (capacity : req.capacity = packetCapacity)
    (status : t.readReg64 .x0 = (reference packet.sender).1)
    (address : readEndpoint t.mem (t.readReg64 (.gpr 21) + 16) = (reference packet.sender).2)
    (length : t.readReg64 (.gpr 22) = reply.value)
    (copy : PayloadBytes t.mem (t.readReg64 (.gpr 21)) (packet.bytes.take req.capacity))
    (memory : (emittedOutput t).mem = senderMemory t) :
    EventImage (emittedOutput t).mem (t.readReg64 (.gpr 21)) (received .macos req reply.reply) := by
  rw [transfer, memory]
  simp only [received, senderMemory, status]
  by_cases zero : (reference packet.sender).1 = 0
  · rw [if_pos zero, if_pos zero]
    exact idle_image _ _ 47
  · rw [if_neg zero, if_neg zero]
    have bound : (packet.bytes.take req.capacity).length ≤ packetCapacity := by
      rw [List.length_take, capacity]; exact Nat.min_le_left ..
    have len : (t.readReg64 (.gpr 22)).toNat = (packet.bytes.take req.capacity).length := by
      rw [length, X86_64.NativeReceive.value, transfer]
      simp only [List.length_take, BitVec.toNat_ofNat] at bound ⊢
      unfold packetCapacity at bound
      exact Nat.mod_eq_of_lt (by omega)
    have result := packet_image _ _ _ _ _ bound len address copy
    rw [paddedMemory, ← len, BitVec.ofNat_add, BitVec.ofNat_toNat] at result
    rw [BitVec.add_assoc]
    exact result

end Discv5.ShellReceive.MacOS.ARM64
