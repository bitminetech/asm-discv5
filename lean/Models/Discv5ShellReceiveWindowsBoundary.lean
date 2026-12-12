import Proofs.Baseline
import Reference.Discv5ShellReceiveWindowsWait

namespace Discv5.ShellReceive.WindowsBoundary

open Discv5.Baseline

/-- A WSAPOLLFD on both 64-bit Windows targets has an eight-byte SOCKET,
two 16-bit flag fields, and four bytes of tail padding. -/
structure PollCall where
  record : Address
  count : BitVec 32
  timeout : BitVec 32
  descriptor : Address
  events : BitVec 16
  deriving DecidableEq

def PollCall.arguments (call : PollCall) (socket : Socket) (milliseconds : Nat) : Prop :=
  call.count = 1 ∧ call.timeout.toNat = milliseconds ∧
  milliseconds ≤ maxPollInterval ∧ call.descriptor = socket.descriptor.toBitVec ∧
  call.events = 0x0100

inductive PollCompletion
  | timedOut
  | signaled (revents : BitVec 16) (nonzero : revents ≠ 0)
  | failed (error : UInt32) (valid : validError .windows error) (revents : Option (BitVec 16))

def PollCompletion.status : PollCompletion → BitVec 32
  | .timedOut => 0
  | .signaled .. => 1
  | .failed .. => -1

def PollCompletion.revents : PollCompletion → Option (BitVec 16)
  | .timedOut => some 0
  | .signaled flags _ => some flags
  | .failed _ _ flags => flags

def PollCompletion.operationResult (completion : PollCompletion) (request : PollRequest) :
    WindowsWait.Result (.poll request) :=
  match completion with
  | .timedOut => .timedOut request
  | .signaled flags nonzero => .signaled request (UInt16.ofBitVec flags)
      (fun zero => nonzero (congrArg UInt16.toBitVec zero))
  | .failed .. => .pollFailed request

def PollCompletion.lastError : PollCompletion → Option UInt32
  | .failed error _ _ => some error
  | _ => none

structure ReceiveCall where
  descriptor : Address
  payload : Address
  capacity : BitVec 32
  flags : BitVec 32
  sender : Address
  senderLength : Address
  senderCapacity : BitVec 32
  deriving DecidableEq

def ReceiveCall.arguments (call : ReceiveCall) (socket : Socket) : Prop :=
  call.descriptor = socket.descriptor.toBitVec ∧ call.capacity.toNat = packetCapacity ∧
  call.flags = 0 ∧ call.senderCapacity.toNat = Discv5.ShellReceive.senderCapacity

/-- Synchronous recvfrom may copy a packet prefix on failure. The sender
loan and its length word are separate from the payload loan. On success the
native sender encoding is related to the normalized reference sender by the
target's checked endpoint reader. -/
structure ReceiveCompletion (socket : Socket) where
  reply : ReceiveReply
  valid : reply.Valid .windows ⟨socket, packetCapacity, senderCapacity⟩
  senderPatches : List (Fin senderCapacity × UInt8)
  senderLength : Option (BitVec 32)

def ReceiveCompletion.status {socket : Socket} (c : ReceiveCompletion socket) : BitVec 32 :=
  match c.reply with
  | .transferred datagram => BitVec.ofNat 32 datagram.bytes.length
  | .failed .. | .oversized .. => -1

def ReceiveCompletion.lastError {socket : Socket} (c : ReceiveCompletion socket) : Option UInt32 :=
  match c.reply with
  | .transferred _ => none
  | .oversized _ => some 10040
  | .failed error _ => some error

def ReceiveCompletion.payloadPatches {socket : Socket}
    (c : ReceiveCompletion socket) : List (Nat × UInt8) :=
  match c.reply with
  | .transferred datagram | .oversized datagram =>
      ((datagram.bytes.take packetCapacity).zipIdx).map fun (byte, index) => (index, byte)
  | .failed _ patches => patches.map fun (index, byte) => (index.val, byte)

theorem ReceiveCompletion.payload_offsets {socket : Socket} (c : ReceiveCompletion socket) (pair : Nat × UInt8)
    (listed : pair ∈ c.payloadPatches) : pair.1 < packetCapacity := by
  cases reply : c.reply with
  | transferred data | oversized data =>
    simp only [ReceiveCompletion.payloadPatches, reply, List.mem_map] at listed
    obtain ⟨item, member, rfl⟩ := listed
    exact Nat.lt_of_lt_of_le (by simpa only [Nat.add_zero] using List.snd_lt_of_mem_zipIdx member) (List.length_take_le _ _)
  | failed error patches =>
    simp only [ReceiveCompletion.payloadPatches, reply, List.mem_map] at listed
    obtain ⟨item, _, rfl⟩ := listed
    exact item.1.isLt

theorem ReceiveCompletion.lastError_valid {socket : Socket} (c : ReceiveCompletion socket)
    {e : UInt32} (error : c.lastError = some e) : validError .windows e := by
  obtain ⟨reply, valid, _, _⟩ := c
  cases reply with
  | transferred => simp [lastError] at error
  | oversized =>
      simp only [lastError, Option.some.injEq] at error
      rw [← error]
      unfold validError
      decide
  | failed =>
      simp only [lastError, Option.some.injEq] at error
      subst e
      exact valid.1

/-- The private packet bytes are excluded from the observations. The
native return status and addresses written by the transport are public. -/
def ReceiveCompletion.publicPayloadOffsets {socket : Socket} (c : ReceiveCompletion socket) :
    List Nat := c.payloadPatches.map Prod.fst

end Discv5.ShellReceive.WindowsBoundary
