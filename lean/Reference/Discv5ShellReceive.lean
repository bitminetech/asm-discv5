import Reference.Discv5ShellEndpoint
import Reference.Discv5ShellSockaddr

namespace Discv5.ShellReceive

open Discv5.ShellSockaddr (SockaddrABI)
open Discv5.ShellEndpoint (Sockaddr reference)

def packetCapacity : Nat := 1280
def senderCapacity : Nat := 128
def eventCapacity : Nat := 1336

structure Socket where
  descriptor : UInt64
  identity : Nat
  deriving DecidableEq

abbrev DescriptorTable := UInt64 → Option Nat

def Owns (table : DescriptorTable) (socket : Socket) : Prop :=
  table socket.descriptor = some socket.identity

/-- The reference distinguishes a genuine zero sample from a failed native clock
read. On Linux both outcomes encode as zero in the existing clock child ABI. -/
inductive ClockSample
  | sampled (tick : UInt64)
  | failed (errno : UInt32)
  deriving DecidableEq

def ClockSample.encoded : ClockSample → UInt64
  | .sampled tick => tick
  | .failed _ => 0

def remaining (deadline now : UInt64) : Nat :=
  deadline.toNat - now.toNat

def maxPollInterval : Nat := 2147483647

def macOSClockHorizon : Nat := (2 ^ 64 - 1) / 1000000

/-- A zero wait still permits an immediate readiness scan. A wait with no native
timeout may remain pending, and keeps accepting readiness or native failure. -/
inductive Interval
  | finite (ms : Nat)
  | infinite
  deriving DecidableEq

structure PollRequest where
  socket : Socket
  interval : Interval
  deriving DecidableEq

inductive PollReply
  | timedOut
  | signaled (revents : UInt16)
  | failed (errno : UInt32)
  deriving DecidableEq

def validError (abi : SockaddrABI) (errno : UInt32) : Prop :=
  0 < errno.toNat ∧
    match abi with
    | .linux => errno.toNat ≤ 4095
    | .macos | .windows => errno.toNat < 2 ^ 31

def PollReply.Valid (abi : SockaddrABI) (req : PollRequest) : PollReply → Prop
  | .timedOut => ∃ ms, req.interval = .finite ms
  | .signaled bits => bits ≠ 0
  | .failed errno => validError abi errno

structure ReceiveRequest where
  socket : Socket
  capacity : Nat := packetCapacity
  addressCapacity : Nat := senderCapacity
  deriving DecidableEq

/-- The success receipt accounts for the bytes removed from the socket, even
when the event contains only the requested prefix. The native sockaddr layout
is related to the normalized sender by the target boundary model. -/
structure Datagram where
  bytes : List UInt8
  sender : Sockaddr

/-- A successful native transfer has one datagram, including a zero-length
datagram. An error may leave a permitted prefix in the caller's output buffer.
Windows WSAEMSGSIZE also consumes the oversized UDP datagram after copying
its prefix. -/
inductive ReceiveReply
  | transferred (datagram : Datagram)
  | oversized (datagram : Datagram)
  | failed (errno : UInt32) (payloadWrites : List (Fin packetCapacity × UInt8))

def ReceiveReply.Valid (abi : SockaddrABI) (req : ReceiveRequest) : ReceiveReply → Prop
  | .transferred dg => abi = .windows → dg.bytes.length ≤ req.capacity
  | .oversized dg => abi = .windows ∧ req.capacity < dg.bytes.length
  | .failed errno writes => validError abi errno ∧
      (∀ byte ∈ writes, byte.1.val < req.capacity)

inductive Event
  | idle (errno : UInt64)
  | datagram (sender : Discv5.ENREndpoint.Endpoint) (bytes : List UInt8)

def tailPadding (length : Nat) : Nat := (8 - length % 8) % 8

def Event.size : Event → Nat
  | .idle _ => 24
  | .datagram _ bytes => 56 + bytes.length + tailPadding bytes.length

def Event.kind : Event → UInt64
  | .idle _ => 8
  | .datagram .. => 1

def unsupportedFamily : SockaddrABI → UInt64
  | .linux => 97
  | .macos => 47
  | .windows => 10047

def received (abi : SockaddrABI) (req : ReceiveRequest) : ReceiveReply → Event
  | .failed errno _ => .idle (UInt64.ofNat errno.toNat)
  | .oversized _ => .idle 10040
  | .transferred datagram =>
      let (status, sender) := reference datagram.sender
      if status = 0 then .idle (unsupportedFamily abi)
      else .datagram sender (datagram.bytes.take req.capacity)

theorem tailPadding_lt (length : Nat) : tailPadding length < 8 := by
  unfold tailPadding
  omega

theorem padded_fit {length : Nat} (h : length ≤ packetCapacity) :
    56 + length + tailPadding length ≤ eventCapacity := by
  have hv := tailPadding_lt length
  unfold packetCapacity at h
  unfold eventCapacity
  simp only [tailPadding] at hv ⊢
  omega

theorem received_size (abi : SockaddrABI) (socket : Socket) (r : ReceiveReply) :
    (received abi ⟨socket, packetCapacity, senderCapacity⟩ r).size ≤ eventCapacity := by
  cases r with
  | failed | oversized => simp [received, Event.size, eventCapacity]
  | transferred dg =>
    simp only [received]
    obtain ⟨status, sender⟩ := reference dg.sender
    split
    · simp [Event.size, eventCapacity]
    · apply padded_fit
      exact List.length_take_le _ _

end Discv5.ShellReceive
