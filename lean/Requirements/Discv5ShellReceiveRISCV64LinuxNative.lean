import Models.Discv5ShellReceiveRISCV64LinuxReplay

namespace Discv5.ShellReceive.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

def observedClock (reply : Discv5.ShellNow.Reply) : ClockSample :=
  match reply with
  | .time _ => .sampled (UInt64.ofBitVec (Discv5.ShellNow.reference reply))
  | .error errno _ _ => .failed (UInt32.ofNat errno)

theorem observed_clock_word (reply : Discv5.ShellNow.Reply) :
    (observedClock reply).encoded.toBitVec = Discv5.ShellNow.reference reply := by
  cases reply <;> rfl

def requestedMillis (deadline : UInt64) (first : ClockCompletion) : Nat :=
  remaining deadline (observedClock first.reply).encoded

structure PollReceipt (request : PollRequest) (c : PollCompletion) : Prop where
  reply : c.reply.Valid .linux request
  events : match c.reply with
    | .timedOut => c.revents = some 0
    | .signaled bits => c.revents = some bits.toBitVec
    | .failed _ => c.revents = none ∨ c.revents = some 0
  noResidual : request.interval = .infinite → c.residual = none
  normalizedResidual : ∀ sec ns, c.residual = some (sec, ns) →
    sec.toNat < 2 ^ 63 ∧ ns.toNat < 1000000000

structure ConfirmReceipt (deadline : UInt64) (first second : ClockCompletion) where
  samples : LinuxWait.Samples
  reads : samples.Reads (observedClock first.reply) (observedClock second.reply)
  elapsed : samples.TimerFired (LinuxWait.relativeNs deadline (observedClock first.reply))

inductive WaitResult
  | idle (errno : UInt64)
  | ready

def pollResult : PollReply → WaitResult
  | .timedOut => .idle 0
  | .signaled _ => .ready
  | .failed errno => .idle (UInt64.ofNat errno.toNat)

inductive WaitPlan (socket : Socket) (deadline : UInt64)
    (first : ClockCompletion) (primary : PollCompletion) : WaitResult → Type where
  | terminal (done : primary.reply = .timedOut → requestedMillis deadline first = 0) :
      WaitPlan socket deadline first primary (pollResult primary.reply)
  | confirm (positive : 0 < requestedMillis deadline first)
      (expired : primary.reply = .timedOut) (second : ClockCompletion)
      (receipt : ConfirmReceipt deadline first second)
      (finished : deadline.toNat ≤ (observedClock second.reply).encoded.toNat) :
      WaitPlan socket deadline first primary (.idle 0)
  | fallback (positive : 0 < requestedMillis deadline first)
      (expired : primary.reply = .timedOut) (second : ClockCompletion)
      (receipt : ConfirmReceipt deadline first second)
      (ahead : (observedClock second.reply).encoded.toNat < deadline.toNat)
      (following : PollCompletion) (valid : PollReceipt ⟨socket, .infinite⟩ following) :
      WaitPlan socket deadline first primary (pollResult following.reply)

/-- The native sockaddr decoder uses the actual kernel-written scratch bytes,
with untouched parts outside the returned sockaddr left in their original state. -/
def ReceivedSockaddr (place : Placement) (trap : Machine) (c : ReceiveCompletion) :
    Discv5.ShellEndpoint.Sockaddr :=
  Discv5.ShellEndpoint.LinuxRISCV64.fields
    (memoryView place {trap with mem := receiveMemory place trap c}) (readGPR trap (r 14))

structure ReceiveReceipt (socket : Socket) (c : ReceiveCompletion) : Prop where
  reply : c.reply.Valid .linux ⟨socket, packetCapacity, senderCapacity⟩
  sender : ∀ place trap packet, c.reply = .transferred packet →
    Discv5.ShellEndpoint.reference (ReceivedSockaddr place trap c) =
      Discv5.ShellEndpoint.reference packet.sender

inductive Delivery (socket : Socket) : WaitResult → Type where
  | idle (errno : UInt64) : Delivery socket (.idle errno)
  | receive (completion : ReceiveCompletion) (receipt : ReceiveReceipt socket completion) :
      Delivery socket .ready

def Delivery.event {socket result} : Delivery socket result → Event
  | .idle errno => .idle errno
  | .receive completion _ =>
    received .linux ⟨socket, packetCapacity, senderCapacity⟩ completion.reply

structure Exchange (socket : Socket) (deadline : UInt64) where
  first : ClockCompletion
  liveClock : ∃ sample, first.reply = .time sample
  primary : PollCompletion
  finite : PollReceipt ⟨socket, .finite (requestedMillis deadline first)⟩ primary
  outcome : WaitResult
  waits : WaitPlan socket deadline first primary outcome
  delivery : Delivery socket outcome

end Discv5.ShellReceive.RISCV64.Linux
