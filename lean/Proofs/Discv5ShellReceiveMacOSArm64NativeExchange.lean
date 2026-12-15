import Proofs.Discv5ShellReceiveMacOSArm64Exchange

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer


open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns Event validError received)
open Discv5.ShellReceive.MacOSQueue (Queue Ownership Fresh reserve)
open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult pollCompletion)
open Now (savedBase ReturnedFrame)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}


structure Datagram (req : ReceiveRequest) where
  abi : ABICompletion
  reply : NativeReceive req
  copy : NativeCopy reply

def Terminal {due origin : Nat} (poll : PairPollResult due origin) :=
  match poll with | .unreliableQueue .. => False | _ => True

def nativePoll {due origin : Nat} (poll : PairPollResult due origin) (terminal : Terminal poll) :
    TimedCall origin due :=
  .poll poll (by cases poll <;> exact terminal)

/-- A completed system interaction. Each constructor contains native results
and ABI choices, independent of the machine's final state or trace. -/
inductive ResponseData (i : Input) (samples : ClockSamples) (plan : MacOSWait.WaitPlan) where
  | single (mode : plan = .immediate ∨ plan = .infinite)
      (poll : SocketPoll (plan)) (out : PollOutput) (valid : out.Matches poll)
      (wait lookup : ABICompletion) (udp : Datagram i.req)
  | noQueue (due : Nat) (mode : plan = .timer due)
      (abi : FailureABI) (r : QueueOutput) (failed : r.failed)
  | registration (due : Nat) (mode : plan = .timer due) (q : OpenQueue i)
      (reg : Registration samples.origin due) (out : RegisterOutput reg)
      (errno : UInt32) (failed : Failure reg errno)
  | pair (due : Nat) (mode : plan = .timer due) (r : TimerReceipt i samples due)
      (poll : PairPollResult due samples.origin) (out : PairOutput poll)
      (terminal : Terminal poll)
      (udp : Datagram i.req)
  | noSet (due : Nat) (mode : plan = .timer due)
      (r : Retry i samples due) (errno : UInt32) (positive : validError .macos errno)
  | selected (due : Nat) (mode : plan = .timer due) (r : Retry i samples due)
      (a : Allocation i r.queue) (selection : SelectCompletion due samples.origin)
      (out : SelectOutput selection) (udp : Datagram i.req)

abbrev Response (i : Input) (samples : ClockSamples) :=
  ResponseData i samples (samples.wait i.s)

def ResponseData.finish : Response i samples → Exit
  | .single _ poll _ _ _ _ udp => poll.finish i.req udp.reply.reply
  | .noQueue _ _ _ r _ => .returned (nativeIdle r.errno)
  | .registration _ _ _ _ _ errno _ | .noSet _ _ _ errno _ => .returned (nativeIdle errno)
  | .pair _ _ _ poll _ terminal udp =>
      (nativePoll poll terminal).finish i.req udp.reply.reply
  | .selected _ _ r _ selection _ udp =>
      (TimedCall.selected r.flags r.nonzero r.unreliable selection).finish i.req udp.reply.reply

def PairPath (r : TimerReceipt i samples due) (poll : PairPollResult due samples.origin)
    (out : PairOutput poll) (udp : Datagram i.req) (tr : Trace) (t : State) :=
  if (match poll with | .socket .. => true | _ => false) then
    TimedReceive i.s i.api i.exports i.process samples due i.old r.queue r.abi r.opened
    r.reg r.result r.wait poll out udp.abi udp.reply tr t
  else IdleRun i.s i.api i.exports i.process samples due i.old r.queue r.abi r.opened
    r.reg r.result r.wait poll out tr t

def SelectPath (r : Retry i samples due) (a : Allocation i r.queue)
    (udp : Datagram i.req) (tr : Trace) (t : State) :
    (selection : SelectCompletion due samples.origin) → SelectOutput selection → Prop
  | .socket timer, out => SelectedReceive i.s i.api i.exports i.process a.addr (r.fallback a)
      timer out udp.abi udp.reply tr t
  | selection, out => SelectedIdle i.s i.api i.exports i.process i.req a.addr (r.fallback a)
      selection out tr t

def ResponseData.run (tr : Trace) (t : State) : Response i samples → Prop
  | .single _ poll out _ wait lookup udp =>
    PollRun i.s i.api i.exports i.process samples (out.calls i.process wait udp.abi lookup)
      poll udp.reply ⟨tr.start,tr.timed⟩ t
  | .noQueue _ _ abi r _ =>
    AllocationFailure i.s i.api i.exports i.process samples i.old abi r tr t
  | .registration due _ q reg out _ _ =>
    RegisterFailure i.s i.api i.exports i.process samples due i.old q.queue q.abi q.opened reg out tr t
  | .pair _ _ r poll out _ udp => PairPath r poll out udp tr t
  | .noSet due _ r errno _ =>
    WithoutSet i.s i.api i.exports i.process samples due i.old r.queue r.abi r.opened r.reg r.result
      r.wait (.unreliableQueue r.flags r.nonzero r.unreliable) r.output r.choice errno tr t
  | .selected _ _ r a selection out udp => SelectPath r a udp tr t selection out

def ResponseData.resources : Response i samples → Prop
  | .single .. => Owns i.table i.req.socket
  | .noQueue .. => NoResource i.old i.table (UInt64.ofBitVec (i.s.mem.read64 (i.process.thread+8)))
  | .registration _ _ q .. =>
    OwnsQueue i.old i.table q.queue ∧ Owns (reserve i.table q.queue) i.req.socket ∧
      Abort i.old i.table q.queue ∧ Detached i.old i.table q.queue
  | .pair due _ r .. => Closed i r.queue due
  | .noSet due _ r .. => Closed i r.queue due
  | .selected due _ r a .. => Closed i r.queue due ∧ a.Restored

def Verified (r : Response i samples) :=
  ∃ tr t event, r.run tr t ∧ r.finish = .returned event ∧ Final i samples tr t event ∧ r.resources

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
