import Proofs.Discv5ShellReceiveMacOSX86Exchange

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError Event received)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState Ownership Fresh reserve)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer.Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

structure Datagram (req : ReceiveRequest) where
  abi : NativeVolatile
  reply : NativeReceive req
  copy : NativeCopy reply

def Terminal {due origin : Nat} (poll : PairPollResult due origin) :=
  match poll with | .unreliableQueue .. => False | _ => True

def nativePoll {due origin : Nat} (poll : PairPollResult due origin) (terminal : Terminal poll) :
    TimedCall origin due :=
  .poll poll (by cases poll <;> exact terminal)

/-- A completed system interaction. Each constructor contains native results
and ABI choices, independent of the machine's final state or trace. -/
inductive ResponseData (i : Input) (c : ClockReply) (plan : MacOSWait.WaitPlan) where
  | single (mode : plan = .immediate ∨ plan = .infinite)
      (poll : SocketPoll (plan)) (out : PollOutput) (valid : out.Matches poll)
      (wait lookup : NativeVolatile) (udp : Datagram i.req)
  | noQueue (due : Nat) (mode : plan = .timer due)
      (abi : FailureABI) (r : QueueOutput) (failed : r.failed)
  | registration (due : Nat) (mode : plan = .timer due) (q : OpenQueue i) (abi : RegisterABI)
      (reg : Registration c.value.toNat due) (out : RegisterOutput reg)
      (errno : UInt32) (failed : Failure reg errno)
  | pair (due : Nat) (mode : plan = .timer due) (r : Receipt i c due)
      (poll : PairPollResult due c.value.toNat) (out : PairOutput poll)
      (terminal : Terminal poll)
      (udp : Datagram i.req)
  | noSet (due : Nat) (mode : plan = .timer due)
      (r : Retry i c due) (errno : UInt32) (positive : validError .macos errno)
  | selected (due : Nat) (mode : plan = .timer due) (r : Retry i c due)
      (a : Allocation i.s i.process r.q i.owners) (selection : SelectCompletion due c.value.toNat)
      (out : SelectOutput selection) (udp : Datagram i.req)

abbrev Response (i : Input) (c : ClockReply) :=
  ResponseData i c (waitPlan i.s c)

def ResponseData.finish : Response i c → Exit
  | .single _ poll _ _ _ _ udp => poll.finish i.req udp.reply.reply
  | .noQueue _ _ _ r _ => .returned (nativeIdle r.errno)
  | .registration _ _ _ _ _ _ errno _ | .noSet _ _ _ errno _ => .returned (nativeIdle errno)
  | .pair _ _ _ poll _ terminal udp =>
      (nativePoll poll terminal).finish i.req udp.reply.reply
  | .selected _ _ r _ selection _ udp =>
      (TimedCall.selected r.flags r.nonzero r.unreliable selection).finish i.req udp.reply.reply

def compact (tr : PollTrace) : Trace :=
  ⟨tr.entry,tr.clock,tr.dispatch,tr.setup ++ tr.finish⟩

theorem compact_length (tr : PollTrace) : (compact tr).length = tr.length := by
  simp only [compact,Trace.length,PollTrace.length,List.length_append,Nat.add_assoc]

def PairPath (r : Receipt i c due) (poll : PairPollResult due c.value.toNat)
    (out : PairOutput poll) (udp : Datagram i.req) (tr : Trace) (t : Cpu) :=
  if (match poll with | .socket .. => true | _ => false) then
    PairDatagram i.s i.exports i.process i.api c i.old r.abi r.opened r.q r.result out
      udp.abi udp.reply tr t
  else IdleRun i.s i.exports i.process i.api c i.old r.abi r.opened r.q r.result out tr t

def SelectPath (r : Retry i c due) (a : Allocation i.s i.process r.q i.owners)
    (selection : SelectCompletion due c.value.toNat) (out : SelectOutput selection)
    (udp : Datagram i.req) (tr : Trace) (t : Cpu) :=
  if (match selection with | .socket .. => true | _ => false) then
    SelectedDatagram i.s i.exports i.process i.api r.fallback a out udp.abi udp.reply tr t
  else SelectedIdle i.s i.exports i.process i.api r.fallback a out tr t

def ResponseData.run (tr : Trace) (t : Cpu) : Response i c → Prop
  | .single _ poll out _ wait lookup udp =>
    ∃ p, tr = compact p ∧ SingleRun i.s i.api i.exports i.process c
      (out.calls i.process wait udp.abi lookup) udp.reply poll p t
  | .noQueue _ _ abi r _ =>
    AllocationFailure i.s i.exports i.process i.api c i.old abi r tr t
  | .registration _ _ q abi _ out _ _ =>
    RegisterFailure i.s i.exports i.process i.api c i.old abi q.opened q.q out tr t
  | .pair _ _ r poll out _ udp => PairPath r poll out udp tr t
  | .noSet _ _ r errno _ =>
    NoBuffer i.s i.exports i.process i.api r.fallback errno tr t
  | .selected _ _ r a selection out udp => SelectPath r a selection out udp tr t

def Active (r : Receipt i c due) :=
  Armed i.old i.table r.q due ∧ r.reg.timer.Due due ∧ r.reg.timer.ActivationValid c.value.toNat

def ResponseData.resources : Response i c → Prop
  | .single .. => Owns i.table i.req.socket
  | .noQueue .. =>
    let head := UInt64.ofBitVec (i.s.mem.readSize .q (i.process.thread+8))
    Ownership i.old ⟨.start,i.table,i.old,head⟩ ⟨.disabledForAcquire,i.table,.disabled,head⟩ ∧
      Ownership i.old ⟨.disabledForAcquire,i.table,.disabled,head⟩ ⟨.returned,i.table,i.old,head⟩
  | .registration _ _ q .. =>
    OwnsQueue i.old i.table q.q ∧ Owns (reserve i.table q.q) i.req.socket ∧
      Abort i.old i.table q.q ∧ Released i.old i.table q.q
  | .pair due _ r .. => Active r ∧ Owns (reserve i.table r.q) i.req.socket ∧
      Disarmed i.old i.table r.q due
  | .noSet _ _ r .. => Active r.toReceipt ∧ Lifetime.Restores
      (Lifetime.installed i.table i.owners i.old r.q) i.table i.owners i.old r.q i.req.socket
  | .selected _ _ r a .. => Active r.toReceipt ∧ a.Restored i.old i.table i.req

def Verified (r : Response i c) :=
  ∃ tr t event, r.run tr t ∧ r.finish = .returned event ∧ Final i c tr t event ∧ r.resources

end Timer.Exchange

end Discv5.ShellReceive.MacOS.X86_64
