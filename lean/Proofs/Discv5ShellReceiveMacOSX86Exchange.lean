import Proofs.Discv5ShellReceiveMacOSX86SelectDatagram
import Proofs.Discv5ShellReceiveMacOSX86PairDatagram
import Proofs.Discv5ShellReceiveMacOSX86SingleOutput
import Proofs.Discv5ShellReceiveMacOSX86RegistrationFailure

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError Event received)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState Ownership Fresh reserve)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer.Exchange

structure Input where
  s : Cpu
  exports : String → Val
  process : ProcessView
  api : Val
  rights : Clock.Rights
  req : ReceiveRequest
  table : DescriptorTable
  owners : Val → Option Nat
  old : CancelState
  grants : Discv5.Zero.X86_64.Grants

structure Loans (i : Input) : Prop where
  entry : Entry i.s i.exports i.process i.api i.rights i.req
  targets : Targets i.s
  set : SetTargets i.s
  socket : Owns i.table i.req.socket
  sender : Sender.Layout i.s i.grants
  tls : ∀ j < 2, ApartBytes i.process.errnoAddress (i.s.regs.rsp - 264 + 158 + BitVec.ofNat 64 j) 4

structure OpenQueue (i : Input) where
  q : Queue
  opened : QueueOutput
  valid : opened.opened q
  loc : Location i.s i.process q
  fresh : Fresh i.table q

structure Receipt (i : Input) (c : ClockReply) (due : Nat) extends OpenQueue i where
  abi : ExitABI
  reg : Registration c.value.toNat due
  result : RegisterOutput reg
  ok : reg.copyout = some (registrationReceipt 0)

structure Retry (i : Input) (c : ClockReply) (due : Nat) extends Receipt i c due where
  flags : BitVec 16
  nonzero : flags ≠ 0
  unreliable : flags ≠ 1
  output : PairOutput (PairPollResult.unreliableQueue (due := due) (origin := c.value.toNat)
    flags nonzero unreliable)
  choice : SetABI
  capacity : ∃ size, LiveTable (reserve i.table q) size

variable {i : Input} {c : ClockReply} {due : Nat}

def Retry.fallback (r : Retry i c due) : Fallback c due r.q :=
  ⟨i.old,r.abi,r.opened,r.valid,r.reg,r.result,r.ok,r.flags,r.nonzero,r.unreliable,r.output,r.choice⟩

theorem Retry.loans (r : Retry i c due) (g : Loans i) :
    RetryLoans i.s i.exports i.process i.api i.rights i.req i.table r.q :=
  ⟨g.entry,g.targets,g.set,r.loc,r.fresh,g.socket,r.capacity⟩

structure Final (i : Input) (c : ClockReply) (tr : Trace) (t : Cpu) (event : Event) : Prop where
  bound : tr.length ≤ 228
  clock : ClockGranted i.s i.api i.rights tr.clock
  frame : Restored i.s t
  image : EventImage i.s t event
  reference : Completion i.req (waitPlan i.s c) c.value.toNat event
  expiry : event = .idle 0 → Expiry intelScale (deadlineValue i.s).toNat c.value.toNat c.value.toNat
  socket : Owns i.table i.req.socket

theorem finalize (g : Loans i) {tr : Trace} {t : Cpu} {event : Event}
    (bound : tr.length ≤ 228) (clock : ClockGranted i.s i.api i.rights tr.clock)
    (frame : Restored i.s t) (image : EventImage i.s t event)
    (reference : Completion i.req (waitPlan i.s c) c.value.toNat event) : Final i c tr t event := by
  refine ⟨bound,clock,frame,image,reference,?_,g.socket⟩
  intro zero
  subst event
  exact zero_idle_has_clock_evidence (Nat.le_refl _) reference

end Timer.Exchange

end Discv5.ShellReceive.MacOS.X86_64
