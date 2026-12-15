import Proofs.Discv5ShellReceiveMacOSArm64Completed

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


/-- Native calls reached without a return value. All results before the
suspension are fixed, including the two poll flags and select copyout. -/
inductive PauseData (i : Input) (samples : ClockSamples) (plan : MacOSWait.WaitPlan) where
  | single (mode : plan = .immediate ∨ plan = .infinite)
  | singleSocket (mode : plan = .immediate ∨ plan = .infinite)
      (flags : UInt16) (ready : flags ≠ 0) (out : PollOutput)
      (ok : out.Matches (.ready (plan := plan) flags ready)) (abi : ABICompletion)
  | registration (due : Nat) (mode : plan = .timer due) (q : OpenQueue i)
  | pair (due : Nat) (mode : plan = .timer due) (r : TimerReceipt i samples due)
  | pairSocket (due : Nat) (mode : plan = .timer due) (r : TimerReceipt i samples due)
      (x y : BitVec 16) (ready : x ≠ 0)
      (out : PairOutput (PairPollResult.socket (due := due) (origin := samples.origin) x y ready))
  | selected (due : Nat) (mode : plan = .timer due) (r : Retry i samples due)
      (a : Allocation i r.queue)
  | selectedSocket (due : Nat) (mode : plan = .timer due) (r : Retry i samples due)
      (a : Allocation i r.queue) (timer : Bool)
      (out : SelectOutput (SelectCompletion.socket (due := due) (origin := samples.origin) timer))

abbrev Pause (i : Input) (samples : ClockSamples) := PauseData i samples (samples.wait i.s)

def PauseData.path (tr : Trace) (v : State) : Pause i samples → Prop
  | .single _ => ∃ u, AtSingle i.s i.api i.exports i.process samples i.req tr u v
  | .singleSocket _ flags ready out _ abi =>
    SingleReceiving i.s i.api i.exports i.process samples i.req flags ready out abi tr v
  | .registration due _ q =>
    AtRegistration i.s i.api i.exports i.process samples due i.old q.abi.setup q.opened q.queue tr v
  | .pair due _ r =>
    AtPair i.s i.api i.exports i.process samples due i.old r.abi r.opened r.queue i.req r.reg r.result tr v
  | .pairSocket due _ r x y ready out =>
    PairReceiving i.s i.api i.exports i.process samples due i.old r.queue r.abi r.opened r.reg r.result
      r.wait (.socket x y ready) out i.req tr v
  | .selected _ _ r a =>
    AtSelectWait i.s i.api i.exports i.process i.req a.addr (r.fallback a) tr v
  | .selectedSocket _ _ r a timer out =>
    SelectedReceiving i.s i.api i.exports i.process i.req a.addr (r.fallback a) timer out tr v

structure Protected (i : Input) (q : Queue) (p : Address) (v : State) : Prop where
  socket : Owns (reserve i.table q) i.req.socket
  ready : CleanupReady (context i.s i.exports i.process) v.mem q p
  live : reserve i.table q q.fd = some q.identity

def ActiveQueue (i : Input) (q : Queue) (due : Nat) (p : Address) (v : State) :=
  Armed i.old i.table q due ∧ Protected i q p v ∧
    (i.old = .enabled → Ownership i.old ⟨.armed q due,reserve i.table q,i.old,q.handler⟩
      ⟨.cancelled,i.table,.enabled,q.previousHandler⟩)

def NoBitmap (i : Input) (q : Queue) :=
  Lifetime.Restores (Lifetime.installed i.table i.owners i.old q)
    i.table i.owners i.old q i.req.socket

def PauseData.ownership (v : State) : Pause i samples → Prop
  | .single .. | .singleSocket .. => Owns i.table i.req.socket
  | .registration _ _ q => OwnsQueue i.old i.table q.queue ∧ Protected i q.queue 0 v ∧
    NoBitmap i q.queue ∧ (i.old = .enabled →
      Ownership i.old ⟨.callable q.queue,reserve i.table q.queue,i.old,q.queue.handler⟩
        ⟨.cancelled,i.table,.enabled,q.queue.previousHandler⟩)
  | .pair due _ r => ActiveQueue i r.queue due 0 v ∧ NoBitmap i r.queue
  | .pairSocket due _ r .. => Closed i r.queue due ∧ Owns i.table i.req.socket
  | .selected due _ r a => ActiveQueue i r.queue due a.addr v ∧ a.addr ≠ 0 ∧ a.Restored
  | .selectedSocket due _ r a .. => Closed i r.queue due ∧ Owns i.table i.req.socket ∧ a.Restored

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
