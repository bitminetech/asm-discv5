import Proofs.Discv5ShellReceiveMacOSX86ArmPending

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError Event received)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState Ownership Fresh reserve)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer.Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

/-- Native calls reached without a return value. All results before the
suspension are fixed, including the two poll flags and select copyout. -/
inductive PauseData (i : Input) (c : ClockReply) (plan : MacOSWait.WaitPlan) where
  | single (mode : plan = .immediate ∨ plan = .infinite)
  | singleSocket (mode : plan = .immediate ∨ plan = .infinite)
      (flags : UInt16) (ready : flags ≠ 0) (out : PollOutput)
      (ok : out.Matches (.ready (plan := plan) flags ready)) (abi : NativeVolatile)
  | registration (due : Nat) (mode : plan = .timer due) (q : OpenQueue i) (abi : SetupABI)
  | pair (due : Nat) (mode : plan = .timer due) (r : Receipt i c due)
  | pairSocket (due : Nat) (mode : plan = .timer due) (r : Receipt i c due)
      (x y : BitVec 16) (ready : x ≠ 0)
      (out : PairOutput (PairPollResult.socket (due := due) (origin := c.value.toNat) x y ready))
  | selected (due : Nat) (mode : plan = .timer due) (r : Retry i c due)
      (a : Allocation i.s i.process r.q i.owners)
  | selectedSocket (due : Nat) (mode : plan = .timer due) (r : Retry i c due)
      (a : Allocation i.s i.process r.q i.owners) (timer : Bool)
      (out : SelectOutput (SelectCompletion.socket (due := due) (origin := c.value.toNat) timer))

abbrev Pause (i : Input) (c : ClockReply) := PauseData i c (waitPlan i.s c)

def PauseData.path (tr : Trace) (v : Cpu) : Pause i c → Prop
  | .single _ => ∃ w, Waiting i c tr w ∧ v = pollAt i.exports w
  | .singleSocket _ _ _ out _ abi => SingleReceiving i c out abi tr v
  | .registration due _ q abi => AtArm i c due q abi tr v
  | .pair _ _ r =>
    AtPair i.s i.exports i.process i.api c i.old r.abi.poll.timer r.opened r.q r.result tr v
  | .pairSocket _ _ r _ _ _ out =>
    PairSuspended i.s i.exports i.process i.api c i.old r.abi r.opened r.q r.result out i.req tr v
  | .selected _ _ r a =>
    AtSelect i.s i.exports i.process i.api r.fallback a.ptr a.abi.enable tr v
  | .selectedSocket _ _ r a _ out =>
    SelectedSuspended i.s i.exports i.process i.api r.fallback a out i.req tr v

structure Protected (i : Input) (q : Queue) (p : Val) (v : Cpu) : Prop where
  socket : Owns (reserve i.table q) i.req.socket
  ready : Held i.s i.process i.old q p v.mem
  live : reserve i.table q q.fd = some q.identity

def ActiveQueue (r : Receipt i c due) (p : Val) (v : Cpu) :=
  Active r ∧ Protected i r.q p v ∧
    (i.old = .enabled → Ownership i.old ⟨.armed r.q due,reserve i.table r.q,i.old,r.q.handler⟩
      ⟨.cancelled,i.table,.enabled,r.q.previousHandler⟩)

def NoBitmap (i : Input) (q : Queue) :=
  Lifetime.Restores (Lifetime.installed i.table i.owners i.old q)
    i.table i.owners i.old q i.req.socket

def PauseData.ownership (v : Cpu) : Pause i c → Prop
  | .single .. | .singleSocket .. => Owns i.table i.req.socket
  | .registration _ _ q _ => OwnsQueue i.old i.table q.q ∧ Protected i q.q 0 v ∧
    NoBitmap i q.q ∧ (i.old = .enabled →
      Ownership i.old ⟨.callable q.q,reserve i.table q.q,i.old,q.q.handler⟩
        ⟨.cancelled,i.table,.enabled,q.q.previousHandler⟩)
  | .pair _ _ r => ActiveQueue r 0 v ∧ NoBitmap i r.q
  | .pairSocket due _ r .. =>
    Active r ∧ Disarmed i.old i.table r.q due ∧ Owns i.table i.req.socket
  | .selected _ _ r a =>
    ActiveQueue r.toReceipt a.ptr v ∧ a.ptr ≠ 0 ∧ a.Restored i.old i.table i.req
  | .selectedSocket _ _ r a .. =>
    Active r.toReceipt ∧ a.Restored i.old i.table i.req ∧ Owns i.table i.req.socket

end Timer.Exchange

end Discv5.ShellReceive.MacOS.X86_64
