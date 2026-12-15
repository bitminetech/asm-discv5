import Proofs.Discv5ShellReceiveMacOSArm64SinglePending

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


structure Input where
  s : State
  api : Address
  exports : String → Address
  process : ProcessView
  req : ReceiveRequest
  table : DescriptorTable
  owners : Address → Option Nat
  old : CancelState

structure Grants (i : Input) : Prop where
  entry : TimerLoans i.s i.api i.exports i.process
  frame : i.s.mem.canRead (savedBase i.s) 272 = true
  buffers : Buffers i.s i.process i.req
  endpoint : EndpointLayout i.s i.process
  apart : SocketApart i.s i.process
  socket : Owns i.table i.req.socket

structure OpenQueue (i : Input) where
  queue : Queue
  abi : TimerABI
  opened : QueueOutput
  valid : opened.opened queue
  fresh : Fresh i.table queue
  layout : HeadLayout i.s i.exports i.process queue

structure TimerReceipt (i : Input) (samples : ClockSamples) (due : Nat) extends OpenQueue i where
  reg : Registration samples.origin due
  result : RegisterOutput reg
  receipt : reg.copyout = some (registrationReceipt 0)
  wait : ABICompletion

structure Retry (i : Input) (samples : ClockSamples) (due : Nat) extends TimerReceipt i samples due where
  flags : BitVec 16
  nonzero : flags ≠ 0
  unreliable : flags ≠ 1
  output : PairOutput (PairPollResult.unreliableQueue (due := due) (origin := samples.origin)
    flags nonzero unreliable)
  choice : SetABI

structure Allocation (i : Input) (q : Queue) where
  addr : Address
  identity : Nat
  available : ∀ a, (bitmapBuffer addr i.req q identity).extent.Contains a → i.owners a = none
  capacity : ∃ size, LiveTable (reserve i.table q) size
  space : SetSpace (context i.s i.exports i.process) i.s.mem addr (readFD i.req) (timerFD q)
  separate : SetSeparate i.s addr i.req q
  scratch : Cleanup.Scratch (context i.s i.exports i.process) i.s.mem (savedBase i.s)
  enable : ABICompletion
  wait : ABICompletion
  free : Cleanup.FreeABI

variable {i : Input} {samples : ClockSamples} {due : Nat}

def Retry.fallback (r : Retry i samples due) (a : Allocation i r.queue) :
    Fallback samples due r.queue :=
  ⟨i.old,r.abi,r.opened,r.valid,r.reg,r.result,r.receipt,r.wait,r.flags,r.nonzero,r.unreliable,
    r.output,⟨r.choice,a.enable,a.wait⟩,a.free⟩

theorem Grants.select (g : Grants i) (r : Retry i samples due) (a : Allocation i r.queue) :
    SelectLoans i.s i.api i.exports i.process i.req i.table r.queue a.addr :=
  ⟨g.entry,g.frame,g.buffers,g.apart,r.layout,r.fresh,g.socket,a.capacity,a.space,a.scratch⟩

def Allocation.Restored {q : Queue} (a : Allocation i q) :=
  let b := bitmapBuffer a.addr i.req q a.identity
  let live := assign (Lifetime.installed i.table i.owners i.old q) b
  b.extent.Valid ∧ (∀ x, b.extent.Contains x → live.memoryOwner x = some a.identity) ∧
    (∀ x, ¬b.extent.Contains x → live.memoryOwner x = i.owners x) ∧
    Lifetime.Restores live i.table i.owners i.old q i.req.socket

structure Final (i : Input) (samples : ClockSamples) (tr : Trace) (t : State) (event : Event) : Prop where
  bound : tr.length ≤ 318
  frame : ReturnedFrame i.s t
  image : EventImage t.mem (i.s.readReg64 .x2) event
  reference : Completion i.req (samples.wait i.s) samples.origin event
  expiry : event = .idle 0 →
    Expiry samples.params.scale (deadline i.s).toNat samples.before samples.origin
  owner : Owns i.table i.req.socket

structure Closed (i : Input) (q : Queue) (due : Nat) : Prop where
  acquired : Armed i.old i.table q due
  retained : Owns (reserve i.table q) i.req.socket
  released : Disarmed i.old i.table q due
  detached : i.table q.fd = none

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
