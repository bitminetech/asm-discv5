import ImportedProofs.Secp256k1Sign.StepTotalCostARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {a : CallPoint} {c : Command}

def TimerVisit.bounded (v : TimerVisit) :=
  v.events.length ≤ 558 ∧ (v.events.flatMap Timers.ARM64.Event.wrapper).length ≤ 13392 ∧
    Timers.ARM64.Budget v.driver (v.events.map Timers.ARM64.Event.steps).sum

theorem TimerVisit.bound (v : TimerVisit) : v.bounded :=
  (_root_.ARM64.discv5_timers.equal.termination _ _ _ _ _ _ v.driver v.boundary).2 _ _ v.run

def QueryVisit.bounded (v : QueryVisit) :=
  v.events.length ≤ 1339 ∧ LookupStart.ARM64.Budget v.driver (v.events.map LookupStart.ARM64.Event.steps).sum

theorem QueryVisit.bound (v : QueryVisit) : v.bounded :=
  (_root_.ARM64.discv5_lookup_start.equal.termination _ _ _ _ _ _ v.driver v.boundary).2 _ _ v.run

def PeerVisit.protected (v : PeerVisit) :=
  OnAddNode.ARM64.RaceFree v.layout v.initial v.history ∧
    OnAddNode.ARM64.PeerFrame v.layout v.initial v.out

theorem PeerVisit.safe (v : PeerVisit) : v.protected :=
  _root_.ARM64.discv5_on_add_node.equal.concurrency _ _ _ v.entry v.access _ _ v.complete.run

def ChangeReceipt (l : LinkLayout) (base : Word) (a : CallPoint) (c : Command) (t : State) :=
  ∃ p : RecordChange.ARM64.Parameters, ∃ h : RecordChange.ARM64.Invocation p, ChangeInput l base a c h ∧
    ∃ u, RecordChange.ARM64.Ran h u ∧ RecordChange.ARM64.Agrees h u ∧ RecordChange.ARM64.Safe h u ∧
      RecordChange.ARM64.Bounded h u ∧ RecordChange.ARM64.Concurrent h u ∧ RecordChange.ARM64.NoOS h u ∧
      t = RecordChange.ARM64.returnedState u.last

theorem change_receipt (run : ChangeRun l base a.buffers a.caller c t) :
    ChangeReceipt l base a c t := by
  obtain ⟨root,p,link,writes,dst,h,start,u,done,effect,eq⟩ := run
  exact ⟨p,h,⟨root,link,writes,dst,start⟩,u,done,effect,
    done.safe,done.bounded,done.concurrent,done.no_os,eq⟩

def HandlerReceipt (l : LinkLayout) (base : Word) (a : CallPoint) (c : Command) (t : State) :=
  match c with
  | .datagram input => PacketRun l base a.buffers a.caller input t
  | .lookup target =>
    ∃ u, QueryVisit.atCall l base a.buffers a.caller target t u ∧ u.bounded
  | .addNode wire =>
    ∃ u, PeerVisit.atCall l base a.buffers a.caller wire t u ∧ u.protected
  | cmd => ChangeReceipt l base a cmd t

theorem handler_receipt (h : Handled l base a.buffers a.caller c t) :
    HandlerReceipt l base a c t := by
  cases c with
  | datagram => exact h
  | lookup =>
    obtain ⟨v,done⟩ := QueryRun.visit h
    exact ⟨v,done,v.bound⟩
  | addNode =>
    obtain ⟨v,done⟩ := PeerRun.visit h
    exact ⟨v,done,v.safe⟩
  | ipv4 | ipv6 | entry => exact change_receipt (a := a) h

end Discv5.Step.ARM64
