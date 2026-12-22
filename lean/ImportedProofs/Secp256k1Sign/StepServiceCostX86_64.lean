import ImportedProofs.Secp256k1Sign.StepTotalCostX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {a : CallPoint} {c : Command}

def TimerVisit.bounded (v : TimerVisit) :=
  v.events.length ≤ 558 ∧ (v.events.flatMap Timers.X86_64.Event.wrapper).length ≤ 13392 ∧
    Timers.X86_64.Budget v.driver (v.events.map Timers.X86_64.Event.steps).sum

theorem TimerVisit.bound (v : TimerVisit) : v.bounded :=
  (_root_.X86_64.discv5_timers.equal.termination _ _ _ _ _ _ _ v.driver v.boundary).2 _ _ v.run

def QueryVisit.bounded (v : QueryVisit) :=
  v.events.length ≤ 1339 ∧ LookupStart.X86_64.Budget v.driver (v.events.map LookupStart.X86_64.Event.steps).sum

theorem QueryVisit.bound (v : QueryVisit) : v.bounded :=
  (_root_.X86_64.discv5_lookup_start.equal.termination _ _ _ _ _ _ _ v.driver v.boundary).2 _ _ v.run

def PeerVisit.protected (v : PeerVisit) :=
  OnAddNode.X86_64.RaceFree v.layout v.initial v.history ∧
    OnAddNode.X86_64.PeerFrame v.layout v.initial v.out

theorem PeerVisit.safe (v : PeerVisit) : v.protected :=
  _root_.X86_64.discv5_on_add_node.equal.concurrency _ _ _ v.entry v.access _ _ v.complete.run

def ChangeReceipt (l : LinkLayout) (base : Word) (a : CallPoint) (c : Command) (t : Cpu) :=
  ∃ p : RecordChange.X86_64.Parameters, ∃ h : RecordChange.X86_64.Invocation p, ChangeInput l base a c h ∧
    ∃ u, RecordChange.X86_64.Ran h u ∧ RecordChange.X86_64.Agrees h u ∧ RecordChange.X86_64.Safe h u ∧
      RecordChange.X86_64.Bounded h u ∧ RecordChange.X86_64.Concurrent h u ∧ RecordChange.X86_64.NoOS h u ∧
      t = RecordChange.X86_64.returnedState u.last

theorem change_receipt (run : ChangeRun l base a.buffers a.caller c t) :
    ChangeReceipt l base a c t := by
  obtain ⟨root,p,link,writes,dst,h,start,u,done,effect,eq⟩ := run
  exact ⟨p,h,⟨root,link,writes,dst,start⟩,u,done,effect,
    done.safe,done.bounded,done.concurrent,done.no_os,eq⟩

def HandlerReceipt (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a : CallPoint) (c : Command) (t : Cpu) :=
  match c with
  | .datagram input => PacketRun l A base a.buffers a.caller input t
  | .lookup target =>
    ∃ u, QueryVisit.atCall l base a.buffers a.caller target t u ∧ u.bounded
  | .addNode wire =>
    ∃ u, PeerVisit.atCall l base a.buffers a.caller wire t u ∧ u.protected
  | cmd => ChangeReceipt l base a cmd t

theorem handler_receipt (h : Handled l A base a.buffers a.caller c t) :
    HandlerReceipt l A base a c t := by
  cases c with
  | datagram => exact h
  | lookup =>
    obtain ⟨v,done⟩ := QueryRun.visit h
    exact ⟨v,done,v.bound⟩
  | addNode =>
    obtain ⟨v,done⟩ := PeerRun.visit h
    exact ⟨v,done,v.safe⟩
  | ipv4 | ipv6 | entry => exact change_receipt (a := a) h

end Discv5.Step.X86_64
