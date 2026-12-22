import ImportedProofs.Secp256k1Sign.StepTotalCostRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open LeanRV64D
variable {a : CallPoint} {c : Command}

def TimerVisit.bounded (v : TimerVisit) :=
  v.events.length ≤ 558 ∧ (v.events.flatMap Timers.RISCV64.Event.wrapper).length ≤ 13392 ∧
    Timers.RISCV64.Budget v.driver (v.events.map Timers.RISCV64.Event.steps).sum

theorem TimerVisit.bound (v : TimerVisit) : v.bounded :=
  (_root_.RISCV64.discv5_timers.equal.termination _ _ _ _ _ _ _ _ v.driver v.boundary).2 _ _ v.run

def QueryVisit.bounded (v : QueryVisit) :=
  v.events.length ≤ 1339 ∧ LookupStart.RISCV64.Budget v.driver (v.events.map LookupStart.RISCV64.Event.steps).sum

theorem QueryVisit.bound (v : QueryVisit) : v.bounded :=
  (_root_.RISCV64.discv5_lookup_start.equal.termination _ _ _ _ _ _ _ _ v.driver v.boundary).2 _ _ v.run

def PeerVisit.protected (v : PeerVisit) :=
  OnAddNode.RISCV64.RaceFree v.layout v.initial v.pc v.history ∧
    OnAddNode.RISCV64.PeerFrame v.layout v.place v.initial v.out

theorem PeerVisit.safe (v : PeerVisit) : v.protected :=
  _root_.RISCV64.discv5_on_add_node.equal.concurrency _ _ _ _ _ v.entry v.access _ _ v.complete.run

def ChangeReceipt (l : LinkLayout) (base : Word) (a : CallPoint) (c : Command) (t : CPU) :=
  ∃ p : RecordChange.RISCV64.Parameters, ∃ h : RecordChange.RISCV64.Invocation p, ChangeInput l base a c h ∧
    ∃ u, RecordChange.RISCV64.Ran h u ∧ RecordChange.RISCV64.Agrees h u ∧ RecordChange.RISCV64.Safe h u ∧
      RecordChange.RISCV64.Bounded h u ∧ RecordChange.RISCV64.Concurrent h u ∧ RecordChange.RISCV64.NoOS h u ∧
      t = RecordChange.RISCV64.returnedState u.last

theorem change_receipt (run : ChangeRun l base a.buffers a.caller a.machine c t) :
    ChangeReceipt l base a c t := by
  obtain ⟨root,p,link,writes,dst,h,machine,start,u,done,effect,eq⟩ := run
  exact ⟨p,h,⟨root,link,writes,dst,machine,start⟩,u,done,effect,
    done.safe,done.bounded,done.concurrent,done.no_os,eq⟩

def HandlerReceipt (l : LinkLayout) (base : Word) (a : CallPoint) (c : Command) (t : CPU) :=
  match c with
  | .datagram input => PacketRun l base a.buffers a.caller a.machine input t
  | .lookup target =>
    ∃ u, QueryVisit.atCall l base a.buffers a.caller a.machine target t u ∧ u.bounded
  | .addNode wire =>
    ∃ u, PeerVisit.atCall l base a.buffers a.caller a.machine wire t u ∧ u.protected
  | cmd => ChangeReceipt l base a cmd t

theorem handler_receipt (h : Handled l base a.buffers a.caller a.machine c t) :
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

end Discv5.Step.RISCV64
