import ImportedProofs.Discv5RequestEnd.X86_64ChildRule
namespace Discv5.RequestEnd.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure Entry (auth : MsgFinish.X86_64.Authority) (c : Driver l i book d code initial) : Prop where
  origin : Start l i book d code initial
  guard : ∀ op s, Reached c op s → Guard initial s
  success_test : ∀ (n : Nat) s, Reached c (.body (.capture n)) s →
    Inv l i book d code initial (.capture n) s →
    Guard initial (finishCheckState initial.rip (peerBase i n) (captured initial.rip (peerBase i n) s))
  failure_test : ∀ (n : Nat) s, Reached c (.body (.capture n)) s →
    Inv l i book d code initial (.capture n) s →
    Guard initial (finishCheckState initial.rip (peerBase i n) (captured initial.rip (peerBase i n) s))
  good_clear : ∀ (n : Nat) s, Reached c (.body (.good n)) s →
    Inv l i book d code initial (.good n) s →
    Guard initial (setLiveState initial.rip (peerBase i n) s)
  good_done : ∀ (n : Nat) s, Reached c (.body (.good n)) s →
    Inv l i book d code initial (.good n) s →
    Guard initial (resetCountState initial.rip (peerBase i n) (setLiveState initial.rip (peerBase i n) s))
  retain_after : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv l i book d code initial (.bad n) s →
    Guard initial (recorded initial.rip (peerBase i n) i.now (i.peers n).failures s)
  evict_after : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv l i book d code initial (.bad n) s →
    Guard initial (recorded initial.rip (peerBase i n) i.now (i.peers n).failures s)
  find_host : ∀ s, Reached c .find s →
    Inv l i book d code initial .find s →
    NodeFind.X86_64.RequestEndHost code (findGrant auth) (node_findCall initial.rip s)
  remove_host : ∀ (n : Nat) s, Reached c (.remove n) s →
    Inv l i book d code initial (.remove n) s →
    Requirements.NodeRemove.X86_64.RequestEndHost code (removeGrant auth) (node_removeCall initial.rip s)
  search_host : ∀ s, Reached c .search s →
    Inv l i book d code initial .search s →
    CandidateFind.X86_64.RequestEndHost code (searchGrant auth) (candidate_findCall initial.rip s)
  advance_host : ∀ (a : Option Nat) s, Reached c (.advance a) s →
    Inv l i book d code initial (.advance a) s →
    LookupAdvance.X86_64.SeedHost auth (c.advance a (lookup_advanceCall initial.rip s))

variable {c : Driver l i book d code initial}

theorem Entry.rules (h : Entry auth c) :
    Rules (Step c) (Audit auth c) (Edge i) (route i) initial (Inv l i book d code initial) := by
  have o := h.origin
  intro x op y edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o
  | checking purpose =>
    exact checking_rule o purpose w (h.guard _ _ before)
  | other purpose =>
    exact other_rule o purpose w (h.guard _ _ before)
  | ignore purpose =>
    exact ignore_rule o purpose w (h.guard _ _ before)
  | lookup purpose =>
    exact lookup_rule o purpose w (h.guard _ _ before)
  | removed =>
    exact removed_rule o w (h.guard _ _ before)
  | leave =>
    exact leave_rule o w (h.guard _ _ before)
  | missing miss =>
    exact missing_rule o miss w (h.guard _ _ before)
  | present n hit =>
    exact present_rule o hit w (h.guard _ _ before)
  | idle idle =>
    exact idle_rule o idle w (h.guard _ _ before)
  | locate active =>
    exact locate_rule o active w (h.guard _ _ before)
  | absent miss =>
    exact absent_rule o miss w (h.guard _ _ before)
  | found n hit =>
    exact found_rule o hit w (h.guard _ _ before)
  | success n ok =>
    exact success_rule o ok w (h.guard _ _ before) (h.success_test n _ before w)
  | failure n err =>
    exact failure_rule o err w (h.guard _ _ before) (h.failure_test n _ before w)
  | good n =>
    exact good_rule o w (h.guard _ _ before) (h.good_clear n _ before w) (h.good_done n _ before w)
  | retain n keep =>
    exact retain_rule o keep w (h.guard _ _ before) (h.retain_after n _ before w)
  | evict n discard =>
    exact evict_rule o discard w (h.guard _ _ before) (h.evict_after n _ before w)
  | respond n =>
    exact respond_rule o w (h.guard _ _ before)
  | find =>
    exact find_rule o w (h.guard _ _ before) (h.find_host _ before w)
  | remove n =>
    exact remove_rule o w (h.guard _ _ before) (h.remove_host n _ before w)
  | search =>
    exact search_rule o w (h.guard _ _ before) (h.search_host _ before w)
  | advance a =>
    exact advance_rule o w (h.guard _ _ before) (h.advance_host a _ before w)

theorem Entry.complete (h : Entry auth c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit auth c) (route i) initial es t ∧
      Returned initial t ∧ Outcome l book d code (byteView initial.mem) (byteView t.mem) (reference i) ∧
      ∀ q, code q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q :=
  h.rules.complete (program_path i) rfl

end Discv5.RequestEnd.X86_64
