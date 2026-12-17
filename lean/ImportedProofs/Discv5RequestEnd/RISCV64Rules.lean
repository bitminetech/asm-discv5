import ImportedProofs.Discv5RequestEnd.RISCV64ChildRule
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure Entry (c : Driver p base l i book d code initial) : Prop where
  origin : Start p base l i book d code initial
  guard : ∀ op s, Reached c op s → Guard p base initial s
  access : AccessAtStart p base initial l i
  leave_platform : ∀ s, Reached c (.body .leave) s →
    Inv p base l i book d code initial .leave s →
    ExitPlatform p initial s base
  idle_access : ∀ s, Reached c (.body .locate) s →
    Inv p base l i book d code initial .locate s →
    LookupAccess p base initial s l i
  locate_access : ∀ s, Reached c (.body .locate) s →
    Inv p base l i book d code initial .locate s →
    LookupAccess p base initial s l i
  success_access : ∀ (n : Nat) s, Reached c (.body (.capture n)) s →
    Inv p base l i book d code initial (.capture n) s →
    Guard p base initial (captured base (peerBase i n) s)
  success_grant : ∀ (n : Nat) s, Reached c (.body (.capture n)) s →
    Inv p base l i book d code initial (.capture n) s →
    ENREndpoint.RISCV64.OrdinaryWrite (put (captured base (peerBase i n) s) .nextPC (fallPC base 26)) ((peerBase i n)+108) (p.physical ((peerBase i n)+108)) 1
  success_test : ∀ (n : Nat) s, Reached c (.body (.capture n)) s →
    Inv p base l i book d code initial (.capture n) s →
    Guard p base initial (finishCheckState p base (peerBase i n) (captured base (peerBase i n) s))
  failure_access : ∀ (n : Nat) s, Reached c (.body (.capture n)) s →
    Inv p base l i book d code initial (.capture n) s →
    Guard p base initial (captured base (peerBase i n) s)
  failure_grant : ∀ (n : Nat) s, Reached c (.body (.capture n)) s →
    Inv p base l i book d code initial (.capture n) s →
    ENREndpoint.RISCV64.OrdinaryWrite (put (captured base (peerBase i n) s) .nextPC (fallPC base 26)) ((peerBase i n)+108) (p.physical ((peerBase i n)+108)) 1
  failure_test : ∀ (n : Nat) s, Reached c (.body (.capture n)) s →
    Inv p base l i book d code initial (.capture n) s →
    Guard p base initial (finishCheckState p base (peerBase i n) (captured base (peerBase i n) s))
  good_set : ∀ (n : Nat) s, Reached c (.body (.good n)) s →
    Inv p base l i book d code initial (.good n) s →
    Guard p base initial (advanceData s (sitePC base 29) .x5 1)
  good_grant : ∀ (n : Nat) s, Reached c (.body (.good n)) s →
    Inv p base l i book d code initial (.good n) s →
    ENREndpoint.RISCV64.OrdinaryWrite (put (advanceData s (sitePC base 29) .x5 1) .nextPC (fallPC base 29)) ((peerBase i n)+106) (p.physical ((peerBase i n)+106)) 1
  good_clear : ∀ (n : Nat) s, Reached c (.body (.good n)) s →
    Inv p base l i book d code initial (.good n) s →
    Guard p base initial (setLiveState p base (peerBase i n) (advanceData s (sitePC base 29) .x5 1))
  good_writable : ∀ (n : Nat) s, Reached c (.body (.good n)) s →
    Inv p base l i book d code initial (.good n) s →
    ENREndpoint.RISCV64.OrdinaryWrite (put (setLiveState p base (peerBase i n) (advanceData s (sitePC base 29) .x5 1)) .nextPC (fallPC base 30)) ((peerBase i n)+107) (p.physical ((peerBase i n)+107)) 1
  good_done : ∀ (n : Nat) s, Reached c (.body (.good n)) s →
    Inv p base l i book d code initial (.good n) s →
    Guard p base initial (resetCountState p base (peerBase i n) (setLiveState p base (peerBase i n) (advanceData s (sitePC base 29) .x5 1)))
  retain_access : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv p base l i book d code initial (.bad n) s →
    RecordAccess p base initial s l i n
  retain_after : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv p base l i book d code initial (.bad n) s →
    Guard p base initial (recorded p base (peerBase i n) i.now (i.peers n).failures s)
  retain_read : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv p base l i book d code initial (.bad n) s →
    ByteRead p (put (recorded p base (peerBase i n) i.now (i.peers n).failures s) .nextPC (fallPC base 37)) ((peerBase i n)+106)
  retain_limit : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv p base l i book d code initial (.bad n) s →
    (i.peers n).live ≠ 0 → Guard p base initial (tested base (i.peers n).live (recorded p base (peerBase i n) i.now (i.peers n).failures s))
  evict_access : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv p base l i book d code initial (.bad n) s →
    RecordAccess p base initial s l i n
  evict_after : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv p base l i book d code initial (.bad n) s →
    Guard p base initial (recorded p base (peerBase i n) i.now (i.peers n).failures s)
  evict_read : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv p base l i book d code initial (.bad n) s →
    ByteRead p (put (recorded p base (peerBase i n) i.now (i.peers n).failures s) .nextPC (fallPC base 37)) ((peerBase i n)+106)
  evict_limit : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv p base l i book d code initial (.bad n) s →
    (i.peers n).live ≠ 0 → Guard p base initial (tested base (i.peers n).live (recorded p base (peerBase i n) i.now (i.peers n).failures s))
  respond_grant : ∀ (n : Nat) s, Reached c (.body (.respond n)) s →
    Inv p base l i book d code initial (.respond n) s →
    Bucket.RISCV64.OrdinaryWordWrite
      (put (selected base i.success s) .nextPC (fallPC base 64))
      ((Reference.CandidateFind.slotAddress i.lookupBase n)+104) (p.physical ((Reference.CandidateFind.slotAddress i.lookupBase n)+104))
  find_host : ∀ s, Reached c .find s →
    Inv p base l i book d code initial .find s →
    NodeFind.RISCV64.RequestEndHost code p (node_findCall s base l.scratch.base (source initial)) (childPC base .node_find)
  remove_host : ∀ (n : Nat) s, Reached c (.remove n) s →
    Inv p base l i book d code initial (.remove n) s →
    Requirements.NodeRemove.RISCV64.RequestEndHost code (removalMap p) (node_removeCall s base l.scratch.base (peerBase i n))
  search_host : ∀ s, Reached c .search s →
    Inv p base l i book d code initial .search s →
    CandidateFind.RISCV64.RequestEndHost code p (candidate_findCall s base (lookupArea l i.lookup.lookup).base (source initial)) (childPC base .candidate_find)
  advance_host : ∀ (a : Option Nat) s, Reached c (.advance a) s →
    Inv p base l i book d code initial (.advance a) s →
    LookupAdvance.RISCV64.SeedHost (c.advance a (lookup_advanceCall s base l.scratch.base (lookupArea l (nextLookup i a).lookup).base))

variable {c : Driver p base l i book d code initial}

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge i) (route i) initial (Inv p base l i book d code initial) := by
  have o := h.origin
  intro x op y edge s before w
  cases edge with
  | enter =>
    change s = initial at w
    subst s
    exact enter_rule o h.access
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
    exact leave_rule o w (h.leave_platform _ before w)
  | missing miss =>
    exact missing_rule o miss w (h.guard _ _ before)
  | present n hit =>
    exact present_rule o hit w (h.guard _ _ before)
  | idle idle =>
    exact idle_rule o idle w (h.guard _ _ before) (h.idle_access _ before w)
  | locate active =>
    exact locate_rule o active w (h.guard _ _ before) (h.locate_access _ before w)
  | absent miss =>
    exact absent_rule o miss w (h.guard _ _ before)
  | found n hit =>
    exact found_rule o hit w (h.guard _ _ before)
  | success n ok =>
    exact success_rule o ok w (h.guard _ _ before) (h.success_access n _ before w) (h.success_grant n _ before w) (h.success_test n _ before w)
  | failure n err =>
    exact failure_rule o err w (h.guard _ _ before) (h.failure_access n _ before w) (h.failure_grant n _ before w) (h.failure_test n _ before w)
  | good n =>
    exact good_rule o w (h.guard _ _ before) (h.good_set n _ before w) (h.good_grant n _ before w) (h.good_clear n _ before w) (h.good_writable n _ before w) (h.good_done n _ before w)
  | retain n keep =>
    exact retain_rule o keep w (h.guard _ _ before) (h.retain_access n _ before w) (h.retain_after n _ before w) (h.retain_read n _ before w) (h.retain_limit n _ before w)
  | evict n discard =>
    exact evict_rule o discard w (h.guard _ _ before) (h.evict_access n _ before w) (h.evict_after n _ before w) (h.evict_read n _ before w) (h.evict_limit n _ before w)
  | respond n =>
    exact respond_rule o w (h.guard _ _ before) (h.respond_grant n _ before w)
  | find =>
    exact find_rule o w (h.guard _ _ before) (h.find_host _ before w)
  | remove n =>
    exact remove_rule o w (h.guard _ _ before) (h.remove_host n _ before w)
  | search =>
    exact search_rule o w (h.guard _ _ before) (h.search_host _ before w)
  | advance a =>
    exact advance_rule o w (h.guard _ _ before) (h.advance_host a _ before w)

theorem Entry.complete (h : Entry c) :
    (∃ es t, Execution c es t) ∧
    ∀ es t, Execution c es t →
      Chain (Audit c) (route i) initial es t ∧
      Returned initial t ∧ Outcome l book d code (ramView p initial) (ramView p t) (reference i) ∧
      ∀ q, code q → (ramView p t).read8 q = (ramView p initial).read8 q :=
  h.rules.complete (program_path i) rfl

end Discv5.RequestEnd.RISCV64
