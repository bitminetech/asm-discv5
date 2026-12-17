import ImportedProofs.Discv5RequestEnd.ARM64ChildRule
namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure Entry (c : Driver l i book d code initial) : Prop where
  origin : Start l i book d code initial
  guard : ∀ op s, Reached c op s → Guard initial s
  access : AccessAtStart initial l i
  leave_read : ∀ s, Reached c (.body .leave) s →
    Inv l i book d code initial .leave s →
    ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  idle_access : ∀ s, Reached c (.body .locate) s →
    Inv l i book d code initial .locate s →
    LookupAccess initial s l i
  locate_access : ∀ s, Reached c (.body .locate) s →
    Inv l i book d code initial .locate s →
    LookupAccess initial s l i
  success_grant : ∀ (n : Nat) s, Reached c (.body (.capture n)) s →
    Inv l i book d code initial (.capture n) s →
    s.mem.canWrite ((peerBase i n)+108) 1 = true
  success_test : ∀ (n : Nat) s, Reached c (.body (.capture n)) s →
    Inv l i book d code initial (.capture n) s →
    Guard initial (finishCheckState initial.pc (peerBase i n) (captured initial.pc (peerBase i n) s))
  failure_grant : ∀ (n : Nat) s, Reached c (.body (.capture n)) s →
    Inv l i book d code initial (.capture n) s →
    s.mem.canWrite ((peerBase i n)+108) 1 = true
  failure_test : ∀ (n : Nat) s, Reached c (.body (.capture n)) s →
    Inv l i book d code initial (.capture n) s →
    Guard initial (finishCheckState initial.pc (peerBase i n) (captured initial.pc (peerBase i n) s))
  good_grant : ∀ (n : Nat) s, Reached c (.body (.good n)) s →
    Inv l i book d code initial (.good n) s →
    (update s 9 1 (sitePC initial.pc 22)).mem.canWrite ((peerBase i n)+106) 1 = true
  good_clear : ∀ (n : Nat) s, Reached c (.body (.good n)) s →
    Inv l i book d code initial (.good n) s →
    Guard initial (setLiveState initial.pc (peerBase i n) (update s 9 1 (sitePC initial.pc 22)))
  good_writable : ∀ (n : Nat) s, Reached c (.body (.good n)) s →
    Inv l i book d code initial (.good n) s →
    (setLiveState initial.pc (peerBase i n) (update s 9 1 (sitePC initial.pc 22))).mem.canWrite ((peerBase i n)+107) 1 = true
  good_done : ∀ (n : Nat) s, Reached c (.body (.good n)) s →
    Inv l i book d code initial (.good n) s →
    Guard initial (resetCountState initial.pc (peerBase i n) (setLiveState initial.pc (peerBase i n) (update s 9 1 (sitePC initial.pc 22))))
  retain_access : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv l i book d code initial (.bad n) s →
    RecordAccess initial s l i n
  retain_after : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv l i book d code initial (.bad n) s →
    Guard initial (recorded initial.pc (peerBase i n) i.now (i.peers n).failures s)
  retain_read : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv l i book d code initial (.bad n) s →
    (recorded initial.pc (peerBase i n) i.now (i.peers n).failures s).mem.canRead ((peerBase i n)+106) 1 = true
  evict_access : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv l i book d code initial (.bad n) s →
    RecordAccess initial s l i n
  evict_after : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv l i book d code initial (.bad n) s →
    Guard initial (recorded initial.pc (peerBase i n) i.now (i.peers n).failures s)
  evict_read : ∀ (n : Nat) s, Reached c (.body (.bad n)) s →
    Inv l i book d code initial (.bad n) s →
    (recorded initial.pc (peerBase i n) i.now (i.peers n).failures s).mem.canRead ((peerBase i n)+106) 1 = true
  respond_grant : ∀ (n : Nat) s, Reached c (.body (.respond n)) s →
    Inv l i book d code initial (.respond n) s →
    s.mem.canWrite ((Reference.CandidateFind.slotAddress i.lookupBase n)+104) 8 = true
  find_host : ∀ s, Reached c .find s →
    Inv l i book d code initial .find s →
    NodeFind.ARM64.RequestEndHost code (node_findCall initial.pc s)
  remove_host : ∀ (n : Nat) s, Reached c (.remove n) s →
    Inv l i book d code initial (.remove n) s →
    Requirements.NodeRemove.ARM64.RequestEndHost code (node_removeCall initial.pc s)
  search_host : ∀ s, Reached c .search s →
    Inv l i book d code initial .search s →
    CandidateFind.ARM64.RequestEndHost code (candidate_findCall initial.pc s)
  advance_host : ∀ (a : Option Nat) s, Reached c (.advance a) s →
    Inv l i book d code initial (.advance a) s →
    LookupAdvance.ARM64.SeedHost (c.advance a (lookup_advanceCall initial.pc s))

variable {c : Driver l i book d code initial}

theorem Entry.rules (h : Entry c) :
    Rules (Step c) (Audit c) (Edge i) (route i) initial (Inv l i book d code initial) := by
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
    exact leave_rule o w (h.guard _ _ before) (h.leave_read _ before w)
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
    exact success_rule o ok w (h.guard _ _ before) (h.success_grant n _ before w) (h.success_test n _ before w)
  | failure n err =>
    exact failure_rule o err w (h.guard _ _ before) (h.failure_grant n _ before w) (h.failure_test n _ before w)
  | good n =>
    exact good_rule o w (h.guard _ _ before) (h.good_grant n _ before w) (h.good_clear n _ before w) (h.good_writable n _ before w) (h.good_done n _ before w)
  | retain n keep =>
    exact retain_rule o keep w (h.guard _ _ before) (h.retain_access n _ before w) (h.retain_after n _ before w) (h.retain_read n _ before w)
  | evict n discard =>
    exact evict_rule o discard w (h.guard _ _ before) (h.evict_access n _ before w) (h.evict_after n _ before w) (h.evict_read n _ before w)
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
      Returned initial t ∧ Outcome l book d code initial.mem t.mem (reference i) ∧
      ∀ q, code q → t.mem.read8 q = initial.mem.read8 q :=
  h.rules.complete (program_path i) rfl

end Discv5.RequestEnd.ARM64
