import ImportedProofs.Discv5OnPong.ARM64CopyPost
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

structure PongHost (c : Driver l i book d code initial) : Prop where
  callerImage : ImageLoaded initial.pc initial.mem
  callerCodeValid : (callerCode initial).Valid
  stackWrite : initial.mem.canWrite (stack initial).base 96 = true
  continuationSeparate : ¬(callerCode initial).Contains (continuation initial)
  image : ∀ q, (callerCode initial).Contains q → code q
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q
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

theorem PongHost.boundary {c : Driver l i book d code initial}
    (host : PongHost c) (origin : Start l i book d code initial) :
    Boundary c := by
  exact ⟨{
    origin := origin
    guard := host.guard
    access := host.access
    leave_read := host.leave_read
    idle_access := host.idle_access
    locate_access := host.locate_access
    success_grant := host.success_grant
    success_test := host.success_test
    failure_grant := host.failure_grant
    failure_test := host.failure_test
    good_grant := host.good_grant
    good_clear := host.good_clear
    good_writable := host.good_writable
    good_done := host.good_done
    retain_access := host.retain_access
    retain_after := host.retain_after
    retain_read := host.retain_read
    evict_access := host.evict_access
    evict_after := host.evict_after
    evict_read := host.evict_read
    respond_grant := host.respond_grant
    find_host := host.find_host
    remove_host := host.remove_host
    search_host := host.search_host
    advance_host := host.advance_host },host.fetch,host.data⟩

end Discv5.RequestEnd.ARM64
