import ImportedProofs.Discv5OnPong.X86_64CopyPost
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

structure PongHost (auth : MsgFinish.X86_64.Authority) (c : Driver l i book d code initial) : Prop where
  ownImage : ImageLoaded initial.rip initial.mem
  codeValid : (callerCode initial).Valid
  returnOutside : ¬(callerCode initial).Contains (continuation initial)
  image : ∀ q, (callerCode initial).Contains q → code q
  child : ∀ k, canonical (childPC initial.rip k) = true
  valid : ∀ j : Site, canonical (sitePC initial.rip j) = true
  back : canonical (continuation initial) = true
  fetch : ∀ q, (callerCode initial).Contains q → auth.executable q
  data : ∀ q, localByte l q → auth.readable q ∧ auth.writable q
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

theorem PongHost.boundary {c : Driver l i book d code initial}
    (host : PongHost auth c) (origin : Start l i book d code initial) :
    Boundary auth c := by
  exact ⟨{
    origin := origin
    guard := host.guard
    success_test := host.success_test
    failure_test := host.failure_test
    good_clear := host.good_clear
    good_done := host.good_done
    retain_after := host.retain_after
    evict_after := host.evict_after
    find_host := host.find_host
    remove_host := host.remove_host
    search_host := host.search_host
    advance_host := host.advance_host },host.fetch,host.data⟩

end Discv5.RequestEnd.X86_64
