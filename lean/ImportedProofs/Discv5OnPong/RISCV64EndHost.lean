import ImportedProofs.Discv5OnPong.RISCV64CopyPost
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

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite Stable)

structure PongHost (c : Driver p base l i book d code initial) : Prop where
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains (link initial)
  callerLoaded : ImageMapped (view p initial) base linkedBytes
  integerM : ∀ t, Stable p initial t → (currentlyEnabled .Ext_M).run t = .ok true t
  optionalM : ∀ t, Stable p initial t → ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  profile : ∀ t, Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Stable p initial t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Stable p initial t → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack initial).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  image : ∀ q, (callerCode base).Contains q → code q
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  region : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem → Ready p t base (link initial)
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q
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

theorem PongHost.boundary {c : Driver p base l i book d code initial}
    (host : PongHost c) (origin : Start p base l i book d code initial) :
    Boundary c := by
  exact ⟨{
    origin := origin
    guard := host.guard
    access := host.access
    leave_platform := host.leave_platform
    idle_access := host.idle_access
    locate_access := host.locate_access
    success_access := host.success_access
    success_grant := host.success_grant
    success_test := host.success_test
    failure_access := host.failure_access
    failure_grant := host.failure_grant
    failure_test := host.failure_test
    good_set := host.good_set
    good_grant := host.good_grant
    good_clear := host.good_clear
    good_writable := host.good_writable
    good_done := host.good_done
    retain_access := host.retain_access
    retain_after := host.retain_after
    retain_read := host.retain_read
    retain_limit := host.retain_limit
    evict_access := host.evict_access
    evict_after := host.evict_after
    evict_read := host.evict_read
    evict_limit := host.evict_limit
    respond_grant := host.respond_grant
    find_host := host.find_host
    remove_host := host.remove_host
    search_host := host.search_host
    advance_host := host.advance_host },host.fetch,host.data⟩

end Discv5.RequestEnd.RISCV64
