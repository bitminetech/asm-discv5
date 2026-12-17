import ImportedProofs.Discv5RequestEnd.RISCV64Disclose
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

variable {c : Driver p base l i book d code initial}

structure Links : Prop where
  find : Equal NodeFind.RISCV64.requirements
  remove : Equal Requirements.NodeRemove.RISCV64.requirements
  search : Equal CandidateFind.RISCV64.requirements
  advance : Equal LookupAdvance.RISCV64.requirements
  targets : ∀ k ∈ sites, callSiteMatches k = true

theorem links : Links :=
  ⟨RISCV64.discv5_node_find.equal,
    RISCV64.discv5_node_remove.equal,
    RISCV64.discv5_candidate_find.equal,
    RISCV64.discv5_lookup_advance.equal,fun _ h => every_call_site_exact h⟩

structure Settlement (c : Driver p base l i book d code initial) (es : List Event) (v : Machine) : Prop where
  trace : Chain (ChildSafety c) (route i) initial es v
  freed : (reference i).writes = cleared i :: (follow i).writes
  advance : (reference i).advance.isSome = true ↔ i.purpose = 1 ∧ i.lookup.active ≠ 0
  check : ∀ n, i.purpose = 2 → peer i = some n →
    reference i = ⟨cleared i :: finished i n ::
      (if i.success ≠ 0 then accepted i n
        else failed i n ++ if dropPeer (i.peers n) then eviction i n else []),none⟩
  lookup : ∀ a, i.purpose = 1 → i.lookup.active ≠ 0 → candidate i = a →
    reference i = ⟨cleared i :: replies i a,some (nextLookup i a)⟩
  finalState : Outcome l book d code (ramView p initial) (ramView p v) (reference i)

theorem settled (g : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t :=
  ⟨(protection g run).calls,free_first i,advances i,fun _ purpose hit => peer_result purpose hit,
    fun _ purpose active hit => lookup_result purpose active hit,(g.env.complete.2 _ _ run).2.2.1⟩

end Discv5.RequestEnd.RISCV64
