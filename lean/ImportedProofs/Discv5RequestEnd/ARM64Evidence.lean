import ImportedProofs.Discv5RequestEnd.ARM64Disclose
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

variable {c : Driver l i book d code initial}

structure Links : Prop where
  find : Equal NodeFind.ARM64.requirements
  remove : Equal Requirements.NodeRemove.ARM64.requirements
  search : Equal CandidateFind.ARM64.requirements
  advance : Equal LookupAdvance.ARM64.requirements
  targets : ∀ k : Site, linkedCall k = true

theorem links : Links :=
  ⟨ARM64.discv5_node_find.equal,
    ARM64.discv5_node_remove.equal,
    ARM64.discv5_candidate_find.equal,
    ARM64.discv5_lookup_advance.equal,every_call_linked⟩

structure Settlement (c : Driver l i book d code initial) (es : List Event) (v : State) : Prop where
  trace : Chain (ChildSafety c) (route i) initial es v
  freed : (reference i).writes = cleared i :: (follow i).writes
  advance : (reference i).advance.isSome = true ↔ i.purpose = 1 ∧ i.lookup.active ≠ 0
  check : ∀ n, i.purpose = 2 → peer i = some n →
    reference i = ⟨cleared i :: finished i n ::
      (if i.success ≠ 0 then accepted i n
        else failed i n ++ if dropPeer (i.peers n) then eviction i n else []),none⟩
  lookup : ∀ a, i.purpose = 1 → i.lookup.active ≠ 0 → candidate i = a →
    reference i = ⟨cleared i :: replies i a,some (nextLookup i a)⟩
  finalState : Outcome l book d code initial.mem v.mem (reference i)

theorem settled (g : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t :=
  ⟨(protection g run).calls,free_first i,advances i,fun _ purpose hit => peer_result purpose hit,
    fun _ purpose active hit => lookup_result purpose active hit,(g.env.complete.2 _ _ run).2.2.1⟩

end Discv5.RequestEnd.ARM64
