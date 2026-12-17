import ImportedProofs.Discv5RequestEnd.X86_64Disclose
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

variable {c : Driver l i book d code initial}

structure Links : Prop where
  find : Equal NodeFind.X86_64.requirements
  remove : Equal Requirements.NodeRemove.X86_64.requirements
  search : Equal CandidateFind.X86_64.requirements
  advance : Equal LookupAdvance.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_node_find.equal,
    X86_64.discv5_node_remove.equal,
    X86_64.discv5_candidate_find.equal,
    X86_64.discv5_lookup_advance.equal,every_call_site_exact⟩

structure Settlement (auth : MsgFinish.X86_64.Authority) (c : Driver l i book d code initial) (es : List Event) (v : Cpu) : Prop where
  trace : Chain (ChildSafety auth c) (route i) initial es v
  freed : (reference i).writes = cleared i :: (follow i).writes
  advance : (reference i).advance.isSome = true ↔ i.purpose = 1 ∧ i.lookup.active ≠ 0
  check : ∀ n, i.purpose = 2 → peer i = some n →
    reference i = ⟨cleared i :: finished i n ::
      (if i.success ≠ 0 then accepted i n
        else failed i n ++ if dropPeer (i.peers n) then eviction i n else []),none⟩
  lookup : ∀ a, i.purpose = 1 → i.lookup.active ≠ 0 → candidate i = a →
    reference i = ⟨cleared i :: replies i a,some (nextLookup i a)⟩
  finalState : Outcome l book d code (byteView initial.mem) (byteView v.mem) (reference i)

theorem settled (g : Boundary auth c) {es} (run : Execution c es t) :
    Settlement auth c es t :=
  ⟨(protection g run).calls,free_first i,advances i,fun _ purpose hit => peer_result purpose hit,
    fun _ purpose active hit => lookup_result purpose active hit,(g.env.complete.2 _ _ run).2.2.1⟩

end Discv5.RequestEnd.X86_64
