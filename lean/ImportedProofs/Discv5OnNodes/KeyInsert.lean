import ImportedProofs.Discv5OnNodes.PublicRoute
import ImportedProofs.Discv5OnNodes.Usable

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open LookupAdvance (scanKey)
open CandidateInsert (Candidate Node alreadyKnown position nearer)

variable {xs ys : List Candidate}

theorem known_keys (same : xs.map scanKey = ys.map scanKey) (node : Node) :
    alreadyKnown node xs = alreadyKnown node ys := by
  have eq := congrArg (fun keys => keys.any (fun k => k.1 == node.id)) same
  simpa only [List.any_map,Function.comp_def,scanKey,alreadyKnown] using eq

theorem position_keys (same : xs.map scanKey = ys.map scanKey)
    (target : NodeAdd.NodeId) (node : Node) :
    position target node xs = position target node ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at same
      have eq : x.peer.id = y.peer.id := congrArg Prod.fst same.1
      have tail := ih same.2
      unfold position at tail ⊢
      have cond : nearer target node x = nearer target node y := by rw [nearer,nearer,eq]
      cases test : nearer target node y <;> simp [List.takeWhile,cond,test,tail]

theorem insert_keys (same : xs.map scanKey = ys.map scanKey)
    (localId target : NodeAdd.NodeId) (node : Node) :
    (CandidateInsert.reference localId target node xs).2.map scanKey =
      (CandidateInsert.reference localId target node ys).2.map scanKey := by
  unfold CandidateInsert.reference
  rw [position_keys same,known_keys same]
  dsimp only
  split
  · exact same
  · simp only [List.map_take,List.map_append,List.map_cons,List.map_drop,same]

open NodesRecord (lookupView visible Lookup)

def lookupKeys (r : Lookup) := (r.target,r.active.map scanKey)

theorem key_transport {a b : Option Lookup}
    (eq : a.map lookupView = b.map lookupView) :
    a.map lookupKeys = b.map lookupKeys := by
  have same (x : Lookup) : ((lookupView x).1,(lookupView x).2.2.map scanKey) = lookupKeys x := by
    simp only [lookupView,List.map_map]
    rfl
  cases a <;> cases b <;> try first | rfl | contradiction
  simp only [Option.map_some,Option.some.injEq] at eq ⊢
  rw [← same,← same,eq]

end Discv5.OnNodes
