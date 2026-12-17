import Proofs.Discv5NodeRemove
import ImportedProofs.Discv5RequestEnd.Effects

namespace Discv5.RequestEnd
open RequestDispatch
open SendMessage (Layout Within offset_within offsets_apart)
open Crypto.Baseline (Address Region)
open LookupAdvance (StateAt Identified Peers LookupEdit lookupArea candidateArea lookup_inside
  Header Remaining flagArea nodeArea headArea flag_in node_in head_in flag_base Unchanged)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Peers} {d : SendMessage.Input}
  {m n t : Memory} {code : Address → Prop} {j : Fin 16} {k : Fin 4}

open Reference.NodeRemove (promoted scan scan_congr stores)
open SendMessage (offset_nat)

def nodeResult (i : Input) := Reference.NodeCount.resultAddress i.nodes (peer i)
def searchResult (i : Input) :=
  ((candidate i).map (Reference.CandidateFind.slotAddress i.lookupBase)).getD 0

theorem node_nonzero {a : Nat} (v : l.Valid d) (base : i.nodes = l.state+2096)
    (hit : peer i = some a) : peerBase i a ≠ 0 := by
  have fit : a < 442 := (peer_bound hit).1
  have eq : (nodeAreaAt l a).base.toNat = l.stateArea.base.toNat + (2096+448*a) :=
    offset_nat (n := 448) v.state.1 (by change 2096+448*a+448 ≤ 245392; omega) (by decide)
  rw [node_address base] at eq
  intro h
  rw [h] at eq
  simp at eq
  omega

theorem candidate_fit {a : Nat} (valid : i.lookup.Valid) (hit : candidate i = some a) :
    a < 16 := Nat.lt_of_lt_of_le (match_bound hit) valid.1

theorem candidate_nonzero {a : Nat} (v : l.Valid d)
    (base : i.lookupBase = (lookupArea l i.lookup.lookup).base)
    (valid : i.lookup.Valid) (hit : candidate i = some a) :
    Reference.CandidateFind.slotAddress i.lookupBase a ≠ 0 := by
  let j : Fin 16 := ⟨a,candidate_fit valid hit⟩
  have eq : (candidateArea l i.lookup.lookup j).base.toNat =
      l.stateArea.base.toNat + (238000+1848*i.lookup.lookup.val+56+112*j.val) :=
    offset_nat (n := 104) v.state.1 (by
      change 238000+1848*i.lookup.lookup.val+56+112*j.val+104 ≤ 245392
      omega) (by decide)
  rw [LookupAdvance.candidate_address,← base] at eq
  intro h
  change Reference.CandidateFind.slotAddress i.lookupBase j.val = 0 at h
  rw [h] at eq
  simp at eq
  omega

theorem find_node {f : Nat → NodeFind.Slot} {q : Nat → Byte}
    (key : ∀ b < 32, q b = i.id b)
    (flags : ∀ a < NodeFind.slotCount, (f a).marker = (i.peers a).marker)
    (ids : ∀ a < NodeFind.slotCount, ∀ b < 32, (f a).identifier b = (i.peers a).identifier b) :
    NodeFind.reference f q = peer i := by
  have aux (start n : Nat) (fit : start+n ≤ NodeFind.slotCount) :
      NodeFind.search f q start n =
        NodeFind.search (fun a => (i.peers a).slot) i.id start n := by
    induction n generalizing start with
    | zero => rfl
    | succ n ih =>
      have small : start < NodeFind.slotCount := by omega
      have test : NodeFind.qualifies q (f start) = NodeFind.qualifies i.id (i.peers start).slot := by
        apply Bool.eq_iff_iff.mpr
        rw [NodeFind.qualifies_iff,NodeFind.qualifies_iff,flags _ small]
        exact and_congr_right fun _ => forall_congr' fun b => forall_congr' fun hb => by
          rw [ids _ small _ hb,key _ hb]
          rfl
      rw [NodeFind.search,NodeFind.search,test,ih (start+1) (by omega)]
  exact aux 0 _ (Nat.le_refl _)

private theorem find_same {p q : Nat → Bool} {xs : List Nat}
    (eq : ∀ a ∈ xs, p a = q a) : xs.find? p = xs.find? q := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.find?_cons,List.find?_cons,eq a (by simp),ih (fun b hb => eq b (by simp [hb]))]

theorem find_candidate {ids : Nat → Nat → Byte} {q : Nat → Byte}
    (key : ∀ b < 32, q b = i.id b)
    (values : ∀ a c, i.lookup.candidates[a]? = some c →
      ∀ b < 32, ids a b = LookupAdvance.targetByte c.peer.id b) :
    Reference.CandidateFind.find q ids i.lookup.candidates.length = candidate i := by
  unfold candidate Reference.CandidateFind.find
  apply find_same
  intro a member
  have small := List.mem_range.mp member
  have slot : i.lookup.candidates[a]? = some i.lookup.candidates[a] := List.getElem?_eq_getElem small
  apply Bool.eq_iff_iff.mpr
  simp only [Reference.CandidateFind.idMatches,beq_iff_eq,slot]
  change Reference.byteEqual (ids a) q 32 = 1 ↔
    Reference.byteEqual (LookupAdvance.targetByte i.lookup.candidates[a].peer.id) i.id 32 = 1
  rw [Reference.byteEqual_eq_one_iff,Reference.byteEqual_eq_one_iff]
  exact forall_congr' fun b => forall_congr' fun hb => by
    rw [values _ _ slot _ hb,key _ hb]

theorem remove_peer {a : Nat} {data : Nat → Reference.NodeCount.Slot}
    (hit : peer i = some a)
    (slots : ∀ b < NodeFind.slotCount, data b = (i.peers b).routing) :
    stores data i.nodes a i.now = eviction i a := by
  have choice : promoted data a = promoted (fun b => (i.peers b).routing) a := by
    rw [promoted,promoted,slots a (peer_bound hit).1]
    split
    · exact scan_congr (fun b hb => by rw [slots b hb]) (fun b hb => by rw [slots b hb])
    · rfl
  rw [eviction,stores,stores,choice]

end Discv5.RequestEnd
