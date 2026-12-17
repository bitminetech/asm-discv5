import ImportedProofs.Discv5OnNodes.PublicRoute
import ImportedProofs.Discv5RequestEnd.Plan

namespace Discv5.RequestEnd
open CandidateInsert (Candidate)
open LookupAdvance (scanKey ScanAgreement)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

structure AnswerKeys (i b : Input) : Prop where
  request : i.request = b.request
  purpose : i.purpose = b.purpose
  left : i.success = 1
  right : b.success = 1
  id : i.id = b.id
  nodes : i.nodes = b.nodes
  base : i.lookupBase = b.lookupBase
  index : i.lookup.lookup = b.lookup.lookup
  active : i.purpose = 1 → i.lookup.active = b.lookup.active
  live : i.purpose = 1 → i.lookup.active ≠ 0 → ScanAgreement i.lookup b.lookup
  matchPeer : i.purpose = 2 → peer i = peer b
  occupied : i.purpose = 2 → ∀ j < NodeFind.slotCount,
    ((i.peers j).marker != 0#8) = ((b.peers j).marker != 0#8)

variable {i b : Input}

theorem AnswerKeys.matchId (h : AnswerKeys i b) (purpose : i.purpose = 1)
    (active : i.lookup.active ≠ 0) : candidate i = candidate b := by
  have eq := (h.live purpose active).keys
  have len : i.lookup.candidates.length = b.lookup.candidates.length := by
    simpa only [List.length_map] using congrArg List.length eq
  unfold candidate
  rw [h.id,len]
  congr 1
  funext j
  have key := congrArg (fun xs => xs[j]?) eq
  simp only [List.getElem?_map] at key
  cases l : i.lookup.candidates[j]? <;> cases r : b.lookup.candidates[j]? <;>
    simp only [l,r,Option.map_some,Option.map_none,scanKey,Option.some.injEq,Prod.mk.injEq] at key
  · rfl
  · contradiction
  · contradiction
  · exact congrArg LookupAdvance.targetByte key.1

theorem mark_keys {xs ys : List Candidate} (eq : xs.map scanKey = ys.map scanKey)
    (state : LookupAdvance.Word) (j : Nat) :
    (mark state j xs).map scanKey = (mark state j ys).map scanKey := by
  induction xs generalizing ys j with
  | nil => cases ys <;> simp_all [mark]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at eq
      cases j with
      | zero =>
        have id := congrArg Prod.fst eq.1
        change x.peer.id = y.peer.id at id
        rw [mark,mark,List.map_cons,List.map_cons,eq.2]
        simp only [scanKey,id]
      | succ j => rw [mark,mark,List.map_cons,List.map_cons,eq.1,ih eq.2]

theorem AnswerKeys.next (h : AnswerKeys i b) (purpose : i.purpose = 1)
    (active : i.lookup.active ≠ 0) (k : Option Nat) :
    ScanAgreement (nextLookup i k) (nextLookup b k) := by
  have keys := h.live purpose active
  cases k with
  | none => exact keys
  | some n =>
    refine ⟨keys.slot,keys.active,keys.target,?_,keys.free⟩
    change (mark (answer i) n i.lookup.candidates).map scanKey =
      (mark (answer b) n b.lookup.candidates).map scanKey
    rw [answer,answer,h.left,h.right]
    exact mark_keys keys.keys _ _

theorem AnswerKeys.order (h : AnswerKeys i b) : route i = route b := by
  rw [route,route,← h.purpose]
  by_cases check : i.purpose = 2
  · rw [if_pos check,if_pos check,h.matchPeer check]
    cases peer b <;> simp [peerOps,h.left,h.right]
  · rw [if_neg check,if_neg check,lookupOps,lookupOps,← h.purpose]
    by_cases lookup : i.purpose = 1
    · rw [if_pos lookup,if_pos lookup,← h.active lookup]
      by_cases hit : i.lookup.active ≠ 0
      · rw [if_pos hit,if_pos hit,h.matchId lookup hit]
      · rw [if_neg hit,if_neg hit]
    · rw [if_neg lookup,if_neg lookup]

def Successful (i : Input) : Op → Prop
  | .body (.bad _) | .remove _ => False
  | .advance _ => i.purpose = 1 ∧ i.lookup.active ≠ 0
  | _ => True

theorem successful_route (ok : i.success = 1) : ∀ op ∈ route i, Successful i op := by
  unfold route
  split
  · cases peer i <;> simp [peerOps,ok,Successful]
  · unfold lookupOps
    split
    · split
      · cases candidate i <;> simp_all [Successful]
      · simp [Successful]
    · simp [Successful]

end Discv5.RequestEnd
