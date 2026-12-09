import Reference.Discv5CandidateInsert

namespace Discv5.CandidateInsert

open Discv5.LogDistance (NodeId)

def publicCandidateIds (active : List Candidate) : List NodeId :=
  active.map (fun candidate => candidate.peer.id)

def publicPosition (target incoming : NodeId) (ids : List NodeId) : Nat :=
  (ids.takeWhile (fun candidate => !decide (distance incoming target < distance candidate target))).length

theorem position_by_ids (target : NodeId) (node : Node) (active : List Candidate) :
    position target node active = publicPosition target node.id (publicCandidateIds active) := by
  simp [position, publicPosition, publicCandidateIds, List.takeWhile_map, nearer, Function.comp_def]

theorem known_by_ids (node : Node) (active : List Candidate) :
    alreadyKnown node active = (publicCandidateIds active).any (fun candidate => candidate == node.id) := by
  simp [alreadyKnown, publicCandidateIds, List.any_map, Function.comp_def]

/-- The insertion decision depends only on public identifiers and their order;
other node and candidate fields cannot affect the returned acceptance bit. -/
theorem reference_accept_public {localA localB targetA targetB : NodeId}
    {nodeA nodeB : Node} {activeA activeB : List Candidate}
    (localSame : localA = localB) (targetSame : targetA = targetB)
    (incomingSame : nodeA.id = nodeB.id)
    (idsSame : publicCandidateIds activeA = publicCandidateIds activeB) :
    (reference localA targetA nodeA activeA).1 = (reference localB targetB nodeB activeB).1 := by
  have samePosition : position targetA nodeA activeA = position targetB nodeB activeB := by
    rw [position_by_ids, position_by_ids, targetSame, incomingSame, idsSame]
  have sameKnown : alreadyKnown nodeA activeA = alreadyKnown nodeB activeB := by
    rw [known_by_ids, known_by_ids, incomingSame, idsSame]
  unfold reference
  rw [localSame, incomingSame, sameKnown, samePosition]
  dsimp only
  split <;> rfl

end Discv5.CandidateInsert
