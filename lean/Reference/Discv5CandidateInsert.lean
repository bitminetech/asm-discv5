import Reference.Discv5Closer
import Reference.Discv5CandidateFind

namespace Discv5.CandidateInsert

open Discv5.LogDistance (NodeId toEthLibNodeId)

structure Node where
  id : NodeId
  publicKeyAndEndpoint : List (BitVec 8)

structure Candidate where
  peer : Node
  state : BitVec 64

def capacity : Nat := Discv5.Reference.CandidateFind.capacity

def distance (node target : NodeId) : Nat :=
  EthLib.Networking.Discv5.distance (toEthLibNodeId node) (toEthLibNodeId target)

def nearer (target : NodeId) (node : Node) (candidate : Candidate) : Bool :=
  decide (distance node.id target < distance candidate.peer.id target)

theorem nearer_eq_closer (target : NodeId) (node : Node) (candidate : Candidate) :
    nearer target node candidate = (Discv5.Reference.Closer.compare node.id candidate.peer.id target == 1) := by
  change decide (distance node.id target < distance candidate.peer.id target) =
    ((if distance node.id target < distance candidate.peer.id target then 1#64 else 0#64) == 1#64)
  by_cases h : distance node.id target < distance candidate.peer.id target <;> simp [h]

def position (target : NodeId) (node : Node) (active : List Candidate) : Nat :=
  (active.takeWhile (fun current => !nearer target node current)).length

theorem position_bound (target : NodeId) (node : Node) (active : List Candidate) :
    position target node active ≤ active.length := by
  induction active with
  | nil => exact Nat.zero_le _
  | cons peer tail ih =>
    unfold position at ih ⊢
    by_cases h : nearer target node peer <;> simp [List.takeWhile, h, ih]

def alreadyKnown (node : Node) (active : List Candidate) : Bool :=
  active.any (fun current => current.peer.id == node.id)

/-- A candidate is eligible when it is distinct from the local node and the
active table. Its insertion point is the first strictly farther candidate.
On acceptance the final entry drops out if the table is full. -/
def reference (localId target : NodeId) (node : Node) (active : List Candidate) :
    Bool × List Candidate :=
  let index := position target node active
  if node.id == localId || alreadyKnown node active || capacity ≤ index then
    (false, active)
  else
    let incoming : Candidate := ⟨node, 0⟩
    (true, (active.take index ++ incoming :: active.drop index).take capacity)

end Discv5.CandidateInsert
