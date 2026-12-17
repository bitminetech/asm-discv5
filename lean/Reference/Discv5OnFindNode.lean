import Reference.Discv5ItemUInt
import Reference.Discv5LogDistance
import Reference.Discv5NodeFind

namespace Discv5.OnFindNode
open LogDistance (NodeId)

/-- The input to each ItemUInt call is the next immediate child of the
    distance list. A malformed child invalidates the entire response, even
    after the distance buffer has filled. -/
def insert (ds : List Nat) (d : Nat) :=
  if d ≤ 256 ∧ ds.length < 16 ∧ d ∉ ds then ds ++ [d] else ds

def collect (ds : List Nat) : List ItemUInt.Item → Option (List Nat)
  | [] => some ds
  | item :: rest =>
    match ItemUInt.reference (some item) with
    | none => none
    | some d => collect (insert ds d.toNat) rest

structure Slot where
  marker : BitVec 8
  live : BitVec 8
  id : NodeId

structure Table where
  localId : NodeId
  slots : Nat → Slot

inductive Selector where
  | localRecord
  | member (index : Nat)

def matchesDistance (t : Table) (distance index : Nat) : Bool :=
  let s := t.slots index
  s.marker == 1 && s.live != 0 && LogDistance.reference t.localId s.id == distance

def results (t : Table) (distance : Nat) : List Selector :=
  if distance = 0 then [.localRecord]
  else ((List.range NodeFind.slotCount).filter (matchesDistance t distance)).map Selector.member

def select (t : Table) (ds : List Nat) := (ds.flatMap (results t)).take 16

/-- None represents an absent or non-list field. Some [] is a valid
    empty distance list and still calls NodesPack twice. -/
def reference (t : Table) (field : Option (List ItemUInt.Item)) : Option (List Selector) := do
  let items ← field
  let ds ← collect [] items
  return select t ds

end Discv5.OnFindNode
