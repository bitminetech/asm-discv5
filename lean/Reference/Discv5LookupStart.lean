import Reference.Discv5LookupAdvance
import Reference.Discv5NodeFind

namespace Discv5.LookupStart
open CandidateInsert (Node Candidate)
open LogDistance (NodeId)

structure Slot where
  marker : BitVec 8
  node : Node

structure Input where
  localId : NodeId
  target : NodeId
  active : Fin 4 → BitVec 64
  nodes : Nat → Slot
  free : List (Fin 32)
  capacity : Nat
  used : Nat

def vacant (i : Input) : Option (Fin 4) :=
  ([0,1,2,3] : List (Fin 4)).find? fun k => i.active k == 0

def seed (i : Input) (xs : List Candidate) (k : Nat) :=
  let slot := i.nodes k
  if slot.marker = 1 then (CandidateInsert.reference i.localId i.target slot.node xs).2
  else xs

def seededPrefix (i : Input) (n : Nat) :=
  (List.range n).foldl (seed i) []

def lookup (i : Input) (slot : Fin 4) : LookupAdvance.Input where
  active := 1
  lookup := slot
  target := i.target
  found := 0
  candidates := seededPrefix i NodeFind.slotCount
  free := i.free
  capacity := i.capacity
  used := i.used

inductive Result where
  | full (completion : Option EmitDone.Record)
  | started (initial : LookupAdvance.Input) (advance : LookupAdvance.Result)

/-- A full lookup table requests a completion for the original target.
    Insertion uses members only, including members not yet known live. -/
def reference (i : Input) : Result :=
  match vacant i with
  | none => .full (EmitDone.reference i.capacity i.used (LookupAdvance.targetByte i.target) 0)
  | some slot => .started (lookup i slot) (LookupAdvance.reference (lookup i slot))

end Discv5.LookupStart
