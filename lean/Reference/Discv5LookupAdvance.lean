import Reference.Discv5CandidateInsert
import Reference.Discv5LookupDistances
import Reference.Discv5EmitDone

namespace Discv5.LookupAdvance

open CandidateInsert (Candidate)
open LogDistance (NodeId)

abbrev Word := BitVec 64

/-- Slots are numbered in table order. The caller maintains the order of
    the candidate array, with nearer candidates first. -/
structure Input where
  active : Word
  lookup : Fin 4
  target : NodeId
  found : Word
  candidates : List Candidate
  free : List (Fin 32)
  capacity : Nat
  used : Nat

def eligible (c : Candidate) : Bool := c.state == 0
def asked (c : Candidate) : Bool := c.state == 1

def Input.pending (i : Input) := (i.candidates.filter asked).length
def Input.fresh (i : Input) := i.candidates.filter eligible

def Input.Valid (i : Input) : Prop :=
  i.candidates.length ≤ 16 ∧ i.free.Pairwise (fun a b => a.val < b.val)

def tag (slot : Fin 4) : Word := 259 ||| (BitVec.ofNat 64 slot.val <<< 16)

structure Attempt where
  candidate : Candidate
  kind : Word
  distances : Word
  count : Word
  allocated : Option (Fin 32)

def attempt (i : Input) (candidate : Candidate) (allocated : Option (Fin 32)) : Attempt :=
  let pair := LookupDistances.reference i.target candidate.peer.id
  ⟨candidate,tag i.lookup,pair.1,pair.2,allocated⟩

/-- A failed allocation leaves the outstanding count below alpha, so
    later candidates are still tried even with no space in the table. -/
def trials (pending room : Nat) (xs : List Candidate) : List Candidate :=
  if room < 3 - pending then xs else xs.take (3 - pending)

def selected (pending room : Nat) (xs : List Candidate) : List Candidate :=
  xs.take (min room (3 - pending))

def attempts (i : Input) : List Attempt :=
  (trials i.pending i.free.length i.fresh).zipIdx.map fun (c,j) => attempt i c i.free[j]?

def targetByte (id : NodeId) (index : Nat) : BitVec 8 :=
  id.extractLsb' ((31-index)*8) 8

inductive Result where
  | idle
  | running (requests : List Attempt)
  | done (record : Option EmitDone.Record)

def reference (i : Input) : Result :=
  if i.active = 0 then .idle
  else if i.pending = 0 ∧ i.fresh = [] then
    .done (EmitDone.reference i.capacity i.used (targetByte i.target) i.found)
  else .running (attempts i)

end Discv5.LookupAdvance
