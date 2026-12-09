import Models.Discv5CandidateInsertRISCV64Boundary

namespace Discv5.CandidateInsert.RISCV64

open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

/-- The continuation, addressing, local and target IDs, incoming ID and
candidate IDs in order are public. Payload and candidate states are private. -/
structure SamePublic (p q : Placement) (s t : Machine) : Prop where
  link : link s = link t
  stack : stackPointer s = stackPointer t
  context : context s = context t
  localAddress : localId p s = localId q t
  lookupAddress : lookup s = lookup t
  nodeAddress : node s = node t
  localId : identifier (view p s) (localId p s) = identifier (view q t) (localId q t)
  targetId : identifier (view p s) (lookup s) = identifier (view q t) (lookup t)
  incomingId : identifier (view p s) (node s) = identifier (view q t) (node t)
  countEq : count p s s = count q t t
  candidates : ∀ i < count p s s,
    identifier (view p s) (slot s i) = identifier (view q t) (slot t i)

end Discv5.CandidateInsert.RISCV64
