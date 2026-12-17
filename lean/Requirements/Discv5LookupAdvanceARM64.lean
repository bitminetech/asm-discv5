import ImportedProofs.Discv5LookupAdvance.ARM64Evidence
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

/-- The caller owns the lookup, request slots, transport state, scratch
    and action buffer. The active flag, target and candidate identifiers,
    order and flags, available slots, completion count, buffer geometry,
    message encoding choices and transport trace parameters are public.
    Keys, request counters, randomness and unused storage may vary. The
    caller controls preparation, invocation and use of returned data.
    The only publications are the requested transport actions and the
    final lookup record. Timing here concerns the architectural trace. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ l i peers d code initial (c : Driver l i peers d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Outcome l i peers d code initial.mem v.mem (reference i) ∧ Settlement c es v
  abi := ∀ l i peers d code initial (c : Driver l i peers d code initial),
    Boundary c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ l i peers d code initial (c : Driver l i peers d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Protected c es v)
  termination := ∀ l i peers d code initial (c : Driver l i peers d code initial),
    Boundary c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 119 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ l i peers d code initial (c : Driver l i peers d code initial),
    Boundary c → ∀ es v, Execution c es v →
    RaceFree c es v
  publicTrace := ∀ l i peers peers' d d' code initial other (c : Driver l i peers d code initial)
    (c' : Driver l i peers' d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ l i peers peers' d d' code initial other (c : Driver l i peers d code initial)
    (c' : Driver l i peers' d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases l i code peers peers' initial.mem other.mem d d'
      (route i) initial.mem other.mem v.mem w.mem
  timing := ∀ l i peers peers' d d' code initial other (c : Driver l i peers d code initial)
    (c' : Driver l i peers' d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ l i peers d code initial (c : Driver l i peers d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Settlement c es v

end Discv5.LookupAdvance.ARM64
