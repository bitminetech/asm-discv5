import ImportedProofs.Discv5LookupStart.ARM64Evidence
namespace Discv5.LookupStart.ARM64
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

/-- The caller owns the lookup and request slots, transport state,
    scratch, action buffer and stack. The target source is a stable
    32-byte input. Slot occupancy, node records used for seeding, the
    target and local identifiers, request availability, action geometry,
    transport choices and trace bindings are public. Transport secrets
    and unused storage can vary. The full path may emit a completion.
    The first vacant slot is otherwise seeded before the first advance.
    Timing is measured over the architectural execution trace. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ l i book d code initial (c : Driver l i book d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Outcome l i book d code initial.mem v.mem (reference i) ∧ Settlement c es v
  abi := ∀ l i book d code initial (c : Driver l i book d code initial),
    Boundary c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ l i book d code initial (c : Driver l i book d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Protected c es v)
  termination := ∀ l i book d code initial (c : Driver l i book d code initial),
    Boundary c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 1339 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ l i book d code initial (c : Driver l i book d code initial),
    Boundary c → ∀ es v, Execution c es v →
    RaceFree c es v
  publicTrace := ∀ l i book book' d d' code initial other (c : Driver l i book d code initial)
    (c' : Driver l i book' d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ l i book book' d d' code initial other (c : Driver l i book d code initial)
    (c' : Driver l i book' d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases l i code book book' initial.mem other.mem d d'
      v.mem w.mem
  timing := ∀ l i book book' d d' code initial other (c : Driver l i book d code initial)
    (c' : Driver l i book' d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ l i book d code initial (c : Driver l i book d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Settlement c es v

end Discv5.LookupStart.ARM64
