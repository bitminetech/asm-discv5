import ImportedProofs.Discv5RequestEnd.ARM64Evidence
namespace Discv5.RequestEnd.ARM64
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

/-- The caller exclusively owns the request, routing and lookup state,
    transport, action queue, scratch and stack. The request is cleared and
    its slot joins the free list before lookup advancement. Public inputs
    include request purpose, success, time, routing fields and IDs, lookup
    contents, request availability, layout, action geometry and the nested
    transport choices and trace bindings. Keys, private transport fields
    and unused bytes may vary. The host supplies ordinary memory grants,
    executable images and the ISA environment for each reached call.
    Timing is measured over the architectural execution trace. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ l i book d code initial (c : Driver l i book d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Outcome l book d code initial.mem v.mem (reference i) ∧ Settlement c es v
  abi := ∀ l i book d code initial (c : Driver l i book d code initial),
    Boundary c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ l i book d code initial (c : Driver l i book d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Protected c es v)
  termination := ∀ l i book d code initial (c : Driver l i book d code initial),
    Boundary c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 9 ∧ Budget c (es.map Event.steps).sum)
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

end Discv5.RequestEnd.ARM64
