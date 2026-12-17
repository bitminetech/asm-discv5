import ImportedProofs.Discv5LookupAdvance.X86_64Evidence
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

/-- The caller owns the lookup, request slots, transport state, scratch
    and action buffer. The active flag, target and candidate identifiers,
    order and flags, available slots, completion count, buffer geometry,
    message encoding choices and transport trace parameters are public.
    Keys, request counters, randomness and unused storage may vary. The
    caller controls preparation, invocation and use of returned data.
    The only publications are the requested transport actions and the
    final lookup record. Timing here concerns the architectural trace. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ l i peers d code initial auth (c : Driver l i peers d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Outcome l i peers d code (byteView initial.mem) (byteView v.mem) (reference i) ∧ Settlement auth c es v
  abi := ∀ l i peers d code initial auth (c : Driver l i peers d code initial),
    Boundary auth c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ l i peers d code initial auth (c : Driver l i peers d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Protected auth c es v)
  termination := ∀ l i peers d code initial auth (c : Driver l i peers d code initial),
    Boundary auth c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 119 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ l i peers d code initial auth (c : Driver l i peers d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    RaceFree auth c es v
  publicTrace := ∀ l i peers peers' d d' code initial other auth (c : Driver l i peers d code initial)
    (c' : Driver l i peers' d' code other), Boundary auth c → Boundary auth c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ l i peers peers' d d' code initial other auth (c : Driver l i peers d code initial)
    (c' : Driver l i peers' d' code other), Boundary auth c → Boundary auth c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases l i code peers peers' (byteView initial.mem) (byteView other.mem) d d'
      (route i) (byteView initial.mem) (byteView other.mem) (byteView v.mem) (byteView w.mem)
  timing := ∀ l i peers peers' d d' code initial other auth (c : Driver l i peers d code initial)
    (c' : Driver l i peers' d' code other), Boundary auth c → Boundary auth c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ l i peers d code initial auth (c : Driver l i peers d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Settlement auth c es v

end Discv5.LookupAdvance.X86_64
