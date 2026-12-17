import ImportedProofs.Discv5LookupStart.X86_64Evidence
namespace Discv5.LookupStart.X86_64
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

/-- The caller owns the lookup and request slots, transport state,
    scratch, action buffer and stack. The target source is a stable
    32-byte input. Slot occupancy, node records used for seeding, the
    target and local identifiers, request availability, action geometry,
    transport choices and trace bindings are public. Transport secrets
    and unused storage can vary. The full path may emit a completion.
    The first vacant slot is otherwise seeded before the first advance.
    Timing is measured over the architectural execution trace. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ l i book d code initial auth (c : Driver l i book d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Outcome l i book d code (byteView initial.mem) (byteView v.mem) (reference i) ∧ Settlement auth c es v
  abi := ∀ l i book d code initial auth (c : Driver l i book d code initial),
    Boundary auth c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ l i book d code initial auth (c : Driver l i book d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Protected auth c es v)
  termination := ∀ l i book d code initial auth (c : Driver l i book d code initial),
    Boundary auth c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 1339 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ l i book d code initial auth (c : Driver l i book d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    RaceFree auth c es v
  publicTrace := ∀ l i book book' d d' code initial other auth (c : Driver l i book d code initial)
    (c' : Driver l i book' d' code other), Boundary auth c → Boundary auth c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ l i book book' d d' code initial other auth (c : Driver l i book d code initial)
    (c' : Driver l i book' d' code other), Boundary auth c → Boundary auth c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases l i code book book' (byteView initial.mem) (byteView other.mem) d d'
      (byteView v.mem) (byteView w.mem)
  timing := ∀ l i book book' d d' code initial other auth (c : Driver l i book d code initial)
    (c' : Driver l i book' d' code other), Boundary auth c → Boundary auth c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ l i book d code initial auth (c : Driver l i book d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Settlement auth c es v

end Discv5.LookupStart.X86_64
