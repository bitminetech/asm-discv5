import ImportedProofs.Discv5RequestStart.ARM64Evidence
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

/-- The caller supplies the peer, the request kind and up to three
    packed distances. The first free slot is public. A full table yields
    zero and causes no delivery. The caller owns the table, queue,
    scratch, and send state. The loader supplies code and access grants.
    Encoding choices and the send trace parameters are public. Request
    IDs, keys, randomness and unspecified storage may vary. The caller
    controls invocation and the use of the resulting encrypted actions. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ l i a code initial (c : Driver l i a code initial),
    Boundary c → ∀ es v, Execution c es v →
    ResultState l i a code initial v ∧ Settlement c es v ∧
    ((reference l a i initial.mem).address = 0 ↔ ∀ z < 32, marker initial.mem l z ≠ 0)
  abi := ∀ l i a code initial (c : Driver l i a code initial),
    Boundary c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ l i a code initial (c : Driver l i a code initial),
    Boundary c → ∀ es v, Execution c es v →
    Protected c es v)
  termination := ∀ l i a code initial (c : Driver l i a code initial),
    Boundary c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 71 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ l i a code initial (c : Driver l i a code initial),
    Boundary c → ∀ es v, Execution c es v →
    RaceFree c es v
  publicTrace := ∀ l i i' a code initial other (c : Driver l i a code initial)
    (d : Driver l i' a code other), Boundary c → Boundary d → Comparable c d →
    ∀ es fs v w, Execution c es v → Execution d fs w → es = fs
  disclosure := ∀ l i i' a code initial other (c : Driver l i a code initial)
    (d : Driver l i' a code other), Boundary c → Boundary d → Comparable c d →
    ∀ es fs v w, Execution c es v → Execution d fs w →
    Releases l code (deliveries l initial.mem a i)
      (deliveries l other.mem a i') initial.mem other.mem v.mem w.mem
  timing := ∀ l i i' a code initial other (c : Driver l i a code initial)
    (d : Driver l i' a code other), Boundary c → Boundary d → Comparable c d →
    ∀ es fs v w, Execution c es v → Execution d fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ l i a code initial (c : Driver l i a code initial),
    Boundary c → ∀ es v, Execution c es v →
    Settlement c es v

end Discv5.RequestStart.ARM64
