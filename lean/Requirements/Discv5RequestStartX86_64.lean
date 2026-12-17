import ImportedProofs.Discv5RequestStart.X86_64Evidence
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

/-- The caller supplies the peer, the request kind and up to three
    packed distances. The first free slot is public. A full table yields
    zero and causes no delivery. The caller owns the table, queue,
    scratch, and send state. The loader supplies code and access grants.
    Encoding choices and the send trace parameters are public. Request
    IDs, keys, randomness and unspecified storage may vary. The caller
    controls invocation and the use of the resulting encrypted actions. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ l i a code initial auth (c : Driver l i a code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    ResultState l i a code initial v ∧ Settlement auth c es v ∧
    ((reference l a i (byteView initial.mem)).address = 0 ↔ ∀ z < 32, marker (byteView initial.mem) l z ≠ 0)
  abi := ∀ l i a code initial auth (c : Driver l i a code initial),
    Boundary auth c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ l i a code initial auth (c : Driver l i a code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Protected auth c es v)
  termination := ∀ l i a code initial auth (c : Driver l i a code initial),
    Boundary auth c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 71 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ l i a code initial auth (c : Driver l i a code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    RaceFree auth c es v
  publicTrace := ∀ l i i' a code initial other auth auth' (c : Driver l i a code initial)
    (d : Driver l i' a code other), Boundary auth c → Boundary auth' d → Comparable c d →
    ∀ es fs v w, Execution c es v → Execution d fs w → es = fs
  disclosure := ∀ l i i' a code initial other auth auth' (c : Driver l i a code initial)
    (d : Driver l i' a code other), Boundary auth c → Boundary auth' d → Comparable c d →
    ∀ es fs v w, Execution c es v → Execution d fs w →
    Releases l code (deliveries l (byteView initial.mem) a i)
      (deliveries l (byteView other.mem) a i') (byteView initial.mem) (byteView other.mem) (byteView v.mem) (byteView w.mem)
  timing := ∀ l i i' a code initial other auth auth' (c : Driver l i a code initial)
    (d : Driver l i' a code other), Boundary auth c → Boundary auth' d → Comparable c d →
    ∀ es fs v w, Execution c es v → Execution d fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ l i a code initial auth (c : Driver l i a code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Settlement auth c es v

end Discv5.RequestStart.X86_64
