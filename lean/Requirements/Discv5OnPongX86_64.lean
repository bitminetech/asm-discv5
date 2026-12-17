import ImportedProofs.Discv5OnPong.X86_64Evidence

namespace Discv5.OnPong.X86_64
open Discv5.Baseline
open Crypto.X86_64 (byteView)

/-- The caller supplies the public PONG fields and descriptor offsets,
    sender, source, request table and peer data, clock and queue sizes.
    It owns the private state, scratch, queue and live stack until return.
    The loader grants the linked images and ordinary memory accesses.
    Invalid IDs, sequences or unmatched requests preserve the data.
    A match retires the check even when no endpoint can be published.
    Only a newer peer sequence triggers the FINDNODE refresh.
    Keys, randomness, unused bytes and private transport state may vary
    under the public session choices, encoding sequence and bindings.
    The caller controls invocation and release of the endpoint and any
    accounted send. Timing covers costs of architectural events. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Result l i d code (byteView initial.mem) (byteView v.mem) ∧ Settlement auth c es v
  abi := ∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Protected auth c es v)
  termination := ∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 32 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    RaceFree auth c es v
  publicTrace := ∀ l i d d' code initial other auth (c : Driver l i d code initial)
    (c' : Driver l i d' code other), Boundary auth c → Boundary auth c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ l i d d' code initial other auth (c : Driver l i d code initial)
    (c' : Driver l i d' code other), Boundary auth c → Boundary auth c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases l i d d' code (byteView initial.mem) (byteView other.mem)
      (byteView v.mem) (byteView w.mem)
  timing := ∀ l i d d' code initial other auth (c : Driver l i d code initial)
    (c' : Driver l i d' code other), Boundary auth c → Boundary auth c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Settlement auth c es v

end Discv5.OnPong.X86_64
