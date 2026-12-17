import ImportedProofs.Discv5OnFindNode.X86_64Evidence

namespace Discv5.OnFindNode.X86_64
open Discv5.Baseline
open Crypto.X86_64 (byteView)

/-- The caller provides a decoded public RLP query, public descriptor
    offsets for short byte strings, a routing table, bounded canonical
    records, source, request ID, and the state and queue for replies.
    It owns all mutable storage through return. The loader supplies the
    linked image and ordinary memory and execution grants. Invalid input
    suppresses the response. Otherwise the handler counts greedy NODES
    groups and calls the transport in order with that same total.
    Keys, randomness, unused storage and private transport data may vary
    under the nested public choices and bindings. Disclosure covers each
    ordered send and timing is measured over architectural events. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Outcome l i d (byteView initial.mem) (byteView v.mem) ∧ Settlement auth c es v
  abi := ∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Protected auth c es v)
  termination := ∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 119995 ∧ Budget auth c (es.map Event.steps).sum)
  concurrency := ∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    RaceFree auth c es v
  publicTrace := ∀ l i d d' code initial other auth auth' (c : Driver l i d code initial)
    (c' : Driver l i d' code other), Boundary auth c → Boundary auth' c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ l i d d' code initial other auth auth' (c : Driver l i d code initial)
    (c' : Driver l i d' code other), Boundary auth c → Boundary auth' c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases l i d d' (byteView initial.mem) (byteView other.mem)
      (byteView v.mem) (byteView w.mem)
  timing := ∀ l i d d' code initial other auth auth' (c : Driver l i d code initial)
    (c' : Driver l i d' code other), Boundary auth c → Boundary auth' c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Settlement auth c es v

end Discv5.OnFindNode.X86_64
