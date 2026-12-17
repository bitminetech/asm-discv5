import ImportedProofs.Discv5OnFindNode.ARM64Evidence

namespace Discv5.OnFindNode.ARM64
open Discv5.Baseline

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
  image := arm64Image Image.arm64
  reference := ∀ l i d code initial (c : Driver l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Outcome l i d initial.mem v.mem ∧ Settlement c es v
  abi := ∀ l i d code initial (c : Driver l i d code initial),
    Boundary c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ l i d code initial (c : Driver l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Protected c es v)
  termination := ∀ l i d code initial (c : Driver l i d code initial),
    Boundary c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 119995 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ l i d code initial (c : Driver l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    RaceFree c es v
  publicTrace := ∀ l i d d' code initial other (c : Driver l i d code initial)
    (c' : Driver l i d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ l i d d' code initial other (c : Driver l i d code initial)
    (c' : Driver l i d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases l i d d' initial.mem other.mem
      v.mem w.mem
  timing := ∀ l i d d' code initial other (c : Driver l i d code initial)
    (c' : Driver l i d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ l i d code initial (c : Driver l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Settlement c es v

end Discv5.OnFindNode.ARM64
