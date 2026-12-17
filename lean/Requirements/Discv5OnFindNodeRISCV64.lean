import ImportedProofs.Discv5OnFindNode.RISCV64Evidence

namespace Discv5.OnFindNode.RISCV64
open Discv5.Baseline
open PacketEncode.RISCV64 (ramView)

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
  image := Image.riscv64
  reference := ∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Outcome l i d (ramView p initial) (ramView p v) ∧ Settlement c es v
  abi := ∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Protected c es v)
  termination := ∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 119995 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    RaceFree c es v
  publicTrace := ∀ p base l i d d' code initial other (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ p base l i d d' code initial other (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases l i d d' (ramView p initial) (ramView p other)
      (ramView p v) (ramView p w)
  timing := ∀ p base l i d d' code initial other (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Settlement c es v

end Discv5.OnFindNode.RISCV64
