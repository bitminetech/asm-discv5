import ImportedProofs.Discv5OnPong.RISCV64Evidence

namespace Discv5.OnPong.RISCV64
open Discv5.Baseline
open PacketEncode.RISCV64 (ramView)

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
  image := Image.riscv64
  reference := ∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Result l i d code (ramView p initial) (ramView p v) ∧ Settlement c es v
  abi := ∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Protected c es v)
  termination := ∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 32 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    RaceFree c es v
  publicTrace := ∀ p base l i d d' code initial other (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ p base l i d d' code initial other (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases l i d d' code (ramView p initial) (ramView p other)
      (ramView p v) (ramView p w)
  timing := ∀ p base l i d d' code initial other (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Settlement c es v

end Discv5.OnPong.RISCV64
