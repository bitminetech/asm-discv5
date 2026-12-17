import ImportedProofs.Discv5OnNodes.RISCV64Prices

namespace Discv5.OnNodes.RISCV64
open Discv5.Baseline
open Discv5.RequestDispatch (Chain)
open PacketEncode.RISCV64 (ramView)

/-- The owner supplies the decoded packet, sender, outstanding requests,
    lookup and routing state, transport inputs and disjoint regions in
    Boundary. It holds the nested stack, actions and scratch through return.
    Calls identifies public routing choices, descriptor offsets for
    eligible records, code and deployment grants. Comparable fixes public
    call geometry, time and capacity. Private transport material, unused
    storage and data outside the public projections may differ.
    Rejected responses leave the database and queue unchanged. Accepted
    records expose only routing decisions and reserved FOUND events.
    A final response can also release the follow-up sends and completion
    events allowed by the lookup policy. The caller controls invocation
    and delivery. Timing charges architectural operations and the paired
    schedules of nested decoders. -/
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
    (∀ es v, Execution c es v → es.length ≤ 5143 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    RaceFree c es v
  publicTrace := ∀ p base l i d d' code initial other (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other), Boundary c → Boundary c' → Comparable c c' → Calls c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Aligned (Paired l i p base) es fs
  disclosure := ∀ p base l i d d' code initial other (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other), Boundary c → Boundary c' → Comparable c c' → Calls c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Chain (Coupled (Audit c) (Audit c') (Released c c')) (route i)
      (initial,other) (es.zip fs) (v,w)
  timing := ∀ p base l i d d' code initial other (c : Driver p base l i d code initial)
    (c' : Driver p base l i d' code other), Boundary c → Boundary c' → Comparable c c' → Calls c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : Costs, ∃ n, Charges cost l i p base es fs n n
  effects := ∀ p base l i d code initial (c : Driver p base l i d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Settlement c es v

end Discv5.OnNodes.RISCV64
