import ImportedProofs.Discv5OnNodes.X86_64Prices

namespace Discv5.OnNodes.X86_64
open Discv5.Baseline
open Discv5.RequestDispatch (Chain)
open Crypto.X86_64 (byteView)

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
    (∀ es v, Execution c es v → es.length ≤ 5143 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    RaceFree auth c es v
  publicTrace := ∀ l i d d' code initial other auth (c : Driver l i d code initial)
    (c' : Driver l i d' code other), Boundary auth c → Boundary auth c' → Comparable c c' → Calls c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Aligned (Paired l i) es fs
  disclosure := ∀ l i d d' code initial other auth (c : Driver l i d code initial)
    (c' : Driver l i d' code other), Boundary auth c → Boundary auth c' → Comparable c c' → Calls c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Chain (Coupled (Audit auth c) (Audit auth c') (Released c c')) (route i)
      (initial,other) (es.zip fs) (v,w)
  timing := ∀ l i d d' code initial other auth (c : Driver l i d code initial)
    (c' : Driver l i d' code other), Boundary auth c → Boundary auth c' → Comparable c c' → Calls c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : Costs, ∃ n, Charges cost l i es fs n n
  effects := ∀ l i d code initial auth (c : Driver l i d code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Settlement auth c es v

end Discv5.OnNodes.X86_64
