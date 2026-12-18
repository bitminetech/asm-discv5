import ImportedProofs.Discv5Timers.X86_64Disclose

namespace Discv5.Timers.X86_64
open Discv5.Baseline
open Crypto.X86_64 (byteView)

/-- The caller owns the routing table, requests, lookups, transport,
    action buffer, scratch space and stack. Time, deadlines, scheduling
    fields, lookup contents, public identifiers, allocation decisions,
    layout and nested public transport choices govern the trace. Keys,
    private transport data and unused storage may vary. The host supplies
    the executable image and access grants at each reached call. Timing
    is measured over the architectural execution trace. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ l i b allocated code initial auth (c : Driver l i b allocated code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Result l code b i allocated (byteView initial.mem) (byteView v.mem) ∧ Settlement auth c es v
  abi := ∀ l i b allocated code initial auth (c : Driver l i b allocated code initial),
    Boundary auth c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ l i b allocated code initial auth (c : Driver l i b allocated code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Protected auth c es v)
  termination := ∀ l i b allocated code initial auth (c : Driver l i b allocated code initial),
    Boundary auth c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 558 ∧ (es.flatMap Event.wrapper).length ≤ 13392 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ l i b allocated code initial auth (c : Driver l i b allocated code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    RaceFree auth c es v
  publicTrace := ∀ l i b b' allocated code initial other auth (c : Driver l i b allocated code initial)
    (c' : Driver l i b' allocated code other), Boundary auth c → Boundary auth c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ l i b b' allocated code initial other auth (c : Driver l i b allocated code initial)
    (c' : Driver l i b' allocated code other), Boundary auth c → Boundary auth c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases auth c c' es v w
  timing := ∀ l i b b' allocated code initial other auth (c : Driver l i b allocated code initial)
    (c' : Driver l i b' allocated code other), Boundary auth c → Boundary auth c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ l i b allocated code initial auth (c : Driver l i b allocated code initial),
    Boundary auth c → ∀ es v, Execution c es v →
    Settlement auth c es v

end Discv5.Timers.X86_64
