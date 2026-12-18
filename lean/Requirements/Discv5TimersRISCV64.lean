import ImportedProofs.Discv5Timers.RISCV64Disclose

namespace Discv5.Timers.RISCV64
open Discv5.Baseline
open Discv5.PacketEncode.RISCV64 (ramView)

/-- The caller owns the routing table, requests, lookups, transport,
    action buffer, scratch space and stack. Time, deadlines, scheduling
    fields, lookup contents, public identifiers, allocation decisions,
    layout and nested public transport choices govern the trace. Keys,
    private transport data and unused storage may vary. The host supplies
    the executable image and access grants at each reached call. Timing
    is measured over the architectural execution trace. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p base l i b allocated code initial (c : Driver p base l i b allocated code initial),
    Boundary c → ∀ es v, Execution c es v →
    Result l code b i allocated (ramView p initial) (ramView p v) ∧ Settlement c es v
  abi := ∀ p base l i b allocated code initial (c : Driver p base l i b allocated code initial),
    Boundary c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ p base l i b allocated code initial (c : Driver p base l i b allocated code initial),
    Boundary c → ∀ es v, Execution c es v →
    Protected c es v)
  termination := ∀ p base l i b allocated code initial (c : Driver p base l i b allocated code initial),
    Boundary c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 558 ∧ (es.flatMap Event.wrapper).length ≤ 13392 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ p base l i b allocated code initial (c : Driver p base l i b allocated code initial),
    Boundary c → ∀ es v, Execution c es v →
    RaceFree c es v
  publicTrace := ∀ p base l i b b' allocated code initial other (c : Driver p base l i b allocated code initial)
    (c' : Driver p base l i b' allocated code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ p base l i b b' allocated code initial other (c : Driver p base l i b allocated code initial)
    (c' : Driver p base l i b' allocated code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases c c' es v w
  timing := ∀ p base l i b b' allocated code initial other (c : Driver p base l i b allocated code initial)
    (c' : Driver p base l i b' allocated code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ p base l i b allocated code initial (c : Driver p base l i b allocated code initial),
    Boundary c → ∀ es v, Execution c es v →
    Settlement c es v

end Discv5.Timers.RISCV64
