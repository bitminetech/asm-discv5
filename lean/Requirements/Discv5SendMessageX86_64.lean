import ImportedProofs.Discv5SendMessage.X86_64Contract

namespace Discv5.SendMessage.X86_64
open Discv5.Baseline
open Crypto.X86_64 (byteView)

/-- L0 nonce return. The caller owns the state, transient scratch, stack
    and action queue. Public observations include table search decisions,
    packet lengths, queue occupancy and the SEND record described by Release.
    Latencies must be functions of the modeled observations. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ l i code (c : Context l i code) s, Interface c s →
    ∀ es t, Execution c s es t → Functional l i (byteView s.mem) (byteView t.mem)
  abi := ∀ l i code (c : Context l i code) s, Interface c s →
    ∀ es t, Execution c s es t → Returned l s t
  memorySafety := Links ∧ (∀ l i code (c : Context l i code) s, Interface c s →
    ∀ es t, Execution c s es t → Protected c s es)
  termination := ∀ l i code (c : Context l i code) s, Interface c s →
    (∃ es t, Execution c s es t) ∧
    ∀ es t, Execution c s es t → (es.map Event.steps).sum ≤ instructionBound c s
  concurrency := ∀ l i code (c : Context l i code) s, Interface c s →
    ∀ es t, Execution c s es t → RaceFree c s t es
  publicTrace := ∀ l i k code (c : Context l i code) (d : Context l k code) s u,
    Interface c s → Interface d u → Comparable c d s u →
    ∀ es fs t v, Execution c s es t → Execution d u fs v → es = fs
  disclosure := ∀ l i k code (c : Context l i code) (d : Context l k code) s u,
    Interface c s → Interface d u → Comparable c d s u →
    ∀ es fs t v, Execution c s es t → Execution d u fs v →
    Disclosure l i k (byteView t.mem) (byteView v.mem)
  timing := ∀ l i k code (c : Context l i code) (d : Context l k code) s u,
    Interface c s → Interface d u → Comparable c d s u →
    ∀ es fs t v, Execution c s es t → Execution d u fs v →
    ∀ latency : Event → Nat, (es.map latency).sum = (fs.map latency).sum
  effects := ∀ l i code (c : Context l i code) s, Interface c s →
    ∀ es t, Execution c s es t →
    Accounted l i (byteView s.mem) (byteView t.mem) ∧ Recorded c s (labels s.rip l s i) es

end Discv5.SendMessage.X86_64
