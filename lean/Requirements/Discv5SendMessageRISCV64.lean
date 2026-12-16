import ImportedProofs.Discv5SendMessage.RISCV64Contract

namespace Discv5.SendMessage.RISCV64
open Discv5.Baseline
open Discv5.PacketEncode.RISCV64 (ramView)

/-- L0 nonce return. The caller owns the state, transient scratch, stack
    and action queue. Public observations include table search decisions,
    packet lengths, queue occupancy and the SEND record described by Release.
    Latencies must be functions of the modeled observations. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p l i code (c : Context p l i code) s, Interface c s →
    ∀ es t, Execution c s es t → Functional l i (ramView p s) (ramView p t)
  abi := ∀ p l i code (c : Context p l i code) s, Interface c s →
    ∀ es t, Execution c s es t → Returned l s t
  memorySafety := Links ∧ (∀ p l i code (c : Context p l i code) s, Interface c s →
    ∀ es t, Execution c s es t → Protected c s es)
  termination := ∀ p l i code (c : Context p l i code) s, Interface c s →
    (∃ es t, Execution c s es t) ∧
    ∀ es t, Execution c s es t → (es.map Event.steps).sum ≤ instructionBound c s
  concurrency := ∀ p l i code (c : Context p l i code) s, Interface c s →
    ∀ es t, Execution c s es t → RaceFree c s t es
  publicTrace := ∀ p l i k code (c : Context p l i code) (d : Context p l k code) s u,
    Interface c s → Interface d u → Comparable c d s u →
    ∀ es fs t v, Execution c s es t → Execution d u fs v → es = fs
  disclosure := ∀ p l i k code (c : Context p l i code) (d : Context p l k code) s u,
    Interface c s → Interface d u → Comparable c d s u →
    ∀ es fs t v, Execution c s es t → Execution d u fs v →
    Disclosure l i k (ramView p t) (ramView p v)
  timing := ∀ p l i k code (c : Context p l i code) (d : Context p l k code) s u,
    Interface c s → Interface d u → Comparable c d s u →
    ∀ es fs t v, Execution c s es t → Execution d u fs v →
    ∀ latency : Event → Nat, (es.map latency).sum = (fs.map latency).sum
  effects := ∀ p l i code (c : Context p l i code) s, Interface c s →
    ∀ es t, Execution c s es t →
    Accounted l i (ramView p s) (ramView p t) ∧ Recorded c s (labels c.base l s i) es

end Discv5.SendMessage.RISCV64
