import ImportedProofs.Secp256k1Verify.ARM64.ScalarStages

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

attribute [local irreducible] runDecoded Crypto.P256.ModMul.referenceValue Crypto.P256.ModPow.referenceValue

structure LocalModularStep (site : ModularStep) (s t u : State) : Prop where
  scalarState : ScalarState s u (localScalar u)
  value : localScalar u site.result = Crypto.P256.ModMul.referenceValue order
    (localScalar t site.left) (localScalar t site.right)
  keeps : ∀ slot, slot ≠ site.result → localScalar u slot = localScalar t slot
  cells : ∀ p, ¬ (localSlot s site.result.offset 32).Contains p → u.mem.cells p = t.mem.cells p

theorem Entry.modularLocal {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (state : ScalarState s t (localScalar t))
    (step : ModularStep) (pc : t.pc = s.pc + BitVec.ofNat 64 step.site.argumentOffset)
    (other : localScalar t step.right < order) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length ≤ 223 ∧
      out.pc = s.pc + BitVec.ofNat 64 (step.site.offset + 4) ∧ LocalModularStep step s t out ∧ ScalarCallTrace s step.site tail := by
  obtain ⟨tail, u, path, cost, atPC, next, cells, traced⟩ := h.modularStep run state step pc other
  refine ⟨tail, u, path, cost, atPC, ⟨⟨next.stack, next.live, next.destination, next.modulus,
    fun _ => rfl, next.frame⟩, ?_, ?_, cells⟩, traced⟩
  · rw [next.locals, ModularStep.update, if_pos rfl]
  · intro slot unequal
    rw [next.locals, ModularStep.update, if_neg unequal]

structure LocalInverse (s t u : State) : Prop where
  scalarState : ScalarState s u (localScalar u)
  value : localScalar u .inverse = Crypto.P256.ModPow.referenceValue order
    (localScalar t .scratch) (order - 2)
  keeps : ∀ slot, slot ≠ .inverse → localScalar u slot = localScalar t slot
  cells : ∀ p, ¬ (Crypto.HMACSHA256.stackRegion t.sp 160).Contains p →
    ¬ (localSlot s 640 32).Contains p → u.mem.cells p = t.mem.cells p

theorem Entry.inverseLocal {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (state : ScalarState s t (localScalar t))
    (pc : t.pc = s.pc + 0x1cc#64) (reduced : localScalar t .scratch < order) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length ≤ 115755 ∧
      out.pc = s.pc + 0x1e0#64 ∧ LocalInverse s t out ∧ ScalarCallTrace s .inverse tail := by
  obtain ⟨tail, u, path, cost, atPC, next, cells, traced⟩ := h.modularInverse run state pc reduced
  refine ⟨tail, u, path, cost, atPC, ⟨⟨next.stack, next.live, next.destination, next.modulus,
    fun _ => rfl, next.frame⟩, ?_, ?_, cells⟩, traced⟩
  · rw [next.locals, inverseUpdate, if_pos rfl]
  · intro slot unequal
    rw [next.locals, inverseUpdate, if_neg unequal]

end Discv5.Imported.Secp256k1Verify.ARM64
