import ImportedProofs.Discv5RandomRISCV64.LoopGeometry

namespace Discv5.Random.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Hash.RISCV64 (LinkedImage)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

structure LoopEffect (linked : LinkedImage) (s out : CPU) : Prop where
  pc : out.pc = wrappedAddress linked + 124#64
  stack : out.reg 2 = s.reg 2
  state : out.reg 9 = s.reg 9
  counter : goldWord out 32 = Reference.finalCounter (goldWord s 32) (remaining s)
  bytes : ∀ i < remaining s, out.mem.read8 (s.reg 18 + BitVec.ofNat 64 i) =
    (Reference.outputByte (keyBytes s) (goldWord s 32) i).toBitVec
  saved : ∀ o, o + 8 ≤ 104 → out.mem.read64 (s.reg 2 + BitVec.ofNat 64 o) =
    s.mem.read64 (s.reg 2 + BitVec.ofNat 64 o)
  frame : ∀ a, ¬ (wholeFrame s).Contains a → ¬ (counterRegion s).Contains a →
    ¬ (outputRegion s).Contains a → out.mem.read8 a = s.mem.read8 a

theorem LoopEffect.zero {linked : LinkedImage} {s : CPU}
    (pc : (guardState s).pc = wrappedAddress linked + 124#64) (empty : remaining s = 0) :
    LoopEffect linked s (guardState s) := by
  refine ⟨pc,guard_reg _ _,guard_reg _ _,?_,?_,?_,?_⟩
  · rw [(guard_message s).2,empty]
    exact (BitVec.add_zero _).symm
  · intro i inside
    omega
  · intro o _
    rw [(guard_keeps s).2]
  · intro a _ _ _
    rw [(guard_keeps s).2]

theorem LoopEffect.prepend {linked : LinkedImage} {s mid out : CPU}
    (regions : BlockRegions s) (positive : 0 < remaining s)
    (first : RoundEffect linked s mid) (rest : LoopEffect linked mid out) :
    LoopEffect linked s out := by
  have sameStack := block_stack_region first
  have sameCounter := block_counter_region first
  have subset := (next_output first regions.output).2
  have belongs (i : Nat) (hit : i < remaining s) : (outputRegion s).Contains
      (s.reg 18 + BitVec.ofNat 64 i) :=
    caller_region_contains_offset (outputRegion s) regions.output i hit
  refine ⟨rest.pc,rest.stack.trans first.stack,rest.state.trans first.state,?_,?_,?_,?_⟩
  · exact rest.counter.trans (by
      rw [first.counter,first.remainder]
      exact (Reference.finalCounter_step _ _ positive).symm)
  · intro i inside
    by_cases head : i < portion s
    · let a := s.reg 18 + BitVec.ofNat 64 i
      have hit := belongs i inside
      have stack : ¬ (wholeFrame mid).Contains a :=
        fun h => regions.outputStack a ⟨hit,sameStack ▸ h⟩
      have counter : ¬ (counterRegion mid).Contains a :=
        fun h => regions.outputState a ⟨hit,counter_inside_state regions.state a (sameCounter ▸ h)⟩
      exact (rest.frame a stack counter (next_output_separate first regions.output i head)).trans
        (first.bytes i head)
    · change ¬ i < min (remaining s) 32 at head
      have full : portion s = 32 := Nat.min_eq_right (by omega)
      have index : 32 + (i - 32) = i := by omega
      have tailBound : i - 32 < remaining mid := by rw [first.remainder,full]; omega
      have byte := rest.bytes (i - 32) tailBound
      rw [first.cursor,full,BitVec.add_assoc,← BitVec.ofNat_add,index,first.key,first.counter] at byte
      have ref := Reference.outputByte_tail (keyBytes s) (goldWord s 32) (i - 32)
      rw [index] at ref
      exact byte.trans (congrArg UInt8.toBitVec ref.symm)
  · intro o ho
    have h := rest.saved o ho
    rw [first.stack] at h
    exact h.trans (first.saved o ho)
  · intro a outsideStack outsideCounter outsideOutput
    have stack : ¬ (wholeFrame mid).Contains a := fun h => outsideStack (sameStack ▸ h)
    have counter : ¬ (counterRegion mid).Contains a := fun h => outsideCounter (sameCounter ▸ h)
    have dst : ¬ (outputRegion mid).Contains a := fun h => outsideOutput (subset a h)
    exact (rest.frame a stack counter dst).trans (first.frame a outsideStack outsideCounter
      (fun i h eq => outsideOutput (eq.symm ▸ belongs i (Nat.lt_of_lt_of_le h (Nat.min_le_left ..)))))

end Discv5.Random.RISCV64
