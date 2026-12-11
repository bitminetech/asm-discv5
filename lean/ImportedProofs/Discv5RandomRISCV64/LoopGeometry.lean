import ImportedProofs.Discv5RandomRISCV64.Budget

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Hash.RISCV64 (LinkedImage)

set_option maxRecDepth 18000
set_option maxHeartbeats 1900000

theorem block_stack_region {linked : LinkedImage} {s out : CPU} (effect : RoundEffect linked s out) :
    wholeFrame out = wholeFrame s := by unfold wholeFrame; rw [effect.stack]

theorem block_state_region {linked : LinkedImage} {s out : CPU} (effect : RoundEffect linked s out) :
    stateRegion out = stateRegion s := by unfold stateRegion; rw [effect.state]

theorem block_counter_region {linked : LinkedImage} {s out : CPU} (effect : RoundEffect linked s out) :
    counterRegion out = counterRegion s := by unfold counterRegion; rw [effect.state]

theorem after_cursor {linked : LinkedImage} {s out : CPU} (effect : RoundEffect linked s out)
    (valid : (outputRegion s).Valid) (pos : 0 < remaining out) :
    (out.reg 18).toNat = (s.reg 18).toNat + portion s := by
  have limit : (s.reg 18).toNat + remaining s ≤ 2^64 := valid
  have amount : portion s ≤ remaining s := Nat.min_le_left ..
  have left := effect.remainder
  rw [effect.cursor,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : portion s < 2^64)]
  exact Nat.mod_eq_of_lt (by omega)

theorem next_output {linked : LinkedImage} {s out : CPU} (effect : RoundEffect linked s out)
    (valid : (outputRegion s).Valid) :
    (outputRegion out).Valid ∧ ∀ a, (outputRegion out).Contains a → (outputRegion s).Contains a := by
  have limit : (s.reg 18).toNat + remaining s ≤ 2^64 := valid
  have amount : portion s ≤ remaining s := Nat.min_le_left ..
  have left := effect.remainder
  by_cases zero : remaining out = 0
  · constructor
    · change (out.reg 18).toNat + remaining out ≤ 2^64
      have := (out.reg 18).isLt
      omega
    · intro a inside
      change (out.reg 18).toNat ≤ a.toNat ∧ a.toNat < (out.reg 18).toNat + remaining out at inside
      omega
  · have next := after_cursor effect valid (by omega)
    constructor
    · change (out.reg 18).toNat + remaining out ≤ 2^64
      omega
    · intro a inside
      change (out.reg 18).toNat ≤ a.toNat ∧ a.toNat < (out.reg 18).toNat + remaining out at inside
      change (s.reg 18).toNat ≤ a.toNat ∧ a.toNat < (s.reg 18).toNat + remaining s
      omega

theorem BlockRegions.advance {linked : LinkedImage} {s out : CPU}
    (regions : BlockRegions s) (effect : RoundEffect linked s out) : BlockRegions out := by
  obtain ⟨fits,inside⟩ := next_output effect regions.output
  refine ⟨fits,?_,?_,?_,?_⟩
  · rw [block_state_region effect]
    exact regions.state
  · rw [block_state_region effect]
    exact fun a h => regions.outputState a ⟨inside a h.1,h.2⟩
  · rw [block_stack_region effect]
    exact fun a h => regions.outputStack a ⟨inside a h.1,h.2⟩
  · rw [block_state_region effect,block_stack_region effect]
    exact regions.stateStack

theorem next_output_separate {linked : LinkedImage} {s out : CPU} (effect : RoundEffect linked s out)
    (valid : (outputRegion s).Valid) (i : Nat) (inside : i < portion s) :
    ¬ (outputRegion out).Contains (s.reg 18 + BitVec.ofNat 64 i) := by
  intro h
  change (out.reg 18).toNat ≤ (s.reg 18 + BitVec.ofNat 64 i).toNat ∧
    (s.reg 18 + BitVec.ofNat 64 i).toNat < (out.reg 18).toNat + remaining out at h
  have limit : (s.reg 18).toNat + remaining s ≤ 2^64 := valid
  have amount : portion s ≤ remaining s := Nat.min_le_left ..
  have next := after_cursor effect valid (by omega)
  rw [next,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : (s.reg 18).toNat + i < 2^64)] at h
  omega

theorem counter_inside_state {s : CPU} (fit : (stateRegion s).Valid) (a : Addr)
    (p : (counterRegion s).Contains a) : (stateRegion s).Contains a := by
  have old : (s.reg 9 + 112#64).toNat + 40 ≤ 2^64 := fit
  have atCounter : (s.reg 9 + 144#64).toNat = (s.reg 9 + 112#64).toNat + 32 := by
    rw [show s.reg 9 + 144#64 = (s.reg 9 + 112#64) + 32#64 by rw [BitVec.add_assoc]; rfl,
      BitVec.toNat_add]
    change ((s.reg 9 + 112#64).toNat + 32) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  change (s.reg 9 + 144#64).toNat ≤ a.toNat ∧ a.toNat < (s.reg 9 + 144#64).toNat + 8 at p
  change (s.reg 9 + 112#64).toNat ≤ a.toNat ∧ a.toNat < (s.reg 9 + 112#64).toNat + 40
  rw [atCounter] at p
  omega

end Discv5.Random.RISCV64
