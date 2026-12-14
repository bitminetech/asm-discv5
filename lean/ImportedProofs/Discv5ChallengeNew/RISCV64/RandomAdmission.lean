import ImportedProofs.Discv5ChallengeNew.RISCV64.RandomGeometry

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)
open Discv5.Random.RISCV64
  (entered entry_registers outputRegion counterRegion wholeFrame stateRegion BlockRegions)

theorem random_state_loan {layout ordinary p linked s m current}
    (entry : Entry layout ordinary p linked s m) (root : current.reg 10 = cpuRoot s) :
    let state := stateRegion (entered linked current)
    state.Valid ∧ ∀ a, state.Contains a → (randomKey s).Contains a ∨ (counter s).Contains a := by
  dsimp only
  have key : (entered linked current).reg 9 = current.reg 10 := (entry_registers linked current).2.1
  unfold stateRegion
  rw [key, root]
  have size := entry.stateFits
  have noWrap₁ : (cpuRoot s).toNat + 112 < 2^64 := by omega
  have noWrap₂ : (cpuRoot s).toNat + 144 < 2^64 := by omega
  have keyAddress : (cpuRoot s + 112#64).toNat = (cpuRoot s).toNat + 112 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt noWrap₁
  have counterAddress : (cpuRoot s + 144#64).toNat = (cpuRoot s).toNat + 144 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt noWrap₂
  exact ⟨by change (cpuRoot s + 112#64).toNat + 40 ≤ 2^64; omega, by
    intro a inside
    change (cpuRoot s + 112#64).toNat ≤ a.toNat ∧ a.toNat < (cpuRoot s + 112#64).toNat + 40 at inside
    change ((cpuRoot s + 112#64).toNat ≤ a.toNat ∧ a.toNat < (cpuRoot s + 112#64).toNat + 32) ∨
      ((cpuRoot s + 144#64).toNat ≤ a.toNat ∧ a.toNat < (cpuRoot s + 144#64).toNat + 8)
    omega⟩

theorem random_regions {layout ordinary p linked s m current}
    (entry : Entry layout ordinary p linked s m)
    (sp : current.reg 2 = frame s) (root : current.reg 10 = cpuRoot s)
    {offset : Nat} (fit : offset + 16 ≤ 136)
    (pointer : current.reg 11 = s.reg 11 + BitVec.ofNat 64 offset)
    (count : current.reg 12 = 16#64) :
    BlockRegions (entered linked current) := by
  have ⟨stateValid, stateInside⟩ := random_state_loan entry root
  have chunk := random_chunk_is_slot (linked := linked) entry.slotFits fit pointer count
  have stack := random_stack_loan (linked := linked) entry.stackDepth sp
  have ⟨stackSlot, stackCounter, slotCounter⟩ : (wholeStack s).Disjoint (slot s) ∧
      (wholeStack s).Disjoint (counter s) ∧ (slot s).Disjoint (counter s) := by
    simpa [writeLoans, List.pairwise_cons, and_assoc] using entry.writesSeparate
  have stateRead (a : Addr) (isKey : (randomKey s).Contains a) : InLoans (readLoans linked s) a :=
    ⟨_, by simp [readLoans, dataLoans], isKey⟩
  refine ⟨?_, stateValid, ?_, ?_, ?_⟩
  · rw [random_output_loan pointer count]
    have slotValid : (s.reg 11).toNat + 136 ≤ 2^64 := entry.slotFits
    change (s.reg 11 + BitVec.ofNat 64 offset).toNat + 16 ≤ 2^64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · intro a overlap
    have atSlot := chunk a overlap.1
    rcases stateInside a overlap.2 with isKey | isCounter
    · exact entry.separated a ⟨slot s, by simp [writeLoans], atSlot⟩ (stateRead a isKey)
    · exact slotCounter a atSlot isCounter
  · intro a overlap
    exact stackSlot a (stack a overlap.2) (chunk a overlap.1)
  · intro a overlap
    have atStack := stack a overlap.2
    rcases stateInside a overlap.1 with isKey | isCounter
    · exact entry.separated a ⟨wholeStack s, by simp [writeLoans], atStack⟩ (stateRead a isKey)
    · exact stackCounter a atStack isCounter

theorem random_grant_from_caller {layout ordinary p linked s m current machine}
    {random : Discv5.Copy.RISCV64.Placement}
    (caller : Entry layout ordinary p linked s m)
    (entry : Discv5.Random.RISCV64.EntryGrant
      (restrictOwnership layout (Discv5.Random.RISCV64.callerBacking layout linked current))
      ordinary random linked current machine)
    (sp : current.reg 2 = frame s) (root : current.reg 10 = cpuRoot s)
    {offset : Nat} (fit : offset + 16 ≤ 136)
    (pointer : current.reg 11 = s.reg 11 + BitVec.ofNat 64 offset)
    (count : current.reg 12 = 16#64) :
    RandomGrant layout ordinary random linked current machine := by
  have outputIn := random_chunk_is_slot (linked := linked) caller.slotFits fit pointer count
  have width : (current.reg 12).toNat = 16 := by rw [count]; rfl
  have counterIn (i : Fin 8) : (counter s).Contains (current.reg 10 + 144#64 + BitVec.ofNat 64 i.val) := by
    rw [root]
    exact region_contains_offset (counter s) caller.counterFits i.val i.isLt
  refine ⟨⟨entry, ?_, ?_, fun _ owned => owned.2⟩⟩
  · intro i
    exact caller.observes _ ⟨counter s, List.mem_append_right _ (by simp [writeLoans]), counterIn i⟩
  · intro i inside
    have yes : (outputRegion (entered linked current)).Contains (current.reg 11 + BitVec.ofNat 64 i) := by
      have outputValid := (random_regions caller sp root fit pointer count).output
      rw [random_output_loan pointer count] at outputValid ⊢
      rw [pointer]
      exact Crypto.ARM64.Imported.caller_region_contains_offset _ outputValid i (width ▸ inside)
    exact caller.observes _ ⟨slot s, List.mem_append_right _ (by simp [writeLoans]), outputIn _ yes⟩

end Discv5.ChallengeNew.RISCV64
