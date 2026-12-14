import ImportedProofs.Discv5ChallengeNew.RISCV64.FindStage

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}

open Discv5.NodeFind (slotCount slotSize)

theorem sequence_loan (entry : Entry layout ordinary p linked s initial)
    {i j : Nat} (index : i < slotCount) (inside : j < 8) :
    InLoans (readLoans linked s) (cpuNode s i + 112#64 + BitVec.ofNat 64 j) := by
  have fit : i * slotSize + (112 + j) < slotCount * slotSize := by
    unfold slotCount slotSize at *
    omega
  have h := loanAt (r := nodeTable s) (spans := readLoans linked s) (by simp [readLoans, dataLoans])
    (entry.inputFits _ (by simp [dataLoans])) (i := i * slotSize + (112 + j)) fit
  simpa only [nodeTable, cpuNode, slotAddress, BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 112 = 112#64 from rfl] using h

theorem node_geometry (entry : Entry layout ordinary p linked s initial)
    (align : (cpuRoot s).toNat % 8 = 0) {i : Nat} (index : i < slotCount) :
    cpuNode s i ≠ 0#64 ∧ (cpuNode s i + 112#64).toNat % 8 = 0 := by
  have bounds := entry.stateFits
  unfold slotCount slotSize at bounds
  unfold slotCount at index
  have table : (cpuTable s).toNat = (cpuRoot s).toNat + 2096 := by
    rw [cpuTable, BitVec.toNat_add, show (2096#64).toNat = 2096 from rfl, Nat.mod_eq_of_lt (by omega)]
  have address : (cpuNode s i).toNat = (cpuTable s).toNat + i * 448 := by
    rw [cpuNode, slotAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold slotSize
    rw [Nat.mod_eq_of_lt (show i * 448 < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro zero
    rw [zero, show (0#64).toNat = 0 from rfl] at address
    omega
  · rw [BitVec.toNat_add, show (112#64).toNat = 112 from rfl,
      Nat.mod_eq_of_lt (show (cpuNode s i).toNat + 112 < 2^64 by omega)]
    omega

theorem sequence_path (entry : Entry layout ordinary p linked s initial)
    (align : (cpuRoot s).toNat % 8 = 0) (resources : StageResources linked s current)
    (pc : current.pc = wrappedAddress linked + 172#64)
    (result : current.reg 10 = ((selected s).map (cpuNode s)).getD 0#64) :
    LocalPath (wrappedAddress linked) current (lookupCode current) (lookupAccess current) (lookupOut current) ∧
    (lookupOut current).reg 10 = knownSequence (cpuInput s) ∧
    (lookupOut current).pc = wrappedAddress linked + 176#64 ∧
    StageResources linked s (lookupOut current) := by
  have geometry := code_geometry linked
  refine ⟨lookup_path geometry.1 geometry.2 pc (resources.loaded entry) (resources.exec entry) ?_,
    selection_readback result (fun _ index => (node_geometry entry align index).1) ?_, ?_, ?_⟩
  · intro nonzero
    cases chosen : selected s with
    | none =>
      rw [chosen] at result
      exact False.elim (nonzero result)
    | some i =>
      rw [chosen] at result
      change current.reg 10 = cpuNode s i at result
      rw [result]
      have index := selected_bound s chosen
      apply original_access entry resources _ _ (node_geometry entry align index).2
      intro j hj
      obtain ⟨r, hit, loan⟩ := sequence_loan entry index (j := j) hj
      exact ⟨r, List.mem_append_left _ hit, loan⟩
  · intro i index
    apply Discv5.Reseed.RISCV64.read64_of_bytes
    intro j
    exact resources.readOnly _ (sequence_loan entry index j.isLt)
  · rw [(lookup_effect current).1, pc]
    cases linked <;> rfl
  · have mem := (lookup_effect current).2.2
    refine ⟨?_, ?_, ?_⟩
    · intro a
      rw [mem]
      exact resources.permits a
    · rw [mem]
      exact resources.eager
    · rw [mem]
      exact resources.readOnly

end Discv5.ChallengeNew.RISCV64
