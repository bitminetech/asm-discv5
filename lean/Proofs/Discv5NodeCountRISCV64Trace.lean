import Proofs.Discv5NodeCountRISCV64Run

namespace Discv5.Model.NodeCount.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Reference.NodeCount
open Discv5.LoadBE.RISCV64 (Machine Site)

def TableRead (table : Address) (read : Address × Nat) : Prop :=
  ∃ i < slots, read = (slotAddress table i + 104#64, 1) ∨
    read = (slotAddress table i + 105#64, 1) ∨ read = (slotAddress table i + 120#64, 8)

theorem scanSlots_congr {a b : Nat → Slot} {bucket kind : Address} {n : Nat}
    (same : ∀ i < n, a i = b i) :
    scanSlots a bucket kind n = scanSlots b bucket kind n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prior := ih (fun i inside => same i (by omega))
    rw [prefix_succ, prefix_succ, prior]
    unfold update
    dsimp only
    rw [same n (by omega)]
    cases older : (scanSlots b bucket kind n).oldest with
    | none => rfl
    | some old =>
      dsimp only
      rw [same old (Nat.lt_trans (oldest_index older) (by omega))]

theorem roundTrace_congr {base table bucket kind : Address} {a b : Nat → Slot} {i : Nat}
    (inside : i < slots) (same : ∀ j < slots, a j = b j) :
    roundTrace base table a bucket kind i = roundTrace base table b bucket kind i := by
  have prior := scanSlots_congr (bucket := bucket) (kind := kind) (n := i)
    (fun j within => same j (by omega))
  unfold roundTrace scanBodyTrace
  dsimp only
  rw [prior, same i inside]
  cases older : (scanSlots b bucket kind i).oldest with
  | none => rfl
  | some old =>
    dsimp only
    rw [same old (Nat.lt_trans (oldest_index older) inside)]

theorem scanTrace_congr {base table bucket kind : Address} {a b : Nat → Slot}
    (i fuel : Nat) (bound : i + fuel ≤ slots) (same : ∀ j < slots, a j = b j) :
    scanTrace base table a bucket kind i fuel = scanTrace base table b bucket kind i fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [scanTrace]
    rw [roundTrace_congr (by omega) same, ih (i + 1) (by omega)]

theorem roundTrace_bound (base table : Address) (data : Nat → Slot)
    (bucket kind : Address) (i : Nat) :
    (roundTrace base table data bucket kind i).length ≤ 16 := by
  unfold roundTrace scanBodyTrace
  dsimp only
  by_cases free : (data i).marker = 0#8
  · cases (scanSlots data bucket kind i).free <;> simp [free, noReads]
  · by_cases label : (data i).marker.zeroExtend 64 = kind
    · by_cases target : (data i).bucket.zeroExtend 64 = bucket
      · cases (scanSlots data bucket kind i).oldest with
        | none => simp [free, label, target, noReads]
        | some old =>
          cases choose : (data i).added.ult (data old).added <;>
            simp [free, label, target, noReads, choose]
      · simp [free, label, target, noReads]
    · simp [free, label, noReads]

theorem scanTrace_bound (base table : Address) (data : Nat → Slot)
    (bucket kind : Address) (i fuel : Nat) :
    (scanTrace base table data bucket kind i fuel).length ≤ fuel * 16 := by
  induction fuel generalizing i with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [scanTrace, List.length_append]
    have perRound := roundTrace_bound base table data bucket kind i
    have suffix := ih (i + 1)
    omega

theorem noReads_empty (base : Address) (sites : List (Fin 28)) :
    (noReads base sites).filterMap Observation.data = [] := by
  induction sites with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem roundTrace_reads (base table : Address) (data : Nat → Slot) (bucket kind : Address)
    (i : Nat) (inside : i < slots) (read : Address × Nat)
    (found : read ∈ (roundTrace base table data bucket kind i).filterMap Observation.data) :
    TableRead table read := by
  unfold roundTrace scanBodyTrace at found
  dsimp only at found
  by_cases free : (data i).marker = 0#8
  · have marker : read = (slotAddress table i + 104#64, 1) := by
      simpa [free, List.filterMap_append, noReads_empty, List.filterMap_cons, observationAt] using found
    exact ⟨i, inside, .inl marker⟩
  · by_cases label : (data i).marker.zeroExtend 64 = kind
    · by_cases target : (data i).bucket.zeroExtend 64 = bucket
      · cases prior : (scanSlots data bucket kind i).oldest with
        | none =>
          have casesRead : read = (slotAddress table i + 104#64, 1) ∨
              read = (slotAddress table i + 105#64, 1) := by
            simpa [free, label, target, prior, List.filterMap_append, noReads_empty,
              List.filterMap_cons, observationAt] using found
          exact ⟨i, inside, casesRead.imp_right Or.inl⟩
        | some old =>
          have casesRead : read = (slotAddress table i + 104#64, 1) ∨
              read = (slotAddress table i + 105#64, 1) ∨
              read = (slotAddress table i + 120#64, 8) ∨
              read = (slotAddress table old + 120#64, 8) := by
            simpa [free, label, target, prior, List.filterMap_append, noReads_empty,
              List.filterMap_cons, observationAt] using found
          rcases casesRead with marker | label | age | older
          · exact ⟨i, inside, .inl marker⟩
          · exact ⟨i, inside, .inr (.inl label)⟩
          · exact ⟨i, inside, .inr (.inr age)⟩
          · exact ⟨old, Nat.lt_trans (oldest_index prior) inside, .inr (.inr older)⟩
      · have casesRead : read = (slotAddress table i + 104#64, 1) ∨
            read = (slotAddress table i + 105#64, 1) := by
          simpa [free, label, target, List.filterMap_append, noReads_empty,
            List.filterMap_cons, observationAt] using found
        exact ⟨i, inside, casesRead.imp_right Or.inl⟩
    · have marker : read = (slotAddress table i + 104#64, 1) := by
        simpa [free, label, List.filterMap_append, noReads_empty, List.filterMap_cons, observationAt]
          using found
      exact ⟨i, inside, .inl marker⟩

theorem scanTrace_reads (base table : Address) (data : Nat → Slot) (bucket kind : Address)
    (i fuel : Nat) (bound : i + fuel ≤ slots) (read : Address × Nat)
    (found : read ∈ (scanTrace base table data bucket kind i fuel).filterMap Observation.data) :
    TableRead table read := by
  induction fuel generalizing i with
  | zero => simp [scanTrace] at found
  | succ n ih =>
    simp only [scanTrace, List.filterMap_append, List.mem_append] at found
    rcases found with present | later
    · exact roundTrace_reads base table data bucket kind i (by omega) read present
    · exact ih (i + 1) (by omega) later

end Discv5.Model.NodeCount.RISCV64
