import Proofs.Discv5MsgFieldRISCV64Run

namespace Discv5.Model.MsgField.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Reference.MsgField

theorem noReads_empty (base : Address) (sites : List (Fin 19)) :
    (noReads base sites).filterMap Observation.data = [] := by
  induction sites with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem loopTrace_bound (base table : Address) (i k : Nat) (spans : List Nat) :
    (loopTrace base table i spans k).length ≤ 8 * spans.length + 6 := by
  induction spans generalizing i k with
  | nil => simp [loopTrace, noReads]
  | cons width tail ih =>
    cases k with
    | zero => simp [loopTrace, noReads]
    | succ k =>
      have rest := ih (i+width) k
      simp only [loopTrace, noReads, List.length_map, List.length_append, List.length_cons, List.length_nil]
      omega

theorem loopTrace_reads (base table : Address) (spans : List Nat) (i k total : Nat)
    (endIndex : i + spans.sum = total) (positive : ∀ w ∈ spans, 0 < w)
    (read : Address × Nat) (found : read ∈ (loopTrace base table i spans k).filterMap Observation.data) :
    ∃ j < total, read = (recordAddress table j + 24#64, 8) := by
  induction spans generalizing i k with
  | nil => simp [loopTrace, noReads_empty] at found
  | cons width tail ih =>
    cases k with
    | zero => simp [loopTrace, noReads_empty] at found
    | succ k =>
      simp only [loopTrace, List.filterMap_append, noReads_empty, List.nil_append,
        List.append_nil, List.filterMap_cons, observationAt, List.filterMap_nil, List.cons_append] at found
      have sum : i + width + tail.sum = total := by simpa [Nat.add_assoc] using endIndex
      rcases List.mem_cons.mp found with immediate | rest
      · have first := positive width List.mem_cons_self
        exact ⟨i, by omega, immediate⟩
      · exact ih (i+width) k sum (fun w mem => positive w (List.mem_cons_of_mem _ mem)) rest

end Discv5.Model.MsgField.RISCV64
