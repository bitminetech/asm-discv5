import Proofs.Discv5MsgFieldX86_64Run

namespace Discv5.Model.MsgField.X86_64

open X86 Discv5.Baseline Discv5.Reference.MsgField

theorem noReads_empty (base : Address) (sites : List (Fin 16)) :
    (noReads base sites).filterMap Prod.snd = [] := by
  induction sites with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem loopTrace_bound (base table stack : Address) (i k : Nat) (spans : List Nat) :
    (loopTrace base table stack i spans k).length ≤ 10 * spans.length + 8 := by
  induction spans generalizing i k with
  | nil => simp [loopTrace, noReads]
  | cons width tail ih =>
    cases k with
    | zero => simp [loopTrace, noReads]
    | succ k =>
      have rest := ih (i+width) k
      simp only [loopTrace, noReads, List.length_map, List.length_append, List.length_cons, List.length_nil]
      omega

theorem loopTrace_reads (base table stack : Address) (spans : List Nat) (i k total : Nat)
    (endIndex : i + spans.sum = total) (positive : ∀ w ∈ spans, 0 < w)
    (read : DataRead) (found : read ∈ (loopTrace base table stack i spans k).filterMap Prod.snd) :
    read = .returnWord stack ∨ ∃ j < total, read = .input (recordAddress table j + 24#64) 8 := by
  induction spans generalizing i k with
  | nil =>
    left
    simpa [loopTrace, List.filterMap_append, noReads_empty, List.filterMap_cons] using found
  | cons width tail ih =>
    cases k with
    | zero =>
      left
      simpa [loopTrace, List.filterMap_append, noReads_empty, List.filterMap_cons] using found
    | succ k =>
      simp only [loopTrace, List.filterMap_append, noReads_empty, List.nil_append,
        List.append_nil, List.filterMap_cons, List.filterMap_nil, List.cons_append] at found
      have sum : i + width + tail.sum = total := by simpa [Nat.add_assoc] using endIndex
      rcases List.mem_cons.mp found with immediate | rest
      · have first := positive width List.mem_cons_self
        exact .inr ⟨i, by omega, immediate⟩
      · exact ih (i+width) k sum (fun w mem => positive w (List.mem_cons_of_mem _ mem)) rest

end Discv5.Model.MsgField.X86_64
