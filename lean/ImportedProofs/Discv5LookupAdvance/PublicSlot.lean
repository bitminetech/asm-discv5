import ImportedProofs.Discv5LookupAdvance.Output

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open RequestStart (vacant)

theorem Free.head {l : Layout} {m : Memory} {xs : List (Fin 32)}
    (h : Free l m xs) : vacant l m = xs.head?.map Fin.val := by
  cases eq : vacant l m with
  | none =>
    rw [h.full.mp eq]
    rfl
  | some j =>
    obtain ⟨lo,_⟩ := RequestStart.first_free eq
    cases xs with
    | nil =>
      have empty := h.full.mpr rfl
      rw [eq] at empty
      contradiction
    | cons k tail =>
      have same := h.first (j := ⟨j,lo⟩) eq
      rw [← same]
      rfl

end Discv5.LookupAdvance
