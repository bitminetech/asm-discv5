import ImportedProofs.Discv5LookupAdvance.Transition

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

/-- The head slot is charged only on allocation. If there is no slot,
    attempts continue with the same empty table. -/
def issue (i : Input) (free : List (Fin 32)) : List Candidate → List Attempt
  | [] => []
  | c :: cs => attempt i c free.head? :: issue i free.tail cs

theorem zip_issue (i : Input) (free : List (Fin 32)) (cs : List Candidate) (index : Nat)
    (atIndex : ∀ j : Nat, free[j]? = i.free[index+j]?) :
    (cs.zipIdx index).map (fun (c,j) => attempt i c i.free[j]?) = issue i free cs := by
  induction cs generalizing index free with
  | nil => rfl
  | cons c cs ih =>
    rw [List.zipIdx_cons,List.map_cons,issue]
    have head : free.head? = i.free[index]? := by
      have eq : free.head? = free[0]? := by cases free <;> rfl
      simpa only [eq,Nat.add_zero] using atIndex 0
    rw [head,ih]
    intro j
    rw [List.getElem?_tail,atIndex]
    congr 1
    omega

def visit (i : Input) (pending : Nat) (free : List (Fin 32)) : List Candidate → List Attempt
  | [] => []
  | c :: cs =>
    if eligible c && pending < 3 then
      attempt i c free.head? :: visit i (if free.isEmpty then pending else pending+1) free.tail cs
    else visit i pending free cs

theorem visit_order (i : Input) (pending : Nat) (free : List (Fin 32)) (cs : List Candidate) :
    visit i pending free cs =
      issue i free (scan pending free.length (cs.filter eligible)).tried := by
  induction cs generalizing pending free with
  | nil => rfl
  | cons c cs ih =>
    cases newCandidate : eligible c with
    | false => simp [visit,newCandidate,ih]
    | true =>
      by_cases room : pending < 3
      · cases free <;> simp [visit,newCandidate,room,ih,scan,issue]
      · simp [visit,newCandidate,room,ih,scan]

theorem visit_exact (i : Input) :
    visit i i.pending i.free i.candidates = attempts i := by
  rw [visit_order,(scan_order _ _ _).1,attempts]
  exact (zip_issue i i.free _ 0 (fun j => by simp)).symm

theorem allocations (i : Input) (free : List (Fin 32)) (cs : List Candidate) :
    (issue i free cs).filterMap Attempt.allocated = free.take cs.length := by
  induction cs generalizing free with
  | nil => simp [issue]
  | cons c cs ih =>
    cases free <;> simp [issue,attempt,ih]

theorem allocation_order (i : Input) :
    (attempts i).filterMap Attempt.allocated =
      i.free.take (min i.fresh.length (3 - i.pending)) := by
  rw [← visit_exact,visit_order,(scan_order _ _ _).1,allocations]
  change i.free.take (trials i.pending i.free.length i.fresh).length = _
  unfold trials
  split
  · have cap (n : Nat) : i.free.take n = i.free.take (min n i.free.length) := by
      simpa only [List.take_take,List.take_length] using
        (List.take_take (l := i.free) (i := n) (j := i.free.length))
    exact (cap _).trans ((congrArg (fun n => i.free.take n) (by omega)).trans (cap _).symm)
  · rw [List.length_take,Nat.min_comm]

theorem attempt_bound (i : Input) (valid : i.Valid) : (attempts i).length ≤ 16 := by
  rw [attempts,List.length_map,List.length_zipIdx]
  have trialsBound := (limits i.pending i.free.length i.fresh).2.2
  rw [(scan_order _ _ _).1] at trialsBound
  exact Nat.le_trans trialsBound (Nat.le_trans (List.length_filter_le _ _) valid.1)

end Discv5.LookupAdvance
