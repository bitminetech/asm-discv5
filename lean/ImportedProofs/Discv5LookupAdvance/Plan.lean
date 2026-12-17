import ImportedProofs.Discv5LookupAdvance.Timeline

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

inductive Local where
  | enter
  | index
  | count (pos : Nat) (hit : Bool)
  | restart
  | inspect (pos : Nat) (fresh : Bool)
  | prepare
  | result (pos : Nat) (success : Bool)
  | defer
  | advance
  | finish
  | clear
  | leave

inductive Op where
  | body (part : Local)
  | distances (pos : Nat)
  | request (pos : Nat) (trial : Attempt) (prior : List (Nat × Attempt))
  | done

def countOps (pos : Nat) : List Candidate → List Op
  | [] => [.body .restart]
  | c :: cs => .body (.count pos (asked c)) :: countOps (pos+1) cs

def queryOps (i : Input) (pos pending : Nat) (free : List (Fin 32)) (prior : List (Nat × Attempt)) : List Candidate → List Op
  | [] => []
  | c :: cs =>
    let check := Op.body (.inspect pos (eligible c))
    let step := Op.body .advance
    if eligible c then
      if pending < 3 then
        check :: .distances pos :: .body .prepare :: .request pos (attempt i c free.head?) prior ::
          .body (.result pos (!free.isEmpty)) :: step ::
          queryOps i (pos+1) (if free.isEmpty then pending else pending+1) free.tail
            (prior ++ [(pos,attempt i c free.head?)]) cs
      else check :: .body .defer :: step :: queryOps i (pos+1) pending free prior cs
    else check :: step :: queryOps i (pos+1) pending free prior cs

def route (i : Input) : List Op :=
  if i.active = 0 then [.body .enter,.body .leave]
  else [.body .enter,.body .index] ++ countOps 0 i.candidates ++
    queryOps i 0 i.pending i.free [] i.candidates ++
    (if i.pending = 0 ∧ i.fresh = [] then [.body .finish,.body .clear,.done] else [.body .finish]) ++ [.body .leave]

def requestOf : Op → Option Attempt
  | .request _ t _ => some t
  | _ => none

theorem count_order (pos : Nat) (cs : List Candidate) :
    (countOps pos cs).filterMap requestOf = [] ∧ (countOps pos cs).length = cs.length + 1 := by
  induction cs generalizing pos with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨calls,len⟩ := ih (pos+1)
    simp [countOps,requestOf,calls,len]

theorem query_order (i : Input) (pos pending : Nat) (free : List (Fin 32)) (prior : List (Nat × Attempt)) (cs : List Candidate) :
    (queryOps i pos pending free prior cs).filterMap requestOf = visit i pending free cs := by
  induction cs generalizing pos pending free prior with
  | nil => rfl
  | cons c cs ih =>
    cases fresh : eligible c <;> by_cases room : pending < 3 <;>
      simp [queryOps,fresh,room,requestOf,visit,ih]

theorem query_bound (i : Input) (pos pending : Nat) (free : List (Fin 32)) (prior : List (Nat × Attempt)) (cs : List Candidate) :
    (queryOps i pos pending free prior cs).length ≤ 6*cs.length := by
  induction cs generalizing pos pending free prior with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    have steady := ih (pos+1) pending free prior
    have next := ih (pos+1) (if free.isEmpty then pending else pending+1) free.tail
      (prior ++ [(pos,attempt i c free.head?)])
    rw [queryOps,List.length_cons]
    split
    · split <;> simp only [List.length_cons] <;> omega
    · simp only [List.length_cons]
      omega

theorem route_bound (i : Input) (valid : i.Valid) : (route i).length ≤ 119 := by
  have h := valid.1
  have tally := (count_order 0 i.candidates).2
  have queries := query_bound i 0 i.pending i.free [] i.candidates
  unfold route
  split
  · decide
  · split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;> omega

theorem route_order (i : Input) :
    (route i).filterMap requestOf = if i.active = 0 then [] else attempts i := by
  unfold route
  split
  · rfl
  · split <;> simp [List.filterMap_append,requestOf,(count_order 0 i.candidates).1,
      query_order,visit_exact]

end Discv5.LookupAdvance
