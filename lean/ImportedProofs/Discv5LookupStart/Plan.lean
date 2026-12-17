import Proofs.Discv5LookupStartSeed
import ImportedProofs.Discv5RequestDispatch.Chain

namespace Discv5.LookupStart
open RequestDispatch

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

inductive Local where
  | enter
  | inspect (pos : Nat)
  | advance
  | full
  | activate (slot : Fin 4)
  | member (pos : Nat)
  | step
  | leave

inductive Op where
  | body (part : Local)
  | done
  | clear (slot : Fin 4)
  | copy (slot : Fin 4)
  | insert (slot : Fin 4) (pos : Nat)
  | advance (slot : Fin 4)

def passed (n : Nat) : List Op :=
  (List.range n).flatMap fun pos => [.body (.inspect pos),.body .advance]

def visit (i : Input) (slot : Fin 4) (pos : Nat) : List Op :=
  [.body (.member pos)] ++ (if (i.nodes pos).marker = 1 then [.insert slot pos] else []) ++
    [.body .step]

def members (i : Input) (slot : Fin 4) (n : Nat) : List Op :=
  (List.range n).flatMap (visit i slot)

def route (i : Input) : List Op :=
  .body .enter :: (match vacant i with
    | none => passed 4 ++ [.done,.body .full,.body .leave]
    | some slot => passed slot.val ++
        [.body (.inspect slot.val),.clear slot,.copy slot,.body (.activate slot)] ++
        members i slot NodeFind.slotCount ++ [.advance slot,.body .leave])

def inserted : Op → Option Nat
  | .insert _ pos => some pos
  | _ => none

theorem passed_info (n : Nat) :
    (passed n).filterMap inserted = [] ∧ (passed n).length = 2*n := by
  induction n with
  | zero => simp [passed]
  | succ n ih =>
    rw [show passed (n+1) = passed n ++ [.body (.inspect n),.body .advance] by
      simp [passed,List.range_succ]]
    simp [inserted,ih,Nat.mul_succ]

theorem members_next (i : Input) (slot : Fin 4) (n : Nat) :
    members i slot (n+1) = members i slot n ++ visit i slot n := by
  simp [members,List.range_succ]

theorem member_info (i : Input) (slot : Fin 4) (n : Nat) :
    (members i slot n).filterMap inserted =
      (List.range n).filter (fun k => (i.nodes k).marker == 1) ∧
    (members i slot n).length ≤ 3*n := by
  induction n with
  | zero => simp [members]
  | succ n ih =>
    rw [members_next,List.range_succ,List.filter_append,List.filterMap_append,
      ih.1,List.length_append]
    have bound := ih.2
    by_cases hit : (i.nodes n).marker = 1#8 <;>
      simp [visit,hit,inserted] <;> omega

theorem visit_order (i : Input) :
    (route i).filterMap inserted =
      if (vacant i).isSome then
        (List.range NodeFind.slotCount).filter (fun k => (i.nodes k).marker == 1)
      else [] := by
  unfold route
  cases vacant i with
  | none => simp [inserted,(passed_info 4).1]
  | some k => simp [inserted,(passed_info k.val).1,(member_info i k NodeFind.slotCount).1]

theorem route_bound (i : Input) : (route i).length ≤ 1339 := by
  unfold route
  cases vacant i with
  | none => simp [(passed_info 4).2]
  | some k =>
    have bound := (member_info i k NodeFind.slotCount).2
    change _ ≤ 3*442 at bound
    simp only [List.length_cons,List.length_append,List.length_nil,(passed_info k.val).2]
    omega

theorem vacant_first {i : Input} {slot : Fin 4} (hit : vacant i = some slot) :
    i.active slot = 0 ∧ ∀ j : Fin 4, j.val < slot.val → i.active j ≠ 0 := by
  have cover (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 :=
    (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide +kernel) j
  simp only [vacant,List.find?_cons,List.find?_nil] at hit
  repeat' first | split at hit | contradiction
  all_goals
    obtain rfl := Option.some.inj hit
    simp only [beq_iff_eq,beq_eq_false_iff_ne] at *
    refine ⟨by assumption,?_⟩
    intro j hj
    rcases cover j with rfl|rfl|rfl|rfl <;> first | assumption | contradiction | simp at hj

end Discv5.LookupStart
