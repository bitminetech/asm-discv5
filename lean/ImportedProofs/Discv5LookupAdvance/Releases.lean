import ImportedProofs.Discv5LookupAdvance.Preserve
import ImportedProofs.Discv5RequestStart.Releases
import ImportedProofs.Discv5LookupAdvance.Choices

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

def deliveries (l : Layout) (i : Input) (peers : Peers) (initial : Memory)
    (d : SendMessage.Input) (pos : Nat) (trial : Attempt) (prior : Orders) :
    List RequestStart.Emission :=
  let wire := planned l i peers initial d pos trial prior
  trial.allocated.toList.map fun j => ⟨j.val,wire,SendMessage.reference wire⟩

theorem call_order {l : Layout} {i : Input} {peers : Peers} {initial m : Memory}
    {d : SendMessage.Input} {pos : Nat} {trial : Attempt} {prior : Orders}
    (vacant : RequestStart.vacant l m = trial.allocated.map Fin.val)
    (now : Current l m (feed l i peers initial d prior)) :
    RequestStart.deliveries l m (requestArgs l i pos trial) (recipient l i peers initial d prior pos) =
      deliveries l i peers initial d pos trial prior := by
  rw [RequestStart.deliveries,vacant,planned_packet now]
  unfold deliveries
  cases trial.allocated <;> rfl

/-- Both executions traverse the public schedule. Only a request or the
    final completion can change the action buffer. Requests inherit the
    transport disclosure policy at the exact point of delivery. -/
inductive Releases (l : Layout) (i : Input) (code : Word → Prop)
    (peers peers' : Peers) (initial other : Memory) (d d' : SendMessage.Input) :
    List Op → Memory → Memory → Memory → Memory → Prop where
  | nil {s s'} : Releases l i code peers peers' initial other d d' [] s s' s s'
  | keep {xs s s' u u' t t' op}
      (localOp : (∃ part, op = .body part) ∨ (∃ pos, op = .distances pos))
      (left : KeepQueue l s u) (right : KeepQueue l s' u')
      (tail : Releases l i code peers peers' initial other d d' xs u u' t t') :
      Releases l i code peers peers' initial other d d' (op::xs) s s' t t'
  | request {xs s s' u u' v v' t t' pos trial prior}
      (left : KeepQueue l s u) (right : KeepQueue l s' u')
      (out : RequestStart.Releases l (loan l code)
        (deliveries l i peers initial d pos trial prior)
        (deliveries l i peers' other d' pos trial prior) u u' v v')
      (tail : Releases l i code peers peers' initial other d d' xs v v' t t') :
      Releases l i code peers peers' initial other d d' (.request pos trial prior::xs) s s' t t'
  | done {xs s s' u u' v v' t t'}
      (left : KeepQueue l s u) (right : KeepQueue l s' u')
      (out : Publication l i code u v) (out' : Publication l i code u' v')
      (tail : Releases l i code peers peers' initial other d d' xs v v' t t') :
      Releases l i code peers peers' initial other d d' (.done::xs) s s' t t'

end Discv5.LookupAdvance
