import ImportedProofs.Discv5RequestStart.Result

namespace Discv5.RequestStart
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

structure Emission where
  index : Nat
  input : Input
  result : SendMessage.Result

def emission (l : Layout) (m : Memory) (a : Args) (i : Input) : Op → Option Emission
  | .send j => some ⟨j.val,packet l a i m,SendMessage.reference (packet l a i m)⟩
  | _ => none

def deliveries (l : Layout) (m : Memory) (a : Args) (i : Input) : List Emission :=
  match vacant l m with
  | none => []
  | some p => [⟨p,packet l a i m,SendMessage.reference (packet l a i m)⟩]

theorem script_order (l : Layout) (m : Memory) (a : Args) (i : Input) :
    (script l m).filterMap (emission l m a i) = deliveries l m a i := by
  have quiet (n : Nat) : (skipped n).filterMap (emission l m a i) = [] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold skipped at *
      rw [List.range_succ,List.flatMap_append,List.filterMap_append,ih]
      rfl
  unfold script deliveries
  cases eq : vacant l m with
  | none =>
    rw [List.filterMap_cons,List.filterMap_append,quiet]
    rfl
  | some p =>
    dsimp only
    rw [dif_pos (first_free eq).1,List.filterMap_cons,List.filterMap_append,quiet]
    rfl

theorem sent_results (l : Layout) (m : Memory) (a : Args) (i : Input) :
    (deliveries l m a i).map Emission.result = (reference l a i m).sent.toList := by
  unfold deliveries reference
  cases vacant l m <;> rfl

/-- Each observable send is accounted for at its original position.
    All intervening steps preserve the entire action queue. -/
inductive Releases (l : Layout) (code : Word → Prop) : List Emission → List Emission →
    Memory → Memory → Memory → Memory → Prop where
  | done {s s'} : Releases l code [] [] s s' s s'
  | keep {xs ys s s' u u' t t'}
      (left : SameBytes s u l.actions) (right : SameBytes s' u' l.actions)
      (tail : Releases l code xs ys u u' t t') : Releases l code xs ys s s' t t'
  | send {xs ys s s' u u' t t' i i'} (j : Fin 32)
      (left : Sent (selectSlot l j) i code s u) (right : Sent (selectSlot l j) i' code s' u')
      (allowed : SendMessage.Disclosure (selectSlot l j) i i' u u')
      (tail : Releases l code xs ys u u' t t') :
      Releases l code (⟨j.val,i,SendMessage.reference i⟩::xs)
        (⟨j.val,i',SendMessage.reference i'⟩::ys) s s' t t'

end Discv5.RequestStart
