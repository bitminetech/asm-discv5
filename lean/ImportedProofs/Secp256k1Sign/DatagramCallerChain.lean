import ImportedProofs.Discv5RequestDispatch.Chain
import ImportedProofs.Discv5SendMessage.Operands

namespace Discv5.OnDatagram

open SendMessage (Every)
open RequestDispatch (Chain)

variable {Access State : Type}

theorem separate_ops {P : Access → Prop} {xs ys : List Access} (ok : Every P (xs ++ ys)) :
    Every P xs ∧ Every P ys := by
  induction xs with
  | nil => exact ⟨.nil,ok⟩
  | cons x xs ih =>
    cases ok with
    | cons h tail =>
      obtain ⟨left,right⟩ := ih tail
      exact ⟨.cons h left,right⟩

variable {Op E : Type} {audit step : Op → State → E → State → Prop}
  {plan ops : List Op} {es : List E} {initial s t : State}

def AtPoint (step : Op → State → E → State → Prop) (plan : List Op) (initial : State)
    (ops : List Op) (s : State) : Prop :=
  ∃ prior trace, plan = prior ++ ops ∧ Chain step prior initial trace s

theorem through_calls (path : Chain audit ops s es t)
    (here : AtPoint step plan initial ops s)
    (project : ∀ op s e t, audit op s e t → step op s e t)
    {P : Access → Prop} {localOps : E → List Access}
    (ok : Every P (es.flatMap localOps)) (byte : State → BitVec 8)
    (keep : ∀ a more x e y, AtPoint step plan initial (a :: more) x →
      audit a x e y → Every P (localOps e) → byte y = byte x) :
    byte t = byte s := by
  induction path with
  | nil => rfl
  | @cons a more x y z e tail first rest ih =>
    rw [List.flatMap_cons] at ok
    obtain ⟨one,all⟩ := separate_ops ok
    have eq := keep a more x e y here first one
    obtain ⟨prior,trace,decomp,earlier⟩ := here
    have next : AtPoint step plan initial more y :=
      ⟨prior ++ [a],trace ++ [e],by rw [List.append_assoc,decomp]; rfl,
        earlier.append (.cons (project _ _ _ _ first) (.nil y))⟩
    exact (ih next all).trans eq

end Discv5.OnDatagram
