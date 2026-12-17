import ImportedProofs.Discv5NodesPack.Releases
import ImportedProofs.Discv5OnFindNode.Space

namespace Discv5.OnFindNode
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

theorem take_suffix {S E : Type} {step : Op → S → E → S → Prop}
    {xs ys : List Op} {s t : S} {es : List E}
    (run : Chain step (xs ++ ys) s es t) : ∃ u fs, Chain step ys u fs t := by
  induction xs generalizing s es with
  | nil => exact ⟨s,es,run⟩
  | cons x xs ih =>
    cases run with
    | cons _ rest => exact ih rest

theorem last_send {S E : Type} {step : Op → S → E → S → Prop}
    {s t : S} {es : List E} {i : Input} {ys : List Selector}
    (ok : selected i = some ys) (run : Chain step (route i) s es t) :
    ∃ u v x y, step .send u x v ∧ step (.body .leave) v y t := by
  have head : ∃ xs, route i = xs ++ [.send,.body .leave] := by
    rw [selected_eq] at ok
    cases hit : accepted i.query with
    | none => simp [hit] at ok
    | some ds =>
      refine ⟨[.body .enter,.field] ++ fieldOps i.query ++ [.body .beginSelect] ++
        processOps i 0 [] ds ++ [.measure],?_⟩
      simp [route,replyOps,hit,List.append_assoc]
  obtain ⟨xs,eq⟩ := head
  rw [eq] at run
  obtain ⟨_,_,tail⟩ := take_suffix run
  cases tail with
  | cons one rest =>
    cases rest with
    | cons two done =>
      cases done
      exact ⟨_,_,_,_,one,two⟩

def Releases (l : Layout) (i : Input) (d d' : SendMessage.Input) (m m' n n' : Memory) :=
  match selected i with
  | none => Preserved l m n ∧ Preserved l m' n'
  | some _ => ∃ before before', Preserved l m before ∧ Preserved l m' before' ∧
    NodesPack.Releases l (dispatch l i d) (dispatch l i d') before before' n n'

end Discv5.OnFindNode
