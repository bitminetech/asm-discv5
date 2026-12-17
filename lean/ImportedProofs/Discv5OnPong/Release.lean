import ImportedProofs.Discv5OnPong.RefreshView
import ImportedProofs.Discv5RequestStart.Releases

namespace Discv5.OnPong
open RequestDispatch
open SendMessage (Layout Word)
open Arm64 (Memory)
open LookupAdvance (Unchanged)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

theorem take_suffix {S E : Type} {step : Op → S → E → S → Prop}
    {xs ys : List Op} {s t : S} {es : List E}
    (run : Chain step (xs ++ ys) s es t) : ∃ u fs, Chain step ys u fs t := by
  induction xs generalizing s es with
  | nil => exact ⟨s,es,run⟩
  | cons x xs ih =>
    cases run with
    | cons _ rest => exact ih rest

def EndsWithRequest (ops : List Op) := ∃ xs, ops = xs ++ [.request,.body .leave]

theorem EndsWithRequest.cons {ops : List Op} (op : Op) (h : EndsWithRequest ops) :
    EndsWithRequest (op :: ops) := by
  obtain ⟨xs,rfl⟩ := h
  exact ⟨op :: xs,rfl⟩

theorem final_ops {i : Input} (d : SendMessage.Input) (selected : Selected i)
    {k : Nat} (update : refresh i (sequenceOf i) (indexOf i) = some k) :
    EndsWithRequest (route i d) := by
  obtain ⟨full,seq,hit⟩ := accepted_match selected
  have existsPeer : found i (indexOf i) ≠ none := by
    intro miss
    change (found i (indexOf i)).bind _ = some k at update
    rw [miss] at update
    contradiction
  have newer : (i.stored (peerOf i)).toNat < (sequenceOf i).toNat := by
    rw [refresh_if existsPeer] at update
    split at update
    · assumption
    · contradiction
  have ret : EndsWithRequest (retireOps i d) := by
    rw [retireOps,findOps,findTestOps,if_pos existsPeer,compareOps,if_pos newer]
    exact ⟨[.retire,.find,.body .findTest,.body .compare],rfl⟩
  have ip : EndsWithRequest (ipTestOps i d) := by
    simp only [ipTestOps,ipKindOps,fourOps,sixteenOps,portFieldOps,portItemOps,portTestOps,
      portBoundOps,reserveOps,roomOps,writePortOps,versionOps,payloadOps,copyIPOps,copyIdOps]
    repeat' first | exact ret | apply EndsWithRequest.cons | split
  rw [route,idSizeOps,if_pos full,seqFieldOps,seqItemOps,seqTestOps,
    if_pos (by rw [seq]; simp),saveSeqOps,loadIdOps,identifyOps,matchTestOps,
    if_pos (by rw [hit]; simp),saveRequestOps,ipFieldOps]
  repeat' first | exact ip | apply EndsWithRequest.cons

theorem last_request {S E : Type} {step : Op → S → E → S → Prop}
    {s t : S} {es : List E} {i : Input} {d : SendMessage.Input} {k : Nat}
    (selected : Selected i) (update : refresh i (sequenceOf i) (indexOf i) = some k)
    (run : Chain step (route i d) s es t) :
    ∃ u v x y, step .request u x v ∧ step (.body .leave) v y t := by
  obtain ⟨xs,eq⟩ := final_ops d selected update
  rw [eq] at run
  obtain ⟨_,_,tail⟩ := take_suffix run
  cases tail with
  | cons one rest =>
    cases rest with
    | cons two done =>
      cases done
      exact ⟨_,_,_,_,one,two⟩

def Releases (l : Layout) (i : Input) (d d' : SendMessage.Input) (code : Word → Prop)
    (m m' n n' : Memory) : Prop :=
  match accept i with
  | none => Unchanged l m n ∧ Unchanged l m' n'
  | some (seq,j) =>
    match refresh i seq j with
    | none => Closed l i d j m n ∧ Closed l i d' j m' n'
    | some k => ∃ u u', Closed l i d j m u ∧ Closed l i d' j m' u' ∧
      RequestStart.Releases (sendLayout l) (borrow l code)
        (RequestStart.deliveries (sendLayout l) u (ask l k) (after i d))
        (RequestStart.deliveries (sendLayout l) u' (ask l k) (after i d')) u u' n n'

end Discv5.OnPong
