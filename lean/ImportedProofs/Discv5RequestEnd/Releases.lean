import ImportedProofs.Discv5RequestEnd.Choice
import ImportedProofs.Discv5LookupAdvance.Releases

namespace Discv5.RequestEnd
open RequestDispatch
open SendMessage (Layout Within offset_within offsets_apart)
open Crypto.Baseline (Address Region)
open LookupAdvance (StateAt Identified Peers LookupEdit lookupArea candidateArea lookup_inside
  Header Remaining flagArea nodeArea headArea flag_in node_in head_in flag_base Unchanged)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Peers} {d : SendMessage.Input}
  {m n t : Memory} {code : Address → Prop} {j : Fin 16} {k : Fin 4}

open LookupStart (borrow)

theorem take_suffix {S E : Type} {step : Op → S → E → S → Prop}
    {xs ys : List Op} {s t : S} {es : List E}
    (run : Chain step (xs ++ ys) s es t) : ∃ u fs, Chain step ys u fs t := by
  induction xs generalizing s es with
  | nil => exact ⟨s,es,run⟩
  | cons x xs ih =>
    cases run with
    | cons _ rest => exact ih rest

theorem last_call {S E : Type} {step : Op → S → E → S → Prop}
    {i : Input} {a : Option Nat} {s t : S} {es : List E}
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (pick : candidate i = a) (run : Chain step (route i) s es t) :
    ∃ u v x y, step (.advance a) u x v ∧ step (.body .leave) v y t := by
  have other : i.purpose ≠ 2 := by rw [purpose]; decide
  have head : ∃ xs, route i = xs ++ [.advance a,.body .leave] := by
    rw [route,if_neg other,lookupOps,if_pos purpose,if_pos active,pick]
    cases a with
    | none => exact ⟨[.body .enter,.body .dispatch,.body .lookup,.body .locate,.search,.body .found],rfl⟩
    | some j => exact ⟨[.body .enter,.body .dispatch,.body .lookup,.body .locate,
        .search,.body .found,.body (.respond j)],rfl⟩
  obtain ⟨xs,eq⟩ := head
  rw [eq] at run
  obtain ⟨_,_,tail⟩ := take_suffix run
  cases tail with
  | cons one rest =>
    cases rest with
    | cons two done =>
      cases done
      exact ⟨_,_,_,_,one,two⟩

inductive Releases (l : Layout) (i : Input) (code : Address → Prop)
    (book book' : Peers) (initial other : Memory) (d d' : SendMessage.Input)
    (t t' : Memory) : Prop where
  | direct {xs} (status : reference i = ⟨xs,none⟩)
      (left : Writes l initial t xs) (right : Writes l other t' xs) :
      Releases l i code book book' initial other d d' t t'
  | lookup {a u u'} (status : reference i = ⟨cleared i :: replies i a,some (nextLookup i a)⟩)
      (frame : Writes l initial u (cleared i :: replies i a))
      (frame' : Writes l other u' (cleared i :: replies i a))
      (data : Launch l (nextLookup i a) book d code u)
      (data' : Launch l (nextLookup i a) book' d' code u')
      (out : LookupAdvance.Releases l (nextLookup i a) (borrow l code) book book' u u' d d'
        (LookupAdvance.route (nextLookup i a)) u u' t t') :
      Releases l i code book book' initial other d d' t t'

end Discv5.RequestEnd
