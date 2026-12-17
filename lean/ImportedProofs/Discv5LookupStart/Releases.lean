import ImportedProofs.Discv5LookupAdvance.Releases
import ImportedProofs.Discv5LookupStart.Choice

namespace Discv5.LookupStart
open RequestDispatch
open SendMessage (Layout Within offset_within)
open Crypto.Baseline (Address Region)
open LookupAdvance (Identified Peers StateAt LookupEdit lookupArea candidateArea lookup_inside)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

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

theorem last_call {S E : Type} {step : Op → S → E → S → Prop}
    {i : Input} {k : Fin 4} {s t : S} {es : List E}
    (pick : vacant i = some k) (run : Chain step (route i) s es t) :
    ∃ u v a b, step (.advance k) u a v ∧ step (.body .leave) v b t := by
  rw [route,pick] at run
  cases run with
  | cons _ rest =>
    obtain ⟨_,_,tail⟩ := take_suffix rest
    cases tail with
    | cons one afterCall =>
      cases afterCall with
      | cons two last =>
        cases last
        exact ⟨_,_,_,_,one,two⟩

/-- When the lookup table is full the sole permissible publication is
    the completion for the original target. Otherwise seeding edits only
    the chosen lookup, then the child transport governs publication. -/
inductive Releases (l : Layout) (i : Input) (code : Address → Prop)
    (book book' : Directory) (initial other : Memory) (d d' : SendMessage.Input)
    (t t' : Memory) : Prop where
  | full {u u'} (all : vacant i = none)
      (stable : LookupAdvance.Unchanged l initial u)
      (stable' : LookupAdvance.Unchanged l other u')
      (out : Publication l i code u t) (out' : Publication l i code u' t') :
      Releases l i code book book' initial other d d' t t'
  | start {k u u'} (pick : vacant i = some k)
      (frame : Mutation l (lookupArea l k) initial u)
      (frame' : Mutation l (lookupArea l k) other u')
      (data : Scanned l i book d (reserve l code) k NodeFind.slotCount u)
      (data' : Scanned l i book' d' (reserve l code) k NodeFind.slotCount u')
      (out : LookupAdvance.Releases l (lookup i k) (borrow l code)
        (recipients i book d) (recipients i book' d') u u' d d'
        (LookupAdvance.route (lookup i k)) u u' t t') :
      Releases l i code book book' initial other d d' t t'

end Discv5.LookupStart
