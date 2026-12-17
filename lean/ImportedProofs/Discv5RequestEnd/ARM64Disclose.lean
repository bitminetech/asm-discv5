import ImportedProofs.Discv5RequestEnd.Releases
import ImportedProofs.Discv5RequestEnd.ARM64Trace
namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

variable {book' : LookupAdvance.Peers} {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i book' d' code other}

theorem release_all (same : Comparable c c')
    (g : Entry c) (g' : Entry c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    Releases l i code book book' initial.mem other.mem d d' t.mem t'.mem := by
  obtain ⟨first,_,result,_⟩ := g.complete.2 _ _ left
  obtain ⟨second,_,result',_⟩ := g'.complete.2 _ _ right
  cases resultEq : reference i with
  | mk xs opt =>
    cases opt with
    | none =>
      rw [resultEq] at result result'
      cases result with
      | direct frame =>
        cases result' with
        | direct frame' => exact .direct resultEq frame frame'
    | some feed =>
      obtain ⟨purpose,active⟩ := (advances i).mp (by rw [resultEq]; rfl)
      have pick : candidate i = candidate i := rfl
      obtain ⟨_,_,_,_,one,leave⟩ := last_call purpose active pick first
      obtain ⟨_,_,_,_,two,leave'⟩ := last_call purpose active pick second
      cases leave with
      | body restore =>
        cases leave' with
        | body restore' =>
          cases one with
          | @advance _ u _ _ _ h _ data change _ en run =>
            cases two with
            | @advance _ u' _ _ _ h' _ data' change' _ en' run' =>
              have pub := launch_public same g.origin g'.origin pick h h' change change' data.valid
              have out := ARM64.discv5_lookup_advance.equal.disclosure
                l _ _ _ _ _ (borrow l code) u u' (c.advance (candidate i) u) (c'.advance (candidate i) u')
                en en' pub _ _ _ _ run run'
              rw [restore rfl,restore' rfl]
              exact .lookup (lookup_result purpose active pick) change change' data data' out
end Discv5.RequestEnd.ARM64
