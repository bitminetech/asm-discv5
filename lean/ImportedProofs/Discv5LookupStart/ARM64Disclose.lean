import ImportedProofs.Discv5LookupStart.Releases
import ImportedProofs.Discv5LookupStart.ARM64Trace
namespace Discv5.LookupStart.ARM64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

variable {book' : Directory} {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i book' d' code other}

theorem release_all (same : Comparable c c')
    (g : Entry c) (g' : Entry c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    Releases l i code book book' initial.mem other.mem d d' t.mem t'.mem := by
  obtain ⟨first,_,result,_⟩ := g.complete.2 _ _ left
  obtain ⟨second,_,result',_⟩ := g'.complete.2 _ _ right
  cases pick : vacant i with
  | none =>
    rw [reference,pick] at result result'
    cases result with
    | full stable out =>
      cases result' with
      | full stable' out' => exact .full pick stable stable' out out'
  | some k =>
    obtain ⟨_,_,_,_,one,leave⟩ := last_call pick first
    obtain ⟨_,_,_,_,two,leave'⟩ := last_call pick second
    cases leave with
    | body restore =>
      cases leave' with
      | body restore' =>
        cases one with
        | @advance _ u _ _ _ h _ data change en run =>
          cases two with
          | @advance _ u' _ _ _ h' _ data' change' en' run' =>
            have pub := launch_public same g.origin g'.origin pick h h' change change'
            have out := ARM64.discv5_lookup_advance.equal.disclosure
              l _ _ _ _ _ (borrow l code) u u' (c.advance k u) (c'.advance k u')
              en en' pub _ _ _ _ run run'
            rw [restore rfl,restore' rfl]
            exact .start pick change change' data data' out
end Discv5.LookupStart.ARM64
