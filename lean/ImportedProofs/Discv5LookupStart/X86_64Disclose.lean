import ImportedProofs.Discv5LookupStart.Releases
import ImportedProofs.Discv5LookupStart.X86_64Trace
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

variable {book' : Directory} {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i book' d' code other}

theorem release_all (same : Comparable c c')
    (g : Entry auth c) (g' : Entry auth c')
    {es fs} (left : Execution c es t) (right : Execution c' fs t') :
    Releases l i code book book' (byteView initial.mem) (byteView other.mem) d d' (byteView t.mem) (byteView t'.mem) := by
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
            have out := X86_64.discv5_lookup_advance.equal.disclosure
              l _ _ _ _ _ (borrow l code) u u' auth (c.advance k u) (c'.advance k u')
              en en' pub _ _ _ _ run run'
            rw [restore rfl,restore' rfl]
            exact .start pick change change' data data' out
end Discv5.LookupStart.X86_64
