import ImportedProofs.Discv5LookupStart.Choice
import ImportedProofs.Discv5LookupStart.ARM64Contract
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

open Discv5.Bucket.ARM64 (saveTrace)

structure Comparable (c : Driver l i book d code initial)
    (c' : Driver l i book' d' code other) : Prop where
  start : initial.pc = other.pc
  stack : initial.sp = other.sp
  target : source initial = source other
  choices : ∀ k : Fin 4, vacant i = some k →
    ∀ pos trial prior, (.request pos trial prior) ∈ LookupAdvance.route (lookup i k) →
    ∀ j, trial.allocated = some j →
      (LookupAdvance.feed l (lookup i k) (recipients i book d) initial.mem d prior).sequence =
        (LookupAdvance.feed l (lookup i k) (recipients i book' d') other.mem d' prior).sequence ∧
      SendMessage.PublicChoice (LookupAdvance.planned l (lookup i k) (recipients i book d) initial.mem d pos trial prior)
        (LookupAdvance.planned l (lookup i k) (recipients i book' d') other.mem d' pos trial prior) ∧
      ∀ v v' u u', (((c.advance k v).request pos trial prior u) j).bind =
        (((c'.advance k v').request pos trial prior u') j).bind

variable {book' : Directory} {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i book' d' code other}

theorem local_trace (same : Comparable c c') :
    (startTrace initial l) = (startTrace other l) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,and_self]


theorem launch_public (same : Comparable c c')
    (o : Start l i book d code initial) (o' : Start l i book' d' code other)
    (pick : vacant i = some k)
    (h : Handoff l code s u (childPC initial.pc .lookup_advance) (sitePC initial.pc 51)) (h' : Handoff l code s' u' (childPC other.pc .lookup_advance) (sitePC other.pc 51))
    (change : Mutation l (lookupArea l k) initial.mem u.mem)
    (change' : Mutation l (lookupArea l k) other.mem u'.mem) :
    LookupAdvance.ARM64.Comparable (c.advance k u) (c'.advance k u') := by
  refine ⟨(h.pc.trans ((congrArg (fun z => (childPC z .lookup_advance)) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,?_⟩
  intro pos trial prior mem j chosen
  obtain ⟨seq,choice,bind⟩ := same.choices k pick pos trial prior mem j chosen
  simp only [LookupAdvance.planned,LookupAdvance.recipient,LookupAdvance.feed,
    change.counters o.space,change'.counters o'.space]
  exact ⟨seq,choice,bind u u'⟩
end Discv5.LookupStart.ARM64
