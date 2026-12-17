import ImportedProofs.Discv5OnNodes.AnswerKeys
import ImportedProofs.Discv5OnNodes.ARM64ScanTrace
import ImportedProofs.Discv5RequestEnd.Choice
import ImportedProofs.Discv5RequestEnd.ARM64Contract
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


open Discv5.Bucket.ARM64 (saveTrace)

variable {b : Input}

structure AnswerPublic (c : Driver l i book d code initial)
    (c' : Driver l b book' d' code other) : Prop where
  start : initial.pc = other.pc
  stack : initial.sp = other.sp
  keys : AnswerKeys i b
  capacity : i.lookup.capacity = b.lookup.capacity
  used : i.lookup.used = b.lookup.used
  choices : i.purpose = 1 → i.lookup.active ≠ 0 → ∀ k : Option Nat, candidate i = k →
    ∀ pos trial prior, (.request pos trial prior) ∈ LookupAdvance.route (nextLookup i k) →
    ∀ trial' prior', (.request pos trial' prior') ∈ LookupAdvance.route (nextLookup b k) →
    trial.kind = trial'.kind → trial.count = trial'.count →
    trial.distances = trial'.distances → trial.allocated = trial'.allocated →
    ∀ j, trial.allocated = some j →
      (LookupAdvance.feed l (nextLookup i k) book initial.mem d prior).sequence =
        (LookupAdvance.feed l (nextLookup b k) book' other.mem d' prior').sequence ∧
      SendMessage.PublicChoice (LookupAdvance.planned l (nextLookup i k) book initial.mem d pos trial prior)
        (LookupAdvance.planned l (nextLookup b k) book' other.mem d' pos trial' prior') ∧
      ∀ v v' u u', (((c.advance k v).request pos trial prior u) j).bind =
        (((c'.advance k v').request pos trial' prior' u') j).bind

variable {book' : LookupAdvance.Peers} {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l b book' d' code other}

theorem answer_local (same : AnswerPublic c c') :
    (startTrace initial i) = (startTrace other b) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,same.keys.request,and_self]


theorem answer_launch {a : Option Nat} (same : AnswerPublic c c')
    (o : Start l i book d code initial) (o' : Start l b book' d' code other)
    (pick : candidate i = a) (pick' : candidate b = a)
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (h : Handoff l code s u (childPC initial.pc .lookup_advance) (sitePC initial.pc 64)) (h' : Handoff l code s' u' (childPC other.pc .lookup_advance) (sitePC other.pc 64))
    (change : Writes l initial.mem u.mem (cleared i :: replies i a))
    (change' : Writes l other.mem u'.mem (cleared b :: replies b a))
    (valid : (nextLookup i a).Valid) (valid' : (nextLookup b a).Valid) :
    LookupAdvance.ARM64.ScanPublic (c.advance a u) (c'.advance a u') := by
  refine ⟨(h.pc.trans ((congrArg (fun z => (childPC z .lookup_advance)) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,same.keys.next purpose active a,?_,?_,?_⟩
  · cases a <;> exact same.capacity
  · cases a <;> exact same.used
  intro pos trial prior mem trial' prior' mem' kind count dist alloc j chosen
  obtain ⟨seq,choice,bind⟩ := same.choices purpose active a pick pos trial prior mem trial' prior' mem' kind count dist alloc j chosen
  obtain ⟨_,before⟩ := o.before
  obtain ⟨_,before'⟩ := o'.before
  simp only [LookupAdvance.planned,LookupAdvance.recipient,LookupAdvance.feed,
    change.counters o.space.valid before.layout pick valid,
    change'.counters o'.space.valid before'.layout pick' valid']
  exact ⟨seq,choice,bind u u'⟩

end Discv5.RequestEnd.ARM64
