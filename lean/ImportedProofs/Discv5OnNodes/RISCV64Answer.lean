import ImportedProofs.Discv5OnNodes.AnswerKeys
import ImportedProofs.Discv5OnNodes.RISCV64ScanTrace
import ImportedProofs.Discv5RequestEnd.Choice
import ImportedProofs.Discv5RequestEnd.RISCV64Contract
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}


open Discv5.Bucket.RISCV64 (slotAddress)

variable {b : Input}

structure AnswerPublic (c : Driver p base l i book d code initial)
    (c' : Driver p base l b book' d' code other) : Prop where
  stack : stackPointer initial = stackPointer other
  keys : AnswerKeys i b
  capacity : i.lookup.capacity = b.lookup.capacity
  used : i.lookup.used = b.lookup.used
  choices : i.purpose = 1 → i.lookup.active ≠ 0 → ∀ k : Option Nat, candidate i = k →
    ∀ pos trial prior, (.request pos trial prior) ∈ LookupAdvance.route (nextLookup i k) →
    ∀ trial' prior', (.request pos trial' prior') ∈ LookupAdvance.route (nextLookup b k) →
    trial.kind = trial'.kind → trial.count = trial'.count →
    trial.distances = trial'.distances → trial.allocated = trial'.allocated →
    ∀ j, trial.allocated = some j →
      (LookupAdvance.feed l (nextLookup i k) book (ramView p initial) d prior).sequence =
        (LookupAdvance.feed l (nextLookup b k) book' (ramView p other) d' prior').sequence ∧
      SendMessage.PublicChoice (LookupAdvance.planned l (nextLookup i k) book (ramView p initial) d pos trial prior)
        (LookupAdvance.planned l (nextLookup b k) book' (ramView p other) d' pos trial' prior') ∧
      ∀ v v' u u', (((c.advance k v).request pos trial prior u) j).bind =
        (((c'.advance k v').request pos trial' prior' u') j).bind

variable {book' : LookupAdvance.Peers} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l b book' d' code other}

theorem answer_local (same : AnswerPublic c c') :
    (startTrace base initial i) = (startTrace base other b) ∧
    (exitTrace initial base) = (exitTrace other base) := by
  have ptr := same.stack
  have saved (n : Nat) : spillTrace initial base n = spillTrace other base n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [spillTrace,spillTrace]
      split
      · rw [ih,slotAddress,slotAddress,stack,stack,ptr]
      · exact ih
  refine ⟨?_,?_⟩
  · rw [startTrace,startTrace,saved,same.keys.request]; rfl
  · simp only [exitTrace,restoreTrace,slotAddress,stack,ptr]


theorem answer_launch {a : Option Nat} (same : AnswerPublic c c')
    (o : Start p base l i book d code initial) (o' : Start p base l b book' d' code other)
    (pick : candidate i = a) (pick' : candidate b = a)
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (h : Handoff p l code s u (childPC base .lookup_advance) (sitePC base 68)) (h' : Handoff p l code s' u' (childPC base .lookup_advance) (sitePC base 68))
    (change : Writes l (ramView p initial) (ramView p u) (cleared i :: replies i a))
    (change' : Writes l (ramView p other) (ramView p u') (cleared b :: replies b a))
    (valid : (nextLookup i a).Valid) (valid' : (nextLookup b a).Valid) :
    LookupAdvance.RISCV64.ScanPublic (c.advance a u) (c'.advance a u') := by
  refine ⟨(by rw [stackPointer,stackPointer,h.sp,h'.sp]),same.keys.next purpose active a,?_,?_,?_⟩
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

end Discv5.RequestEnd.RISCV64
