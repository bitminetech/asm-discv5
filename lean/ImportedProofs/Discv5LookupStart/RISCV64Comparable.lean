import ImportedProofs.Discv5LookupStart.Choice
import ImportedProofs.Discv5LookupStart.RISCV64Contract
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}

open Discv5.Bucket.RISCV64 (slotAddress)

structure Comparable (c : Driver p base l i book d code initial)
    (c' : Driver p base l i book' d' code other) : Prop where
  stack : stackPointer initial = stackPointer other
  target : source initial = source other
  choices : ∀ k : Fin 4, vacant i = some k →
    ∀ pos trial prior, (.request pos trial prior) ∈ LookupAdvance.route (lookup i k) →
    ∀ j, trial.allocated = some j →
      (LookupAdvance.feed l (lookup i k) (recipients i book d) (ramView p initial) d prior).sequence =
        (LookupAdvance.feed l (lookup i k) (recipients i book' d') (ramView p other) d' prior).sequence ∧
      SendMessage.PublicChoice (LookupAdvance.planned l (lookup i k) (recipients i book d) (ramView p initial) d pos trial prior)
        (LookupAdvance.planned l (lookup i k) (recipients i book' d') (ramView p other) d' pos trial prior) ∧
      ∀ v v' u u', (((c.advance k v).request pos trial prior u) j).bind =
        (((c'.advance k v').request pos trial prior u') j).bind

variable {book' : Directory} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i book' d' code other}

theorem local_trace (same : Comparable c c') :
    (startTrace base initial l) = (startTrace base other l) ∧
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
  · rw [startTrace,startTrace,saved]; rfl
  · simp only [exitTrace,restoreTrace,slotAddress,stack,ptr]


theorem launch_public (same : Comparable c c')
    (o : Start p base l i book d code initial) (o' : Start p base l i book' d' code other)
    (pick : vacant i = some k)
    (h : Handoff p l code s u (childPC base .lookup_advance) (sitePC base 58)) (h' : Handoff p l code s' u' (childPC base .lookup_advance) (sitePC base 58))
    (change : Mutation l (lookupArea l k) (ramView p initial) (ramView p u))
    (change' : Mutation l (lookupArea l k) (ramView p other) (ramView p u')) :
    LookupAdvance.RISCV64.Comparable (c.advance k u) (c'.advance k u') := by
  refine ⟨(by rw [stackPointer,stackPointer,h.sp,h'.sp]),?_⟩
  intro pos trial prior mem j chosen
  obtain ⟨seq,choice,bind⟩ := same.choices k pick pos trial prior mem j chosen
  simp only [LookupAdvance.planned,LookupAdvance.recipient,LookupAdvance.feed,
    change.counters o.space,change'.counters o'.space]
  exact ⟨seq,choice,bind u u'⟩
end Discv5.LookupStart.RISCV64
