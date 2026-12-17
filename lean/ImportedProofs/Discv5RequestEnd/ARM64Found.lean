import ImportedProofs.Discv5RequestEnd.ARM64Check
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

theorem absent_rule (o : Start l i book d code initial) (miss : candidate i = none)
    (w : Inv l i book d code initial .found s)
    (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .found) s (Inv l i book d code initial (.advance none)) := by
  obtain ⟨h,arg,purpose,active,⟨r,data⟩,prior⟩ := w
  have value : searchResult i = 0#64 := by
    rw [searchResult,miss]
    rfl
  rw [value] at arg
  obtain ⟨path,pins,reg,same⟩ := test_candidate_findResult o h.toPinned arg guard
  have loc : (candidate_findResultState initial.pc 0#64 s).readReg64 (.gpr 22) = (lookupArea l i.lookup.lookup).base := by
    exact h.loc
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨⟨pins,loc⟩,purpose,active,miss,data.launch purpose active,prior⟩

theorem found_rule (o : Start l i book d code initial) (hit : candidate i = some n)
    (w : Inv l i book d code initial .found s)
    (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .found) s (Inv l i book d code initial (.respond n)) := by
  obtain ⟨h,arg,purpose,active,⟨r,data⟩,prior⟩ := w
  have value : searchResult i = (Reference.CandidateFind.slotAddress i.lookupBase n) := by
    rw [searchResult,hit]
    rfl
  rw [value] at arg
  obtain ⟨path,pins,reg,same⟩ := test_candidate_findResult o h.toPinned arg guard
  have loc : (candidate_findResultState initial.pc (Reference.CandidateFind.slotAddress i.lookupBase n) s).readReg64 (.gpr 22) = (lookupArea l i.lookup.lookup).base := by
    exact h.loc
  have nz : (Reference.CandidateFind.slotAddress i.lookupBase n) ≠ 0#64 :=
    candidate_nonzero o.space.valid data.layout.lookup (data.layout.valid purpose active) hit
  have pick : candidate_findResultTarget (Reference.CandidateFind.slotAddress i.lookupBase n) = 56 := by simp [candidate_findResultTarget,nz]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨⟨pins,loc⟩,reg,purpose,active,hit,⟨r,data⟩,prior⟩

end Discv5.RequestEnd.ARM64
