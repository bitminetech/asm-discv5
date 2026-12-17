import ImportedProofs.Discv5RequestEnd.X86_64Check
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

theorem absent_rule (o : Start l i book d code initial) (miss : candidate i = none)
    (w : Inv l i book d code initial .found s)
    (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .found) s (Inv l i book d code initial (.advance none)) := by
  obtain ⟨h,arg,purpose,active,⟨r,data⟩,prior⟩ := w
  have value : searchResult i = 0#64 := by
    rw [searchResult,miss]
    rfl
  rw [value] at arg
  obtain ⟨path,pins,reg,same⟩ := test_candidate_findResult o h.toPinned arg guard
  have loc : (candidate_findResultState initial.rip 0#64 s).regs.r13 = (lookupArea l i.lookup.lookup).base := by
    exact h.loc
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨⟨pins,loc⟩,purpose,active,miss,data.launch purpose active,prior⟩

theorem found_rule (o : Start l i book d code initial) (hit : candidate i = some n)
    (w : Inv l i book d code initial .found s)
    (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .found) s (Inv l i book d code initial (.respond n)) := by
  obtain ⟨h,arg,purpose,active,⟨r,data⟩,prior⟩ := w
  have value : searchResult i = (Reference.CandidateFind.slotAddress i.lookupBase n) := by
    rw [searchResult,hit]
    rfl
  rw [value] at arg
  obtain ⟨path,pins,reg,same⟩ := test_candidate_findResult o h.toPinned arg guard
  have loc : (candidate_findResultState initial.rip (Reference.CandidateFind.slotAddress i.lookupBase n) s).regs.r13 = (lookupArea l i.lookup.lookup).base := by
    exact h.loc
  have nz : (Reference.CandidateFind.slotAddress i.lookupBase n) ≠ 0#64 :=
    candidate_nonzero o.space.valid data.layout.lookup (data.layout.valid purpose active) hit
  have pick : candidate_findResultTarget (Reference.CandidateFind.slotAddress i.lookupBase n) = 52 := by simp [candidate_findResultTarget,nz]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨⟨pins,loc⟩,reg,purpose,active,hit,⟨r,data⟩,prior⟩

end Discv5.RequestEnd.X86_64
