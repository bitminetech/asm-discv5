import ImportedProofs.Discv5RequestEnd.RISCV64Check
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

theorem absent_rule (o : Start p base l i book d code initial) (miss : candidate i = none)
    (w : Inv p base l i book d code initial .found s)
    (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .found) s (Inv p base l i book d code initial (.advance none)) := by
  obtain ⟨h,arg,purpose,active,⟨r,data⟩,prior⟩ := w
  have value : searchResult i = 0#64 := by
    rw [searchResult,miss]
    rfl
  rw [value] at arg
  obtain ⟨path,pins,reg,same⟩ := test_candidate_findResult o h.toPinned arg guard
  have loc : (candidate_findResultState base 0#64 s).regs.get? .x20 = some (lookupArea l i.lookup.lookup).base := by
    unfold candidate_findResultState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.loc
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨⟨pins,loc⟩,purpose,active,miss,data.launch purpose active,prior⟩

theorem found_rule (o : Start p base l i book d code initial) (hit : candidate i = some n)
    (w : Inv p base l i book d code initial .found s)
    (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .found) s (Inv p base l i book d code initial (.respond n)) := by
  obtain ⟨h,arg,purpose,active,⟨r,data⟩,prior⟩ := w
  have value : searchResult i = (Reference.CandidateFind.slotAddress i.lookupBase n) := by
    rw [searchResult,hit]
    rfl
  rw [value] at arg
  obtain ⟨path,pins,reg,same⟩ := test_candidate_findResult o h.toPinned arg guard
  have loc : (candidate_findResultState base (Reference.CandidateFind.slotAddress i.lookupBase n) s).regs.get? .x20 = some (lookupArea l i.lookup.lookup).base := by
    unfold candidate_findResultState branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact h.loc
  have nz : (Reference.CandidateFind.slotAddress i.lookupBase n) ≠ 0#64 :=
    candidate_nonzero o.space.valid data.layout.lookup (data.layout.valid purpose active) hit
  have pick : candidate_findResultTarget (Reference.CandidateFind.slotAddress i.lookupBase n) = 61 := by simp [candidate_findResultTarget,nz]
  rw [pick] at pins
  apply local_step path (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨⟨pins,loc⟩,reg,purpose,active,hit,⟨r,data⟩,prior⟩

end Discv5.RequestEnd.RISCV64
