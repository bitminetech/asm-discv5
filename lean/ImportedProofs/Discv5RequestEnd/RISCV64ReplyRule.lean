import ImportedProofs.Discv5RequestEnd.RISCV64FailureRule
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

theorem respond_rule (o : Start p base l i book d code initial)
    (w : Inv p base l i book d code initial (.respond n) s)
    (guard : Guard p base initial s)
    (grant : Bucket.RISCV64.OrdinaryWordWrite
      (put (selected base i.success s) .nextPC (fallPC base 64))
      ((Reference.CandidateFind.slotAddress i.lookupBase n)+104) (p.physical ((Reference.CandidateFind.slotAddress i.lookupBase n)+104))) :
    Total (Step c) (Audit c) (.body (.respond n)) s (Inv p base l i book d code initial (.advance (some n))) := by
  obtain ⟨h,arg,purpose,active,hit,⟨r,data⟩,prior⟩ := w
  let j : Fin 16 := ⟨n,candidate_fit (data.layout.valid purpose active) hit⟩
  have address : (LookupAdvance.candidateArea l i.lookup.lookup j).base =
      Reference.CandidateFind.slotAddress i.lookupBase n := by
    rw [LookupAdvance.candidate_address,data.layout.lookup]
  rw [← address] at arg grant
  obtain ⟨path,pins,written,ready⟩ := respond_run o h arg data purpose active guard grant
  have trace : localTrace base initial l i (.respond n) =
      selectTrace base i.success ++ answerTrace base (LookupAdvance.candidateArea l i.lookup.lookup j).base := by
    rw [address]; rfl
  refine local_step ?_ (by intro h; cases h) ⟨pins,purpose,active,hit,ready,prior.append written⟩
  rw [trace]
  exact path

end Discv5.RequestEnd.RISCV64
