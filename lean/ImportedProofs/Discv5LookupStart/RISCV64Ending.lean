import ImportedProofs.Discv5LookupStart.RISCV64Activation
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

theorem full_rule (_o : Start p base l i book d code initial) (w : Inv p base l i book d code initial .finish s)
    (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .full) s (Inv p base l i book d code initial .leave) := by
  obtain ⟨h,out⟩ := w
  have path := full_exit guard h.pc
  have move : Travel s (branchState s (sitePC base 58)) := by
    refine ⟨?_,?_,?_,?_,rfl,?_⟩
    · unfold branchState
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    · unfold branchState
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    · unfold fixedRegs branchState
      iterate 4 rw [read_put_other _ _ _ _ (by decide)]
    · intro known
      unfold branchState
      iterate 2 refine Known.putReg ?_ _ _
      exact known
    · unfold branchState
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
  exact local_step path (by intro h; cases h) ⟨move.pins h (read_put _ _ _),out⟩

theorem leave_rule (o : Start p base l i book d code initial) (w : Inv p base l i book d code initial .leave s)
    (platform : ExitPlatform p initial s base) :
    Total (Step c) (Audit c) (.body .leave) s (Inv p base l i book d code initial .done) := by
  obtain ⟨h,out⟩ := w
  obtain ⟨t,path,same,ret,_⟩ := leave o h platform
  apply local_step path (fun _ => by unfold ramView view; rw [same])
  simp only [Inv,show ramView p t = ramView p s by unfold ramView view; rw [same]]
  exact ⟨ret,out,h.text o⟩
end Discv5.LookupStart.RISCV64
