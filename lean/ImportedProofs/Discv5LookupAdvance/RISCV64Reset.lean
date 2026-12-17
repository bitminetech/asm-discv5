import ImportedProofs.Discv5LookupAdvance.RISCV64Tally
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def resetEvents (base : Address) (l : Layout) (i : Input) :=
  countTrace base (lookupArea l i.lookup).base ++ resetPassTrace base

theorem restart (o : Start p base l i peers d code initial)
    (h : Counting p base l i code initial i.candidates.length i.pending s)
    (data : Round l i peers (ramView p initial) d code (beginSearch i) 0 (ramView p s))
    (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 27)) ((lookupArea l i.lookup).base+48)) :
    ∃ t, BodyReplay base (link initial) s (resetEvents base l i) t ∧
      Searching p base l i code initial 0 (beginSearch i) (sitePC base 41) t ∧
      Round l i peers (ramView p initial) d code (beginSearch i) 0 (ramView p t) ∧
      (ramView p t) = (ramView p s) := by
  let n := BitVec.ofNat 64 i.candidates.length
  let u := countState base n n s
  have keep := travel_countState s base n n
  obtain ⟨a,cu,gu⟩ := count_bound o h.toIndexed h.posReg data.table.header guard grant
  rw [count_last] at cu
  obtain ⟨b',_⟩ := resetPass_run gu cu.pc
  have step := travel_resetPass u base
  refine ⟨_,a.append b',⟨step.pins cu (read_put _ _ _),?_,?_,?_⟩,data,rfl⟩
  · unfold resetPass
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · unfold resetPass
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact keep.total.trans h.totalReg
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Discv5.LookupAdvance.RISCV64
