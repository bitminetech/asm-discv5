import ImportedProofs.Discv5LookupAdvance.RISCV64Delay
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

def finishEvents (base : Address) (l : Layout) (i : Input) :=
  askTrace base (lookupArea l i.lookup).base ++ outstandingTrace base

def finishSite (pr : Progress) :=
  outstandingNext (BitVec.ofNat 64 pr.pending) (BitVec.ofNat 64 pr.held)

theorem still_running (fit : progress.Fits i.candidates.length)
    (size : i.candidates.length ≤ 16) (waits : ¬progress.complete) :
    finishSite progress = 76 := by
  have nz : (BitVec.ofNat 64 progress.pending ||| BitVec.ofNat 64 progress.held) ≠ 0#64 := by
    intro eq
    obtain ⟨left,right⟩ := BitVec.or_eq_zero_iff.mp eq
    apply waits
    constructor
    · rw [← small_word fit.1,left]; rfl
    · rw [← small_word (fit.2.trans size),right]; rfl
  simp [finishSite,outstandingNext,nz]

theorem all_done (quiet : progress.complete) : finishSite progress = 71 := by
  rw [finishSite,quiet.1,quiet.2]
  rfl

theorem finish_scan (o : Start p base l i peers d code initial)
    (h : Searching p base l i code initial i.candidates.length progress (sitePC base 41) s)
    (data : Round l i peers (ramView p initial) d code progress i.candidates.length (ramView p s))
    (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48)) :
    ∃ t, BodyReplay base (link initial) s (finishEvents base l i) t ∧
      Pinned p base l i code initial (sitePC base (finishSite progress)) t ∧
      Round l i peers (ramView p initial) d code progress i.candidates.length (ramView p t) ∧
      (ramView p t) = (ramView p s) := by
  let n := BitVec.ofNat 64 i.candidates.length
  let u := askState base n n s
  have keep := travel_askState s base n n
  obtain ⟨a,cu,gu⟩ := ask_bound o h.toIndexed h.posReg data.table.header guard grant
  rw [ask_last] at cu
  obtain ⟨last,_⟩ := outstanding_run gu cu.pc
    (keep.total.trans h.totalReg) (keep.held.trans h.heldReg)
  have step := travel_outstandingState u base (BitVec.ofNat 64 progress.pending) (BitVec.ofNat 64 progress.held)
  have atEnd := step.pins (u := (sitePC base (finishSite progress))) cu (read_put _ _ _)
  exact ⟨_,a.append last,atEnd.toPinned,data,rfl⟩

end Discv5.LookupAdvance.RISCV64
