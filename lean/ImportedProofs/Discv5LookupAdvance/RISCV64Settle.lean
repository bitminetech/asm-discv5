import ImportedProofs.Discv5LookupAdvance.RISCV64Gate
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

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

def MarkAccess (p : Placement) (base : Address) (initial : Machine) (l : Layout) (i : Input) (code : Address → Prop) (j : Fin 16) (u : Machine) :=
  OrdinaryWordWrite (put (advanceData u (sitePC base 63) .x5 1) .nextPC (fallPC base 63))
    ((candidateArea l i.lookup j).base+104) (p.physical ((candidateArea l i.lookup j).base+104)) ∧
  ((candidateArea l i.lookup j).base+104).toNat % 8 = 0 ∧ Mapped p l (loan l code) ((candidateArea l i.lookup j).base+104) 8 ∧
  Guard p base initial (markPending p base (candidateArea l i.lookup j).base u)

def resultEvents (base q : Address) (success : Bool) :=
  request_startResultTrace base ++
    (if success then markPendingTrace base q ++ launchedTrace base else delayedTrace base)

theorem settle (o : Start p base l i peers d code initial)
    (h : Focus p base l i code initial j progress (sitePC base 61) s)
    (result : s.regs.get? .x10 = some (returned l progress.free))
    (data : Answer l i peers (ramView p initial) d code progress j cand (ramView p s))
    (guard : Guard p base initial s)
    (access : progress.free.isEmpty = false →
      MarkAccess p base initial l i code j (request_startResultState base (returned l progress.free) s)) :
    ∃ t, BodyReplay base (link initial) s (resultEvents base (candidateArea l i.lookup j).base (!progress.free.isEmpty)) t ∧
      Searching p base l i code initial j.val (progress.issued i j.val cand) (sitePC base 67) t ∧
      Round l i peers (ramView p initial) d code (progress.issued i j.val cand) (j.val+1) (ramView p t) ∧
      KeepQueue l (ramView p s) (ramView p t) := by
  obtain ⟨a,cu,mem,gu⟩ := branch_result o h result guard
  unfold resultEvents
  cases eq : progress.free.isEmpty with
  | true =>
    simp only [eq,if_true] at cu
    obtain ⟨last,ct,same⟩ := hold o cu.toSearching gu
    refine ⟨_,a.append last,ct.recount ?_ ?_,data.commit ?_,?_⟩
    · simp [Progress.defer,Progress.issued,eq]
    · simp [Progress.defer,Progress.issued,eq]
    · rw [if_pos eq,same,mem]
    · exact equal_queue o.space.valid (same.trans mem)
  | false =>
    simp only [eq,Bool.false_eq_true,if_false] at cu
    obtain ⟨grant,aligned,map,gv⟩ := access eq
    obtain ⟨step,cv,write⟩ := set_pending o cu gu grant aligned map
    obtain ⟨last,ct,same⟩ := send_more o cv gv
    refine ⟨_,a.append (step.append last),ct.recount ?_ ?_,data.commit ?_,?_⟩
    · simp [Progress.issued,eq]
    · simp [Progress.issued,eq]
    · simp only [eq,Bool.false_eq_true,if_false]
      rw [same,← mem]
      exact write
    · rw [same,← mem]
      exact edit_queue o.space (Marked.change write o.space)
        ((flag_in j (lookup_inside o.space.valid i.lookup).1).trans (lookup_inside o.space.valid i.lookup))

end Discv5.LookupAdvance.RISCV64
