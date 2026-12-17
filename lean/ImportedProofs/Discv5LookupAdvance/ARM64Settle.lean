import ImportedProofs.Discv5LookupAdvance.ARM64Gate
namespace Discv5.LookupAdvance.ARM64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def MarkAccess (initial : State) (l : Layout) (i : Input) (j : Fin 16) (u : State) :=
  u.mem.canWrite ((candidateArea l i.lookup j).base+104) 8 = true ∧
  Guard initial (markPending initial.pc (candidateArea l i.lookup j).base u)

def resultEvents (base q : Address) (success : Bool) :=
  request_startResultTrace base ++
    (if success then markPendingTrace base q ++ launchedTrace base else delayedTrace base)

theorem settle (o : Start l i peers d code initial)
    (h : Focus l i code initial j progress (sitePC initial.pc 56) s)
    (result : s.readReg64 (.gpr 0) = (returned l progress.free))
    (data : Answer l i peers initial.mem d code progress j cand s.mem)
    (guard : Guard initial s)
    (access : progress.free.isEmpty = false →
      MarkAccess initial l i j (request_startResultState initial.pc (returned l progress.free) s)) :
    ∃ t, Replay initial.pc (continuation initial) s (resultEvents initial.pc (candidateArea l i.lookup j).base (!progress.free.isEmpty)) t ∧
      Searching l i code initial j.val (progress.issued i j.val cand) (sitePC initial.pc 62) t ∧
      Round l i peers initial.mem d code (progress.issued i j.val cand) (j.val+1) t.mem ∧
      KeepQueue l s.mem t.mem := by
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
    obtain ⟨grant,gv⟩ := access eq
    obtain ⟨step,cv,write⟩ := set_pending o cu gu grant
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

end Discv5.LookupAdvance.ARM64
