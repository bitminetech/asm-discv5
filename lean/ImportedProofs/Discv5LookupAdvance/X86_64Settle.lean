import ImportedProofs.Discv5LookupAdvance.X86_64Gate
namespace Discv5.LookupAdvance.X86_64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

def resultEvents (base q : Address) (success : Bool) :=
  request_startResultTrace base ++
    (if success then markPendingTrace base q ++ launchedTrace base else delayedTrace base)

theorem settle (o : Start l i peers d code initial)
    (h : Focus l i code initial j progress (sitePC initial.rip 51) s)
    (result : s.regs.rax = (returned l progress.free))
    (data : Answer l i peers (byteView initial.mem) d code progress j cand (byteView s.mem))
    (guard : Guard initial s) :
    ∃ t, Replay initial.rip (continuation initial) s (resultEvents initial.rip (candidateArea l i.lookup j).base (!progress.free.isEmpty)) t ∧
      Searching l i code initial j.val (progress.issued i j.val cand) (sitePC initial.rip 57) t ∧
      Round l i peers (byteView initial.mem) d code (progress.issued i j.val cand) (j.val+1) (byteView t.mem) ∧
      KeepQueue l (byteView s.mem) (byteView t.mem) := by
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
    obtain ⟨step,cv,write⟩ := set_pending o cu gu
    obtain ⟨last,ct,same⟩ := send_more o cv trivial
    refine ⟨_,a.append (step.append last),ct.recount ?_ ?_,data.commit ?_,?_⟩
    · simp [Progress.issued,eq]
    · simp [Progress.issued,eq]
    · simp only [eq,Bool.false_eq_true,if_false]
      rw [same,← mem]
      exact write
    · rw [same,← mem]
      exact edit_queue o.space (Marked.change write o.space)
        ((flag_in j (lookup_inside o.space.valid i.lookup).1).trans (lookup_inside o.space.valid i.lookup))

end Discv5.LookupAdvance.X86_64
