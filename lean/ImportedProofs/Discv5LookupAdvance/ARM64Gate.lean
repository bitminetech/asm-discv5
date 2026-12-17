import ImportedProofs.Discv5LookupAdvance.ARM64Patch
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

theorem Searching.recount {pr : Progress} {pos : Nat} {next : Address}
    (h : Searching l i code initial pos progress next s)
    (active : progress.pending = pr.pending) (blocked : progress.held = pr.held) :
    Searching l i code initial pos pr next s := by
  refine ⟨h.toIndexed,h.posReg,?_,?_⟩
  · rw [← active]; exact h.totalReg
  · rw [← blocked]; exact h.heldReg

theorem branch_result (o : Start l i peers d code initial)
    (h : Focus l i code initial j progress (sitePC initial.pc 56) s)
    (result : s.readReg64 (.gpr 0) = (returned l progress.free)) (guard : Guard initial s) :
    let u := request_startResultState initial.pc (returned l progress.free) s
    Replay initial.pc (continuation initial) s (request_startResultTrace initial.pc) u ∧
      Focus l i code initial j progress (sitePC initial.pc (if progress.free.isEmpty then 61 else 57)) u ∧
      u.mem = s.mem ∧ Guard initial u := by
  obtain ⟨path,ct⟩ := request_startResult_run o.entry (h.toPinned.cursor o guard) result
  have target : request_startResultTarget (returned l progress.free) =
      (if progress.free.isEmpty then 61 else 57) := by
    have test : returned l progress.free = 0#64 ↔ progress.free = [] := returned_zero o.space _
    simp [request_startResultTarget,List.isEmpty_iff,test]
  refine ⟨path,?_,rfl,guard⟩
  rw [← target]
  exact ⟨⟨⟨⟨ct.pc,h.sp,h.work,h.fixed,h.live,h.frame,h.lookup⟩,h.tag⟩,h.posReg,h.totalReg,h.heldReg⟩,h.atNode⟩

end Discv5.LookupAdvance.ARM64
