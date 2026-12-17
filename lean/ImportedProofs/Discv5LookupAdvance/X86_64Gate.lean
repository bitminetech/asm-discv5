import ImportedProofs.Discv5LookupAdvance.X86_64Patch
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

theorem Searching.recount {pr : Progress} {pos : Nat} {next : Address}
    (h : Searching l i code initial pos progress next s)
    (active : progress.pending = pr.pending) (blocked : progress.held = pr.held) :
    Searching l i code initial pos pr next s := by
  refine ⟨h.toIndexed,h.posReg,?_,?_⟩
  · rw [← active]; exact h.totalReg
  · rw [← blocked]; exact h.heldReg

theorem branch_result (o : Start l i peers d code initial)
    (h : Focus l i code initial j progress (sitePC initial.rip 51) s)
    (result : s.regs.rax = (returned l progress.free)) (guard : Guard initial s) :
    let u := request_startResultState initial.rip (returned l progress.free) s
    Replay initial.rip (continuation initial) s (request_startResultTrace initial.rip) u ∧
      Focus l i code initial j progress (sitePC initial.rip (if progress.free.isEmpty then 56 else 53)) u ∧
      (byteView u.mem) = (byteView s.mem) ∧ Guard initial u := by
  obtain ⟨path,ct⟩ := request_startResult_run o.entry (h.toPinned.cursor o guard) result (o.valid 56)
  have target : request_startResultTarget (returned l progress.free) =
      (if progress.free.isEmpty then 56 else 53) := by
    have test : returned l progress.free = 0#64 ↔ progress.free = [] := returned_zero o.space _
    simp [request_startResultTarget,List.isEmpty_iff,test]
  refine ⟨path,?_,rfl,guard⟩
  rw [← target]
  exact ⟨⟨⟨⟨ct.pc,h.sp,h.work,h.fixed,h.live,h.frame,h.lookup⟩,h.tag⟩,h.posReg,h.totalReg,h.heldReg⟩,h.atNode⟩

end Discv5.LookupAdvance.X86_64
