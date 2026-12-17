import ImportedProofs.Discv5LookupAdvance.RISCV64Ending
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

variable {c : Driver p base l i peers d code initial}

theorem emit_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial .emit s) (guard : Guard p base initial s)
    (grant : ∀ u, Kept s u → u.mem = s.mem →
      WordRead p (put u .nextPC (fallPC base 74)) ((lookupArea l i.lookup).base+40))
    (host : DoneMapping p (emit_doneCall s base l.scratch.base (lookupArea l i.lookup).base i.found) (childPC base .emit_done) code) :
    Total (Step c) (Audit c) .done s (Inv p base l i peers d code initial .leave) := by
  obtain ⟨parent,pending⟩ := w
  have path := emit_approach o parent guard pending grant
  let u := emit_doneCall s base l.scratch.base (lookupArea l i.lookup).base i.found
  obtain ⟨call,regs⟩ := emit_handoff o parent
  have ready := pending.ready.keep call.setup
  have facts := queue_data regs ready
  have entry := done_entry o call regs facts ready host
  obtain ⟨t,ys,run,_⟩ := RISCV64.discv5_emit_done.equal.termination p i.capacity u (childPC base .emit_done) entry
  refine ⟨⟨_,t,.done path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | done alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,out,publication⟩ := done_post o parent call pending facts entry child
    exact ⟨.done call facts entry child publication,ret,out⟩

end Discv5.LookupAdvance.RISCV64
