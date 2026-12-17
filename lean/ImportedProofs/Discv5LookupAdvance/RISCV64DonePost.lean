import ImportedProofs.Discv5LookupAdvance.RISCV64Publish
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

variable {u : Machine}

theorem done_return {ys : EmitDone.RISCV64.Transcript} (entry : EmitDone.RISCV64.Entry p i.capacity u (childPC base .emit_done))
    (run : EmitDone.RISCV64.Completed (childPC base .emit_done) u t ys) : Returned u t := by
  obtain ⟨pc,sp,saved⟩ := RISCV64.discv5_emit_done.equal.abi p i.capacity u (childPC base .emit_done) t ys entry run
  have kept := EmitDone.RISCV64.lookup_fixed entry run
  exact ⟨pc,sp,saved,kept⟩

theorem done_post {ys : EmitDone.RISCV64.Transcript}
    (o : Start p base l i peers d code initial) (parent : Pinned p base l i code initial (sitePC base 72) s) (call : Handoff p l code s u (childPC base .emit_done) (sitePC base 76))
    (state : Emitting l i d code (ramView p initial) (ramView p s))
    (facts : QueueData p l i u)
    (entry : EmitDone.RISCV64.Entry p i.capacity u (childPC base .emit_done)) (run : EmitDone.RISCV64.Completed (childPC base .emit_done) u t ys) :
    Pinned p base l i code initial (sitePC base 76) t ∧ Outcome l i peers d code (ramView p initial) (ramView p t) (reference i) ∧
      Publication l i code (ramView p u) (ramView p t) := by
  have ready := state.ready.keep call.setup
  have result := RISCV64.discv5_emit_done.equal.reference p i.capacity u (childPC base .emit_done) t ys entry run
  have write := publication o call facts ready result
  have pass := call.resume o.space (done_return entry run) (publish_text ready write)
  exact ⟨pass.pins parent,state.done call.setup write,write⟩

end Discv5.LookupAdvance.RISCV64
