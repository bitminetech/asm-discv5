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

theorem request_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.request j progress cand) s) (guard : Guard p base initial s)
    (host : RequestStart.RISCV64.LookupHost (base := (childPC base .request_start)) (c.request j.val (attempt i cand progress.free.head?) progress.prior (request_startCall s base l.scratch.base (candidateArea l i.lookup j).base))) :
    Total (Step c) (Audit c) (.request j.val (attempt i cand progress.free.head?) progress.prior) s
      (Inv p base l i peers d code initial (.result j progress cand)) := by
  obtain ⟨parent,packed,here,fresh,prior⟩ := w
  have path := request_approach o parent guard
  obtain ⟨call,regs⟩ := request_handoff o parent packed
  have data := prior.keep call.setup
  have params : requestArgs l i j.val (attempt i cand progress.free.head?) = parameters l i j cand :=
    request_args (p := progress)
  have io : recipient l i peers (ramView p initial) d progress.prior j.val =
      selectedInput l i peers (ramView p initial) d progress j := by rw [recipient,slot_val]; rfl
  have entry := request_entry o call regs params io here data host
  obtain ⟨ys,t,run⟩ := entry.env.complete.1
  refine ⟨⟨_,t,.request path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | request alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨.request call data.state.room.head data.index entry child,
      request_post o parent call params io here fresh data entry child⟩

end Discv5.LookupAdvance.RISCV64
