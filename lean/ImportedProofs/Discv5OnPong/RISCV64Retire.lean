import ImportedProofs.Discv5OnPong.RISCV64ArgsC
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {c : Driver p base l i d code initial}

theorem retire_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .retire s) (guard : Guard p base initial s)
    (host : RequestEnd.RISCV64.PongHost (c.retire (request_endCall s base l.scratch.base (record l (indexOf i)).base))) :
    Total (Step c) (Audit c) .retire s (Inv p base l i d code initial .find) := by
  have call : Handoff p base l code initial s (request_endCall s base l.scratch.base (record l (indexOf i)).base) (childPC base .request_end) (sitePC base 86) :=
    retire_handoff w.1
  have arg : EndArgs l (indexOf i) (request_endCall s base l.scratch.base (record l (indexOf i)).base) := retire_args
  obtain ⟨h,selected,seq,req,published⟩ := w
  have path := (request_end_call guard h.pc h.work req (o.aligned _)).1
  have entry := end_entry o call arg published selected.hit host
  obtain ⟨ys,t,run⟩ := (links.finish.termination _ _ _ _ _ _ _ _ _ entry).1
  refine ⟨⟨_,t,.retire path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | retire alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := links.finish.abi _ _ _ _ _ _ _ _ _ entry _ _ child
    obtain ⟨pins,closed⟩ := end_post o call published entry child
    obtain ⟨rseq,rrequest⟩ := retire_regs ret
    exact ⟨.retire call arg entry child,pins,selected,rseq.trans seq,closed,rrequest.trans req⟩

theorem request_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .request s) (guard : Guard p base initial s)
    (host : RequestStart.RISCV64.LookupHost (c.request (request_startCall s base l.scratch.base (member l (peerOf i))))) :
    Total (Step c) (Audit c) .request s (Inv p base l i d code initial .leave) := by
  have call : Handoff p base l code initial s (request_startCall s base l.scratch.base (member l (peerOf i))) (childPC base .request_start) (sitePC base 99) :=
    request_handoff w.1
  have arg : RefreshArgs l (peerOf i) (request_startCall s base l.scratch.base (member l (peerOf i))) := request_args
  obtain ⟨h,selected,closed,update,peer⟩ := w
  have path := (request_start_call guard h.pc h.work peer (o.aligned _)).1
  have entry := refresh_entry o call arg closed selected update host
  obtain ⟨ys,t,run⟩ := (links.start.termination _ _ _ _ _ _ _ _ entry).1
  refine ⟨⟨_,t,.request path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | request alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    obtain ⟨pins,result⟩ := refresh_post o call closed selected update entry child
    exact ⟨.request call arg entry child,pins,result⟩

end Discv5.OnPong.RISCV64
