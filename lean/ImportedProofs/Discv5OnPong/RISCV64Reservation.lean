import ImportedProofs.Discv5OnPong.RISCV64ArgsB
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

theorem reserve_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .reserve s) (guard : Guard p base initial s)
    (host : Action.RISCV64.PongHost code p (actionCall s base l.scratch.base) (childPC base .action)) :
    Total (Step c) (Audit c) .reserve s (Inv p base l i d code initial .room) := by
  have call : Handoff p base l code initial s (actionCall s base l.scratch.base) (childPC base .action) (sitePC base 62) :=
    reserve_handoff w.1
  have arg : ActionArgs l (actionCall s base l.scratch.base) := reserve_args
  obtain ⟨h,clean,selected,seq,req,loc,len,ptr,size,port⟩ := w
  have path := (action_call guard h.pc h.work (o.aligned _)).1
  have data := (o.before.keep clean).keep call.setup.same
  have entry := action_entry o call arg data host
  obtain ⟨t,ys,run,_⟩ := (links.action.termination _ _ _ _ entry)
  refine ⟨⟨_,t,.reserve path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | reserve alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := action_return entry child
    obtain ⟨pins,borrowed,result⟩ := action_post o call arg data entry child
    obtain ⟨rseq,rrequest,rptr,rsize,rport⟩ := reserve_regs ret
    refine ⟨.reserve call arg data entry child,pins,selected,rseq.trans seq,rrequest.trans req,
      loc,len,rptr.trans ptr,rsize.trans size,rport.trans port,?_⟩
    rcases result with ⟨addr,ok⟩ | ⟨addr,short,unchanged⟩
    · exact .inl ⟨addr,⟨⟨ok.changed.room,ok.changed.used,fun q hit a b =>
        (ok.changed.untouched q hit a b).trans (clean q hit)⟩,ok.bytes⟩⟩
    · exact .inr ⟨addr,Nat.not_le.mpr short,fun q hit =>
        (unchanged q hit).trans (clean q hit)⟩

end Discv5.OnPong.RISCV64
