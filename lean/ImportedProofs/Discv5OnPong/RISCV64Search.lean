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

theorem find_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .find s) (guard : Guard p base initial s)
    (host : NodeFind.RISCV64.RequestEndHost code p (node_findCall s base l.scratch.base (record l (indexOf i)).base) (childPC base .node_find)) :
    Total (Step c) (Audit c) .find s (Inv p base l i d code initial .findTest) := by
  have call : Handoff p base l code initial s (node_findCall s base l.scratch.base (record l (indexOf i)).base) (childPC base .node_find) (sitePC base 89) :=
    find_handoff w.1
  have arg : FindArgs l (indexOf i) (node_findCall s base l.scratch.base (record l (indexOf i)).base) := find_args
  obtain ⟨h,selected,seq,closed,req⟩ := w
  have path := (node_find_call guard h.pc h.work req (o.aligned _)).1
  have data := (closed.keep call.setup.same).searchable o.before selected.hit
  have entry := find_entry o call arg (matched_valid selected.hit).1 data host
  obtain ⟨t,ys,run,_⟩ := (links.find.termination _ _ _ entry)
  refine ⟨⟨_,t,.find path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | find alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := find_return entry child
    obtain ⟨pins,result,same⟩ := find_post o call arg data entry child
    have rseq := find_regs ret
    exact ⟨.find call arg data entry child,pins,selected,rseq.trans seq,closed.keep same,result⟩

end Discv5.OnPong.RISCV64
