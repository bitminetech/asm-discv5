import ImportedProofs.Discv5OnFindNode.RISCV64Handoff
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

theorem count_entry {c : NodesPack.RISCV64.Driver p l (borrow l code) (measure l i) d} (o : Start p base l i d code initial)
    (h : Pinned p base l code initial (sitePC base 111) s)
    (size : s.regs.get? .x21 = some ((measure l i).hi))
    (data : NodesPack.InputAt l (measure l i) d (ramView p s))
    (host : NodesPack.RISCV64.FindHost code (childPC base .nodes_pack) c (nodes_packCall s base l.scratch.base (measure l i).hi) 0)
    (guard : Guard p base initial s) :
    BodyReplay base (link initial) s (nodes_packEvents base) (nodes_packCall s base l.scratch.base (measure l i).hi) ∧
    NodesPack.RISCV64.Boundary (childPC base .nodes_pack) c (nodes_packCall s base l.scratch.base (measure l i).hi) 0 := by
  have call := count_handoff i h
  refine ⟨(nodes_pack_call guard h.pc h.work size (o.aligned _)).1,launch_entry o call ?_ host⟩
  refine ⟨?_,?_,?_,?_,rfl,data.transfer call.setup.same⟩
  · unfold nodes_packCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold nodes_packCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold nodes_packCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold nodes_packCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
    rfl

theorem count_post {c : NodesPack.RISCV64.Driver p l (borrow l code) (measure l i) d} {es}
    (h : Pinned p base l code initial (sitePC base 111) s)
    (size : s.regs.get? .x21 = some ((measure l i).hi))
    (data : NodesPack.InputAt l (measure l i) d (ramView p s))
    (entry : NodesPack.RISCV64.Boundary (childPC base .nodes_pack) c (nodes_packCall s base l.scratch.base (measure l i).hi) 0)
    (run : NodesPack.RISCV64.Execution (childPC base .nodes_pack) c (nodes_packCall s base l.scratch.base (measure l i).hi) 0 es t) :
    Pinned p base l code initial (sitePC base 116) t ∧
    t.regs.get? .x21 = some ((response l i).hi) ∧
    t.regs.get? .x10 = some ((response l i).total) ∧
    NodesPack.InputAt l (response l i) d (ramView p t) ∧ Unchanged l (ramView p s) (ramView p t) := by
  have call := count_handoff i h
  obtain ⟨_,res,_,chain,same⟩ := links.pack.reference p (childPC base .nodes_pack) l d (measure l i)
    (borrow l code) c _ 0 entry es t run
  have keep := call.setup.same.trans (same rfl)
  refine ⟨call.resume res.abi res.text,?_,res.packets,count_to_send data keep,keep⟩
  have eq : t.regs.get? .x21 = (nodes_packCall s base l.scratch.base (measure l i).hi).regs.get? .x21 := res.abi.saved 6 (by decide)
  rw [eq]
  unfold nodes_packCall called
  rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
  iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  exact size

theorem send_entry {c : NodesPack.RISCV64.Driver p l (borrow l code) (response l i) d} (o : Start p base l i d code initial)
    (h : Pinned p base l code initial (sitePC base 116) s)
    (size : s.regs.get? .x21 = some ((response l i).hi))
    (out : s.regs.get? .x10 = some ((response l i).total))
    (data : NodesPack.InputAt l (response l i) d (ramView p s))
    (host : NodesPack.RISCV64.FindHost code (childPC base .nodes_pack) c (nodes_pack_4Call s base (response l i).total l.scratch.base (response l i).hi) 1)
    (guard : Guard p base initial s) :
    BodyReplay base (link initial) s (nodes_pack_4Events base) (nodes_pack_4Call s base (response l i).total l.scratch.base (response l i).hi) ∧
    NodesPack.RISCV64.Boundary (childPC base .nodes_pack) c (nodes_pack_4Call s base (response l i).total l.scratch.base (response l i).hi) 1 := by
  have call := send_handoff i h
  refine ⟨(nodes_pack_4_call guard h.pc out h.work size (o.aligned _)).1,launch_entry o call ?_ host⟩
  refine ⟨?_,?_,?_,?_,rfl,data.transfer call.setup.same⟩
  · unfold nodes_pack_4Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold nodes_pack_4Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold nodes_pack_4Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold nodes_pack_4Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

theorem send_post {c : NodesPack.RISCV64.Driver p l (borrow l code) (response l i) d} {es}
    (h : Pinned p base l code initial (sitePC base 116) s)
    (entry : NodesPack.RISCV64.Boundary (childPC base .nodes_pack) c (nodes_pack_4Call s base (response l i).total l.scratch.base (response l i).hi) 1)
    (run : NodesPack.RISCV64.Execution (childPC base .nodes_pack) c (nodes_pack_4Call s base (response l i).total l.scratch.base (response l i).hi) 1 es t) :
    Pinned p base l code initial (sitePC base 121) t ∧
    NodesPack.Settlement l (NodesPack.orders 1 (response l i) d) (ramView p (nodes_pack_4Call s base (response l i).total l.scratch.base (response l i).hi)) (ramView p t) := by
  have call := send_handoff i h
  obtain ⟨_,res,_,chain,same⟩ := links.pack.reference p (childPC base .nodes_pack) l d (response l i)
    (borrow l code) c _ 1 entry es t run
  exact ⟨call.resume res.abi res.text,chain⟩

end Discv5.OnFindNode.RISCV64
