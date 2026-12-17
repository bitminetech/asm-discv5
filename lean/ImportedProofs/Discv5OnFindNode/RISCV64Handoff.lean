import ImportedProofs.Discv5OnFindNode.RISCV64Launch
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

theorem item_handoff (h : Pinned p base l code initial (sitePC base 38) s) :
    Handoff p base l code initial s (item_uintCall s base l.scratch.base) (childPC base .item_uint) (sitePC base 40) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold item_uintCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold item_uintCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold item_uintCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold item_uintCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold item_uintCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem peer_handoff (j : Nat) (h : Pinned p base l code initial (sitePC base 97) s) :
    Handoff p base l code initial s (log_distanceCall s base (memberAt l j)) (childPC base .log_distance) (sitePC base 99) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold log_distanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold log_distanceCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold log_distanceCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold log_distanceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold log_distanceCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem count_handoff (i : Input) (h : Pinned p base l code initial (sitePC base 111) s) :
    Handoff p base l code initial s (nodes_packCall s base l.scratch.base (measure l i).hi) (childPC base .nodes_pack) (sitePC base 116) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold nodes_packCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold nodes_packCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 4 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold nodes_packCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold nodes_packCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold nodes_packCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem send_handoff (i : Input) (h : Pinned p base l code initial (sitePC base 116) s) :
    Handoff p base l code initial s (nodes_pack_4Call s base (response l i).total l.scratch.base (response l i).hi) (childPC base .nodes_pack) (sitePC base 121) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold nodes_pack_4Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold nodes_pack_4Call called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 4 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold nodes_pack_4Call called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold nodes_pack_4Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold nodes_pack_4Call called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

end Discv5.OnFindNode.RISCV64
