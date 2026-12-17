import ImportedProofs.Discv5OnNodes.RISCV64PassA
noncomputable section

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

theorem identify_handoff (h : Pinned p base l code initial (sitePC base 36) s) :
    Handoff p base l code initial s (request_matchCall s base (identifier i) l.scratch.base) (childPC base .request_match) (sitePC base 41) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold request_matchCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold request_matchCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 4 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold request_matchCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold request_matchCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold request_matchCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 4 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem visit_handoff (item req lookup : Address) (h : Pinned p base l code initial (sitePC base 73) s) :
    Handoff p base l code initial s (nodes_recordCall s base l.scratch.base item req lookup) (childPC base .nodes_record) (sitePC base 93) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold nodes_recordCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 19 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold nodes_recordCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 19 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold nodes_recordCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold nodes_recordCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 19 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold nodes_recordCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 19 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 19 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem retire_handoff (h : Pinned p base l code initial (sitePC base 106) s) :
    Handoff p base l code initial s (request_endCall s base l.scratch.base (record l (indexOf i)).base) (childPC base .request_end) (sitePC base 110) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold request_endCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold request_endCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 3 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold request_endCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold request_endCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold request_endCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

end Discv5.OnNodes.RISCV64
