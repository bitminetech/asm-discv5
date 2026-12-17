import ImportedProofs.Discv5OnPong.RISCV64Leaf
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

theorem seqField_handoff (h : Pinned p base l code initial (sitePC base 18) s) :
    Handoff p base l code initial s (msg_fieldCall s base) (childPC base .msg_field) (sitePC base 20) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold msg_fieldCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold msg_fieldCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold msg_fieldCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold msg_fieldCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold msg_fieldCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem seqItem_handoff (h : Pinned p base l code initial (sitePC base 20) s) :
    Handoff p base l code initial s (item_uintCall s base (field l i.query 1) l.scratch.base) (childPC base .item_uint) (sitePC base 23) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold item_uintCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold item_uintCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold item_uintCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold item_uintCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold item_uintCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem loadId_handoff (h : Pinned p base l code initial (sitePC base 25) s) :
    Handoff p base l code initial s (load_beCall s base l.scratch.base) (childPC base .load_be) (sitePC base 28) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold load_beCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold load_beCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold load_beCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold load_beCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold load_beCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem loadId_regs (ret : Returned (load_beCall s base l.scratch.base) t) :
    t.regs.get? .x18 = s.regs.get? .x18 := by
  · have eq : t.regs.get? .x18 = (load_beCall s base l.scratch.base).regs.get? .x18 := ret.saved 3 (by decide)
    rw [eq]
    simp (disch := decide) only [load_beCall,called,advanceData,read_put_other]

theorem identify_handoff (h : Pinned p base l code initial (sitePC base 28) s) :
    Handoff p base l code initial s (request_matchCall s base (identifier i) l.scratch.base) (childPC base .request_match) (sitePC base 33) := by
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

theorem identify_regs (ret : Returned (request_matchCall s base (identifier i) l.scratch.base) t) :
    t.regs.get? .x18 = s.regs.get? .x18 := by
  · have eq : t.regs.get? .x18 = (request_matchCall s base (identifier i) l.scratch.base).regs.get? .x18 := ret.saved 3 (by decide)
    rw [eq]
    simp (disch := decide) only [request_matchCall,called,advanceData,read_put_other]

theorem ipField_handoff (h : Pinned p base l code initial (sitePC base 35) s) :
    Handoff p base l code initial s (msg_field_4Call s base l.scratch.base) (childPC base .msg_field) (sitePC base 38) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold msg_field_4Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold msg_field_4Call called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold msg_field_4Call called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold msg_field_4Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold msg_field_4Call called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem ipField_regs (ret : Returned (msg_field_4Call s base l.scratch.base) t) :
    t.regs.get? .x18 = s.regs.get? .x18 ∧
    t.regs.get? .x9 = s.regs.get? .x9 := by
  refine ⟨?_,?_⟩
  · have eq : t.regs.get? .x18 = (msg_field_4Call s base l.scratch.base).regs.get? .x18 := ret.saved 3 (by decide)
    rw [eq]
    simp (disch := decide) only [msg_field_4Call,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x9 = (msg_field_4Call s base l.scratch.base).regs.get? .x9 := ret.saved 2 (by decide)
    rw [eq]
    simp (disch := decide) only [msg_field_4Call,called,advanceData,read_put_other]

end Discv5.OnPong.RISCV64
