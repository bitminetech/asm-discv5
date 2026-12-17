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

theorem portField_handoff (h : Pinned p base l code initial (sitePC base 48) s) :
    Handoff p base l code initial s (msg_field_5Call s base l.scratch.base) (childPC base .msg_field) (sitePC base 51) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold msg_field_5Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold msg_field_5Call called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold msg_field_5Call called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold msg_field_5Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold msg_field_5Call called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem portField_regs (ret : Returned (msg_field_5Call s base l.scratch.base) t) :
    t.regs.get? .x18 = s.regs.get? .x18 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x21 = s.regs.get? .x21 ∧
    t.regs.get? .x22 = s.regs.get? .x22 := by
  refine ⟨?_,?_,?_,?_⟩
  · have eq : t.regs.get? .x18 = (msg_field_5Call s base l.scratch.base).regs.get? .x18 := ret.saved 3 (by decide)
    rw [eq]
    simp (disch := decide) only [msg_field_5Call,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x9 = (msg_field_5Call s base l.scratch.base).regs.get? .x9 := ret.saved 2 (by decide)
    rw [eq]
    simp (disch := decide) only [msg_field_5Call,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x21 = (msg_field_5Call s base l.scratch.base).regs.get? .x21 := ret.saved 6 (by decide)
    rw [eq]
    simp (disch := decide) only [msg_field_5Call,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x22 = (msg_field_5Call s base l.scratch.base).regs.get? .x22 := ret.saved 7 (by decide)
    rw [eq]
    simp (disch := decide) only [msg_field_5Call,called,advanceData,read_put_other]

theorem portItem_handoff (h : Pinned p base l code initial (sitePC base 51) s) :
    Handoff p base l code initial s (item_uint_6Call s base (field l i.query 3) l.scratch.base) (childPC base .item_uint) (sitePC base 54) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold item_uint_6Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold item_uint_6Call called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold item_uint_6Call called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold item_uint_6Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold item_uint_6Call called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem portItem_regs (ret : Returned (item_uint_6Call s base (field l i.query 3) l.scratch.base) t) :
    t.regs.get? .x18 = s.regs.get? .x18 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x21 = s.regs.get? .x21 ∧
    t.regs.get? .x22 = s.regs.get? .x22 := by
  refine ⟨?_,?_,?_,?_⟩
  · have eq : t.regs.get? .x18 = (item_uint_6Call s base (field l i.query 3) l.scratch.base).regs.get? .x18 := ret.saved 3 (by decide)
    rw [eq]
    simp (disch := decide) only [item_uint_6Call,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x9 = (item_uint_6Call s base (field l i.query 3) l.scratch.base).regs.get? .x9 := ret.saved 2 (by decide)
    rw [eq]
    simp (disch := decide) only [item_uint_6Call,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x21 = (item_uint_6Call s base (field l i.query 3) l.scratch.base).regs.get? .x21 := ret.saved 6 (by decide)
    rw [eq]
    simp (disch := decide) only [item_uint_6Call,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x22 = (item_uint_6Call s base (field l i.query 3) l.scratch.base).regs.get? .x22 := ret.saved 7 (by decide)
    rw [eq]
    simp (disch := decide) only [item_uint_6Call,called,advanceData,read_put_other]

theorem reserve_handoff (h : Pinned p base l code initial (sitePC base 58) s) :
    Handoff p base l code initial s (actionCall s base l.scratch.base) (childPC base .action) (sitePC base 62) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold actionCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold actionCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 3 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold actionCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold actionCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold actionCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem reserve_regs (ret : Returned (actionCall s base l.scratch.base) t) :
    t.regs.get? .x18 = s.regs.get? .x18 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x21 = s.regs.get? .x21 ∧
    t.regs.get? .x22 = s.regs.get? .x22 ∧
    t.regs.get? .x23 = s.regs.get? .x23 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have eq : t.regs.get? .x18 = (actionCall s base l.scratch.base).regs.get? .x18 := ret.saved 3 (by decide)
    rw [eq]
    simp (disch := decide) only [actionCall,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x9 = (actionCall s base l.scratch.base).regs.get? .x9 := ret.saved 2 (by decide)
    rw [eq]
    simp (disch := decide) only [actionCall,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x21 = (actionCall s base l.scratch.base).regs.get? .x21 := ret.saved 6 (by decide)
    rw [eq]
    simp (disch := decide) only [actionCall,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x22 = (actionCall s base l.scratch.base).regs.get? .x22 := ret.saved 7 (by decide)
    rw [eq]
    simp (disch := decide) only [actionCall,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x23 = (actionCall s base l.scratch.base).regs.get? .x23 := ret.saved 8 (by decide)
    rw [eq]
    simp (disch := decide) only [actionCall,called,advanceData,read_put_other]

theorem copyIP_handoff (h : Pinned p base l code initial (sitePC base 76) s) :
    Handoff p base l code initial s (copyCall s base (BitVec.ofNat 64 (octets i))) (childPC base .copy) (sitePC base 78) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold copyCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 1 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold copyCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold copyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold copyCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 1 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem copyIP_regs (ret : Returned (copyCall s base (BitVec.ofNat 64 (octets i))) t) :
    t.regs.get? .x18 = s.regs.get? .x18 ∧
    t.regs.get? .x9 = s.regs.get? .x9 ∧
    t.regs.get? .x20 = s.regs.get? .x20 := by
  refine ⟨?_,?_,?_⟩
  · have eq : t.regs.get? .x18 = (copyCall s base (BitVec.ofNat 64 (octets i))).regs.get? .x18 := ret.saved 3 (by decide)
    rw [eq]
    simp (disch := decide) only [copyCall,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x9 = (copyCall s base (BitVec.ofNat 64 (octets i))).regs.get? .x9 := ret.saved 2 (by decide)
    rw [eq]
    simp (disch := decide) only [copyCall,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x20 = (copyCall s base (BitVec.ofNat 64 (octets i))).regs.get? .x20 := ret.saved 5 (by decide)
    rw [eq]
    simp (disch := decide) only [copyCall,called,advanceData,read_put_other]

end Discv5.OnPong.RISCV64
