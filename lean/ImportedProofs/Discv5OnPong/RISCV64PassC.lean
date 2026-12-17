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

theorem copyId_handoff (h : Pinned p base l code initial (sitePC base 78) s) :
    Handoff p base l code initial s (copy_9Call s base (slot l d).base l.scratch.base) (childPC base .copy) (sitePC base 82) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold copy_9Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold copy_9Call called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 3 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold copy_9Call called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold copy_9Call called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold copy_9Call called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 3 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem copyId_regs (ret : Returned (copy_9Call s base (slot l d).base l.scratch.base) t) :
    t.regs.get? .x18 = s.regs.get? .x18 ∧
    t.regs.get? .x9 = s.regs.get? .x9 := by
  refine ⟨?_,?_⟩
  · have eq : t.regs.get? .x18 = (copy_9Call s base (slot l d).base l.scratch.base).regs.get? .x18 := ret.saved 3 (by decide)
    rw [eq]
    simp (disch := decide) only [copy_9Call,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x9 = (copy_9Call s base (slot l d).base l.scratch.base).regs.get? .x9 := ret.saved 2 (by decide)
    rw [eq]
    simp (disch := decide) only [copy_9Call,called,advanceData,read_put_other]

theorem retire_handoff (h : Pinned p base l code initial (sitePC base 82) s) :
    Handoff p base l code initial s (request_endCall s base l.scratch.base (record l (indexOf i)).base) (childPC base .request_end) (sitePC base 86) := by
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

theorem retire_regs (ret : Returned (request_endCall s base l.scratch.base (record l (indexOf i)).base) t) :
    t.regs.get? .x18 = s.regs.get? .x18 ∧
    t.regs.get? .x9 = s.regs.get? .x9 := by
  refine ⟨?_,?_⟩
  · have eq : t.regs.get? .x18 = (request_endCall s base l.scratch.base (record l (indexOf i)).base).regs.get? .x18 := ret.saved 3 (by decide)
    rw [eq]
    simp (disch := decide) only [request_endCall,called,advanceData,read_put_other]
  · have eq : t.regs.get? .x9 = (request_endCall s base l.scratch.base (record l (indexOf i)).base).regs.get? .x9 := ret.saved 2 (by decide)
    rw [eq]
    simp (disch := decide) only [request_endCall,called,advanceData,read_put_other]

theorem find_handoff (h : Pinned p base l code initial (sitePC base 86) s) :
    Handoff p base l code initial s (node_findCall s base l.scratch.base (record l (indexOf i)).base) (childPC base .node_find) (sitePC base 89) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold node_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold node_findCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 2 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold node_findCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold node_findCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold node_findCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 2 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

theorem find_regs (ret : Returned (node_findCall s base l.scratch.base (record l (indexOf i)).base) t) :
    t.regs.get? .x18 = s.regs.get? .x18 := by
  · have eq : t.regs.get? .x18 = (node_findCall s base l.scratch.base (record l (indexOf i)).base).regs.get? .x18 := ret.saved 3 (by decide)
    rw [eq]
    simp (disch := decide) only [node_findCall,called,advanceData,read_put_other]

theorem request_handoff (h : Pinned p base l code initial (sitePC base 93) s) :
    Handoff p base l code initial s (request_startCall s base l.scratch.base (member l (peerOf i))) (childPC base .request_start) (sitePC base 99) := by
  refine ⟨⟨?_,?_⟩,read_put _ _ _,?_,fun _ _ => rfl,?_,?_,h.frame⟩
  · unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 5 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.sp
  · unfold request_startCall called
    iterate 3 refine Known.putReg ?_ _ _
    iterate 5 refine Known.advance ?_ _ _ _
    exact h.live
  · unfold request_startCall called link
    rw [read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold request_startCall called
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 5 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.work
  · unfold request_startCall called fixedRegs
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 5 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    iterate 5 rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact h.fixed

end Discv5.OnPong.RISCV64
