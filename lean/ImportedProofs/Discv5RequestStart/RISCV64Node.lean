import ImportedProofs.Discv5RequestDispatch.Edit
import ImportedProofs.Discv5RequestDispatch.RISCV64Transfer
import ImportedProofs.Discv5RequestStart.RISCV64Transit
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


theorem node_frame (base : Address) (p : Placement) (q : Word) (_g : Space l i code) (_h : Holding l j s) :
    Reply.CallFrame l code (ramView p s) (ramView p (nodeCall s base (record l j.val).base q)) :=
  fun _ _ _ => rfl

theorem node_args (base : Address) (h : Holding l j s) (q : Word) :
    CopyArgs l (record l j.val).base q 104 (nodeCall s base (record l j.val).base q) := by
  have a10 : (nodeCall s base (record l j.val).base q).regs.get? .x10 = some (record l j.val).base := by
    unfold nodeCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have a11 : (nodeCall s base (record l j.val).base q).regs.get? .x11 = some q := by
    unfold nodeCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have a12 : (nodeCall s base (record l j.val).base q).regs.get? .x12 = some 104 := by
    unfold nodeCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have a1 : (nodeCall s base (record l j.val).base q).regs.get? .x1 = some (sitePC base 38) := by
    unfold nodeCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have a2 : (nodeCall s base (record l j.val).base q).regs.get? .x2 = some l.sp := by
    unfold nodeCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.sp
  refine ⟨h.arch,a2,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Copy.RISCV64.pointer,Copy.RISCV64.sourcePointer,Copy.RISCV64.count,
    Copy.RISCV64.link,a10,a11,a12,a1,Option.getD_some]
  rfl

theorem node_entry (g : Space l i code) (h : Holding l j s) (d : Transfer l (record l j.val).base q 104)
    (host : CopyMapping p (childPC base .copy) (nodeCall s base (record l j.val).base q) code) :
    Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) (nodeCall s base (record l j.val).base q) ∧
    CopyArgs l (record l j.val).base q 104 (nodeCall s base (record l j.val).base q) :=
  let a := node_args base h q
  ⟨a.enter d g host (read_put _ _ _),a⟩

theorem node_return {xs} (en : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) (nodeCall s base (record l j.val).base q))
    (run : Copy.RISCV64.Call (childPC base .copy) (nodeCall s base (record l j.val).base q) t xs) :
    Resumed s t (sitePC base 38) := by
  have abi := RISCV64.discv5_copy.equal.abi (MsgFinish.RISCV64.layout p) (childPC base .copy) (nodeCall s base (record l j.val).base q) t xs en run
  have ra : (nodeCall s base (record l j.val).base q).regs.get? .x1 = some (sitePC base 38) := by
    unfold nodeCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have linkAt : Copy.RISCV64.link (nodeCall s base (record l j.val).base q) = (sitePC base 38) := by rw [Copy.RISCV64.link,ra]; rfl
  have reg := abi.1.protectedRegisters
  refine ⟨abi.2.2.trans (congrArg some linkAt),abi.2.1.trans ?_,?_,
    Prod.ext ((reg .x3 (by decide)).trans ?_) ((reg .x4 (by decide)).trans ?_),
    ⟨_,(reg .x1 (by decide)).trans ra⟩⟩
  · unfold nodeCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro k lo hi
    have cases' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine (reg .x8 (by decide)).trans ?_
      unfold nodeCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x9 (by decide)).trans ?_
      unfold nodeCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x18 (by decide)).trans ?_
      unfold nodeCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x19 (by decide)).trans ?_
      unfold nodeCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x20 (by decide)).trans ?_
      unfold nodeCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x21 (by decide)).trans ?_
      unfold nodeCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x22 (by decide)).trans ?_
      unfold nodeCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x23 (by decide)).trans ?_
      unfold nodeCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x24 (by decide)).trans ?_
      unfold nodeCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x25 (by decide)).trans ?_
      unfold nodeCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x26 (by decide)).trans ?_
      unfold nodeCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x27 (by decide)).trans ?_
      unfold nodeCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
  all_goals
    unfold nodeCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rfl

end Discv5.RequestStart.RISCV64
