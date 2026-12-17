import ImportedProofs.Discv5RequestStart.RISCV64Clear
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


theorem clear_return {xs} (en : Zero.RISCV64.Entry (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) (clearCall s base (record l j.val).base))
    (run : Zero.RISCV64.Completed (childPC base .zero) (clearCall s base (record l j.val).base) t xs) :
    Resumed s t (sitePC base 34) := by
  have abi := RISCV64.discv5_zero.equal.abi (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) (clearCall s base (record l j.val).base) t xs en run
  have ra : (clearCall s base (record l j.val).base).regs.get? .x1 = some (sitePC base 34) := by
    unfold clearCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have linkAt : StoreBE.RISCV64.link (clearCall s base (record l j.val).base) = (sitePC base 34) := by rw [StoreBE.RISCV64.link,ra]; rfl
  have reg := abi.1.regs
  refine ⟨abi.2.trans (congrArg some linkAt),(reg .x2 (by decide)).trans ?_,?_,
    Prod.ext ((reg .x3 (by decide)).trans ?_) ((reg .x4 (by decide)).trans ?_),
    ⟨_,(reg .x1 (by decide)).trans ra⟩⟩
  · unfold clearCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro k lo hi
    have cases' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine (reg .x8 (by decide)).trans ?_
      unfold clearCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x9 (by decide)).trans ?_
      unfold clearCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x18 (by decide)).trans ?_
      unfold clearCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x19 (by decide)).trans ?_
      unfold clearCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x20 (by decide)).trans ?_
      unfold clearCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x21 (by decide)).trans ?_
      unfold clearCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x22 (by decide)).trans ?_
      unfold clearCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x23 (by decide)).trans ?_
      unfold clearCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x24 (by decide)).trans ?_
      unfold clearCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x25 (by decide)).trans ?_
      unfold clearCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x26 (by decide)).trans ?_
      unfold clearCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x27 (by decide)).trans ?_
      unfold clearCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
  all_goals
    unfold clearCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rfl

theorem cleared {xs} (g : Space l i code) (h : Holding l j s) (unique : Reply.RISCV64.Unique p l code)
    (en : Zero.RISCV64.Entry (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) (clearCall s base (record l j.val).base)) (run : Zero.RISCV64.Completed (childPC base .zero) (clearCall s base (record l j.val).base) t xs) :
    Resumed s t (sitePC base 34) ∧ Holding l j t ∧ Cleared l code j (ramView p s) (ramView p t) := by
  have back := clear_return en run
  have push := clear_frame base p g h
  have written := (RISCV64.discv5_zero.equal.reference (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) (clearCall s base (record l j.val).base) t xs en run).2
  refine ⟨back,back.holds h,?_,?_⟩
  · have safe := (RISCV64.discv5_zero.equal.memorySafety (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) (clearCall s base (record l j.val).base) t xs en run).2.2
    intro x hit stack miss
    obtain ⟨ptr,size⟩ := clear_dest base h
    have outside := safe (p.physical x).toNat (by
      rintro ⟨k,hk,eq⟩
      rw [Zero.RISCV64.output] at hk
      change k < (Zero.RISCV64.count (clearCall s base (record l j.val).base)).toNat at hk
      rw [size] at hk
      rw [ptr] at eq
      have a := record_inside g.valid j.isLt
      have b := byte_in a.1 (k := k) hk
      have same := unique _ _ hit (g.data (.inl (a.2 _ b))).1 (BitVec.eq_of_toNat_eq eq)
      exact miss (same.symm ▸ b))
    exact (congrArg (fun z : Option (BitVec 8) => z.getD 0) outside).trans (push _ hit stack)
  · intro x hit
    obtain ⟨ptr,size⟩ := clear_dest base h
    have a := written x (by rw [Zero.RISCV64.output,ptr,size]; exact hit)
    rw [ptr,size,Zero.reference,if_pos (show (record l j.val).base.toNat ≤ x.toNat ∧ x.toNat < (record l j.val).base.toNat + 152 from hit)] at a
    exact a

theorem node_written {xs} {before : Arm64.Memory} (g : Space l i code) (h : Holding l j s)
    (src : Source l code q) (out : Cleared l code j before (ramView p s)) (unique : Reply.RISCV64.Unique p l code)
    (args : CopyArgs l (record l j.val).base q 104 (nodeCall s base (record l j.val).base q))
    (en : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) (nodeCall s base (record l j.val).base q)) (run : Copy.RISCV64.Call (childPC base .copy) (nodeCall s base (record l j.val).base q) t xs) :
    Resumed s t (sitePC base 38) ∧ Holding l j t ∧
    Prepared l code j q before (ramView p t) := by
  have push := node_frame base p q g h
  have copy := args.effect (code := code) (src.transfer g.valid j) unique en run
  have back := node_return en run
  exact ⟨back,back.holds h,prepare g src out push copy⟩

end Discv5.RequestStart.RISCV64
