import ImportedProofs.Discv5RequestDispatch.Edit
import ImportedProofs.Discv5RequestDispatch.RISCV64Transfer
import ImportedProofs.Discv5RequestsResend.RISCV64Transit
noncomputable section

namespace Discv5.RequestsResend.RISCV64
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


theorem nonce_frame (base : Address) (p : Placement) (_g : Space l i code) (_h : Holding l j s) :
    Reply.CallFrame l code (ramView p s) (ramView p (nonceCall s base l.nonce.base (record l j.val).base)) :=
  fun _ _ _ => rfl

theorem nonce_args (base : Address) (h : Holding l j s) :
    CopyArgs l ((record l j.val).base+112) l.nonce.base 12 (nonceCall s base l.nonce.base (record l j.val).base) := by
  have a10 : (nonceCall s base l.nonce.base (record l j.val).base).regs.get? .x10 = some ((record l j.val).base+112) := by
    unfold nonceCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have a11 : (nonceCall s base l.nonce.base (record l j.val).base).regs.get? .x11 = some l.nonce.base := by
    unfold nonceCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have a12 : (nonceCall s base l.nonce.base (record l j.val).base).regs.get? .x12 = some 12 := by
    unfold nonceCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have a1 : (nonceCall s base l.nonce.base (record l j.val).base).regs.get? .x1 = some (sitePC base 46) := by
    unfold nonceCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have a2 : (nonceCall s base l.nonce.base (record l j.val).base).regs.get? .x2 = some l.sp := by
    unfold nonceCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact h.sp
  refine ⟨h.arch,a2,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [Copy.RISCV64.pointer,Copy.RISCV64.sourcePointer,Copy.RISCV64.count,
    Copy.RISCV64.link,a10,a11,a12,a1,Option.getD_some]
  rfl

theorem nonce_entry (g : Space l i code) (h : Holding l j s)
    (host : CopyMapping p (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base) code) :
    Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base) ∧
    CopyArgs l ((record l j.val).base+112) l.nonce.base 12 (nonceCall s base l.nonce.base (record l j.val).base) :=
  let a := nonce_args base h
  ⟨a.enter (nonce_transfer g j) g host (read_put _ _ _),a⟩

theorem nonce_return {xs} (en : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base))
    (run : Copy.RISCV64.Call (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base) t xs) :
    Resumed s t (sitePC base 46) := by
  have abi := RISCV64.discv5_copy.equal.abi (MsgFinish.RISCV64.layout p) (childPC base .copy) (nonceCall s base l.nonce.base (record l j.val).base) t xs en run
  have ra : (nonceCall s base l.nonce.base (record l j.val).base).regs.get? .x1 = some (sitePC base 46) := by
    unfold nonceCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have linkAt : Copy.RISCV64.link (nonceCall s base l.nonce.base (record l j.val).base) = (sitePC base 46) := by rw [Copy.RISCV64.link,ra]; rfl
  have reg := abi.1.protectedRegisters
  refine ⟨abi.2.2.trans (congrArg some linkAt),abi.2.1.trans ?_,?_,
    Prod.ext ((reg .x3 (by decide)).trans ?_) ((reg .x4 (by decide)).trans ?_),
    ⟨_,(reg .x1 (by decide)).trans ra⟩⟩
  · unfold nonceCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
  · intro k lo hi
    have cases' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · refine (reg .x8 (by decide)).trans ?_
      unfold nonceCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x9 (by decide)).trans ?_
      unfold nonceCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x18 (by decide)).trans ?_
      unfold nonceCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x19 (by decide)).trans ?_
      unfold nonceCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x20 (by decide)).trans ?_
      unfold nonceCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x21 (by decide)).trans ?_
      unfold nonceCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x22 (by decide)).trans ?_
      unfold nonceCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x23 (by decide)).trans ?_
      unfold nonceCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x24 (by decide)).trans ?_
      unfold nonceCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x25 (by decide)).trans ?_
      unfold nonceCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x26 (by decide)).trans ?_
      unfold nonceCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
    · refine (reg .x27 (by decide)).trans ?_
      unfold nonceCall called advanceData
      repeat rw [read_put_other _ _ _ _ (by decide)]
      rfl
  all_goals
    unfold nonceCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rfl

end Discv5.RequestsResend.RISCV64
