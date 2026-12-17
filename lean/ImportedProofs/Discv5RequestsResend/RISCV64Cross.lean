import ImportedProofs.Discv5RequestsResend.RISCV64Holding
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

structure Resumed (s t : Machine) (pc : Address) : Prop where
  pc : t.regs.get? .PC = some pc
  sp : t.regs.get? .x2 = s.regs.get? .x2
  saved : ∀ k, 1 ≤ k → k < 13 → savedGpr t k = savedGpr s k
  fixed : fixedRegs t = fixedRegs s
  link : ∃ w, t.regs.get? .x1 = some w

theorem Resumed.holds {pc : Address} (back : Resumed s t pc) (h : Holding l j s) : Holding l j t := by
  have work : t.regs.get? .x26 = s.regs.get? .x26 := back.saved 11 (by decide) (by decide)
  have ptr : t.regs.get? .x18 = s.regs.get? .x18 := back.saved 3 (by decide) (by decide)
  refine ⟨h.arch,back.sp.trans h.sp,work.trans h.work,ptr.trans h.slot,h.scratchAligned,h.stateAligned,?_⟩
  intro k hk
  cases k with
  | zero => exact back.link
  | succ k => rw [back.saved _ (by omega) hk]; exact h.saved _ hk

theorem message_fixed (base : Address) (l : Layout) (j : Fin 32) (t : Machine) :
    fixedRegs (messageCall t base l.scratch.base (record l j.val).base) = fixedRegs t := by
  unfold fixedRegs messageCall called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem message_return {xs} (en : RequestMessage.RISCV64.Entry p (messageCall s base l.scratch.base (record l j.val).base) (childPC base .message))
    (run : RequestMessage.RISCV64.Completed (childPC base .message) (messageCall s base l.scratch.base (record l j.val).base) t xs) :
    Resumed s t (sitePC base 38) := by
  have abi := RISCV64.discv5_request_message.equal.abi p (messageCall s base l.scratch.base (record l j.val).base) (childPC base .message) t xs en run
  have ra : (messageCall s base l.scratch.base (record l j.val).base).regs.get? .x1 = some (sitePC base 38) := by
    unfold messageCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have linkAt : link (messageCall s base l.scratch.base (record l j.val).base) = (sitePC base 38) := by rw [link,ra]; rfl
  refine ⟨abi.1.trans (congrArg some linkAt),abi.2.1.trans (keep_message base l j s .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),?_,
    (fixed_message en run).trans (message_fixed base l j s),?_⟩
  · intro k lo hi
    rw [abi.2.2.1 k hi]
    have cases' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact keep_message base l j s .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_message base l j s .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_message base l j s .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_message base l j s .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_message base l j s .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_message base l j s .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_message base l j s .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_message base l j s .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_message base l j s .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_message base l j s .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_message base l j s .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_message base l j s .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨(sitePC base 38),(abi.2.2.1 0 (by decide)).trans ra⟩

theorem send_fixed (base : Address) (l : Layout) (j : Fin 32) (t : Machine) :
    fixedRegs (sendCall t base l.scratch.base (record l j.val).base) = fixedRegs t := by
  unfold fixedRegs sendCall called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem send_return (out : SendMessage.RISCV64.Returned l (sendCall s base l.scratch.base (record l j.val).base) t) :
    Resumed s t (sitePC base 42) := by
  have ra : (sendCall s base l.scratch.base (record l j.val).base).regs.get? .x1 = some (sitePC base 42) := by
    unfold sendCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have linkAt : link (sendCall s base l.scratch.base (record l j.val).base) = (sitePC base 42) := by rw [link,ra]; rfl
  refine ⟨out.pc.trans (congrArg some linkAt),out.sp.trans (keep_send base l j s .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),?_,
    (out.fixed).trans (send_fixed base l j s),?_⟩
  · intro k lo hi
    rw [out.saved k hi]
    have cases' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact keep_send base l j s .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_send base l j s .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_send base l j s .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_send base l j s .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_send base l j s .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_send base l j s .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_send base l j s .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_send base l j s .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_send base l j s .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_send base l j s .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_send base l j s .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact keep_send base l j s .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ⟨(sitePC base 42),(out.saved 0 (by decide)).trans ra⟩

end Discv5.RequestsResend.RISCV64
