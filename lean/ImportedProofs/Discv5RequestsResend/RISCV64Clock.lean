import ImportedProofs.Discv5RequestsResend.RISCV64Access
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open Reply (upper)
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

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

open SendMessage.RISCV64 (extend_put extend_data extend_word)

theorem Pinned.deadline {now : Address} (o : Start p base l i a code initial)
    (h : Pinned p base l a code initial j.val (sitePC base 46) s)
    (guard : Guard p base initial s)
    (host : (WordRead p (put s .nextPC (fallPC base 46)) (l.scratch.base+24#64) ∧
      OrdinaryWordWrite (put (expiry base now s) .nextPC (fallPC base 48))
        ((record l j.val).base+128#64) (p.physical ((record l j.val).base+128#64))))
    (time : (ramView p s).read64 (l.scratch.base+24) = now) :
    BodyReplay base (link initial) s (deadlineTrace base l.scratch.base (record l j.val).base)
        (refreshed p base (record l j.val).base now s) ∧
    Patch l code (ramView p s) (ramView p (refreshed p base (record l j.val).base now s)) j 128 8 (now+1000) ∧
    Pinned p base l a code initial j.val (sitePC base 49) (refreshed p base (record l j.val).base now s) := by
  have patch := expiry_patch (l := l) (j := j) (code := code) base now s o.space o.linear
  have edit := patch.change o.space (by decide) (by decide)
  have loan := edit.text o.space (record_inside o.space.valid j.isLt)
  refine ⟨?_,patch,?_⟩
  · rw [view_word] at time
    exact deadline_run guard h.pc h.work h.slot host.1 time host.2
      (o.slot_align j 128 8 (by decide) (by decide) (by decide))
  · have regs : Carry s (expiry base now s) := by
      unfold expiry
      apply Carry.advance _ _ _ _ (by decide)
      apply Carry.advance _ _ _ _ (by decide)
      exact .refl _
    apply h.carry _ _ loan (fun ram => extend_put rfl (extend_word (ram.deadline j)
      (extend_put rfl (extend_data rfl (extend_data rfl (.refl _ _))))))
    · exact regs.store (fallPC base 48) rfl
    · rw [← pc_add base 48 49 (BitVec.ofNat 64 (siteAt 48).encoding.width) rfl]; exact read_put _ _ _


end Discv5.RequestsResend.RISCV64
