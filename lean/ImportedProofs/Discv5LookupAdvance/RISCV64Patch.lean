import ImportedProofs.Discv5LookupAdvance.Preserve
import ImportedProofs.Discv5LookupAdvance.RISCV64Exit
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

theorem clear_active (o : Start p base l i peers d code initial)
    (h : Pinned p base l i code initial (sitePC base 71) s)
    (closing : Closing l i d code (ramView p initial) (ramView p s))
    (guard : Guard p base initial s)
    (grant : OrdinaryWordWrite (put s .nextPC (fallPC base 71))
      ((lookupArea l i.lookup).base+32) (p.physical ((lookupArea l i.lookup).base+32)))
    (aligned : ((lookupArea l i.lookup).base+32).toNat % 8 = 0)
    (map : Mapped p l (loan l code) ((lookupArea l i.lookup).base+32) 8) :
    let t := deactivate p base (lookupArea l i.lookup).base s
    BodyReplay base (link initial) s (deactivateTrace base (lookupArea l i.lookup).base) t ∧
      Pinned p base l i code initial (sitePC base 72) t ∧
      Emitting l i d code (ramView p initial) (ramView p t) ∧
      KeepQueue l (ramView p s) (ramView p t) := by
  let t := deactivate p base (lookupArea l i.lookup).base s
  have cell : SendMessage.Within (activeField l i.lookup) l.stateArea := by
    have area := lookup_inside o.space.valid i.lookup
    exact (active_inside o.space.valid i.lookup).trans area
  have path := deactivate_run guard h.pc h.lookup grant aligned
  have write : Closed l code i.lookup (ramView p s) (ramView p t) :=
    RequestDispatch.RISCV64.store8 s ((lookupArea l i.lookup).base+32) 0 map
  have same := (Closed.change write o.space).text o.space cell
  have carry : Carry s t := by
    apply ((Carry.refl s)).store (fallPC base 71)
    rfl
  have reg := carry.reg
  have kept : Pinned p base l i code initial (sitePC base 72) t := by
    refine ⟨?_,(reg .x2 (by decide) (by decide) (by decide) (by decide)).trans h.sp,(reg .x26 (by decide) (by decide) (by decide) (by decide)).trans h.work,
      carry.fixed.trans h.fixed,carry.known h.live,?_,(reg .x9 (by decide) (by decide) (by decide) (by decide)).trans h.lookup⟩
    · unfold t deactivate storedWord
      rw [read_put,fallPC,pc_add base 71 72 _ rfl]
    intro q hit
    exact (same q (.inl hit)).trans (h.frame q hit)
  exact ⟨path,kept,closing.clear write,edit_queue o.space (write.change o.space) cell⟩

theorem set_pending (o : Start p base l i peers d code initial)
    (h : Focus p base l i code initial j progress (sitePC base 62) s)
    (guard : Guard p base initial s)
    (grant : OrdinaryWordWrite (put (advanceData s (sitePC base 63) .x5 1) .nextPC (fallPC base 63))
      ((candidateArea l i.lookup j).base+104) (p.physical ((candidateArea l i.lookup j).base+104)))
    (aligned : ((candidateArea l i.lookup j).base+104).toNat % 8 = 0)
    (map : Mapped p l (loan l code) ((candidateArea l i.lookup j).base+104) 8) :
    let t := markPending p base (candidateArea l i.lookup j).base s
    BodyReplay base (link initial) s (markPendingTrace base (candidateArea l i.lookup j).base) t ∧
      Searching p base l i code initial j.val progress (sitePC base 64) t ∧
      Marked l (loan l code) i.lookup j (ramView p s) (ramView p t) := by
  let t := markPending p base (candidateArea l i.lookup j).base s
  have cell : SendMessage.Within (flagArea l i.lookup j) l.stateArea := by
    have area := lookup_inside o.space.valid i.lookup
    exact (flag_in j area.1).trans area
  have path := markPending_run guard h.pc h.atNode grant aligned
  have write : Marked l (loan l code) i.lookup j (ramView p s) (ramView p t) :=
    RequestDispatch.RISCV64.store8 s ((candidateArea l i.lookup j).base+104) 1 map
  have same := (Marked.change write o.space).text o.space cell
  have carry : Carry s t := by
    apply ((Carry.refl s).advance (sitePC base 63) .x5 1 (.inl rfl)).store (fallPC base 63)
    rfl
  have reg := carry.reg
  have kept : Pinned p base l i code initial (sitePC base 64) t := by
    refine ⟨?_,(reg .x2 (by decide) (by decide) (by decide) (by decide)).trans h.sp,(reg .x26 (by decide) (by decide) (by decide) (by decide)).trans h.work,
      carry.fixed.trans h.fixed,carry.known h.live,?_,(reg .x9 (by decide) (by decide) (by decide) (by decide)).trans h.lookup⟩
    · unfold t markPending storedWord
      rw [read_put,fallPC,pc_add base 63 64 _ rfl]
    intro q hit
    exact (same q (.inl hit)).trans (h.frame q hit)
  exact ⟨path,⟨⟨kept,(reg .x22 (by decide) (by decide) (by decide) (by decide)).trans h.tag⟩,
    (reg .x19 (by decide) (by decide) (by decide) (by decide)).trans h.posReg,(reg .x18 (by decide) (by decide) (by decide) (by decide)).trans h.totalReg,
    (reg .x21 (by decide) (by decide) (by decide) (by decide)).trans h.heldReg⟩,write⟩

end Discv5.LookupAdvance.RISCV64
