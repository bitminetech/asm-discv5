import ImportedProofs.Discv5LookupStart.Prepare
import ImportedProofs.Discv5LookupStart.RISCV64Stride
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem set_active (o : Start p base l i book d code initial)
    (h : Selected p base l code initial k (sitePC base 38) s)
    (data : Prepared l i book d code k (lookupArea l k).base (ramView p s))
    (guard : Guard p base initial s)
    (grant : Bucket.RISCV64.OrdinaryWordWrite (put (advanceData s (sitePC base 39) .x5 1) .nextPC (fallPC base 39))
      ((lookupArea l k).base+32) (p.physical ((lookupArea l k).base+32)))
    (aligned : ((lookupArea l k).base+32).toNat % 8 = 0)
    (map : Mapped p l (reserve l code) ((lookupArea l k).base+32) 8) :
    let t := activate p base (lookupArea l k).base s
    BodyReplay base (link initial) s (activateTrace base (lookupArea l k).base) t ∧
      Selected p base l code initial k (sitePC base 40) t ∧
      Scanned l i book d (reserve l code) k 0 (ramView p t) := by
  let t := activate p base (lookupArea l k).base s
  have cell := active_inside o.space.valid k
  have path := activate_run guard h.pc h.loc grant aligned
  have write : Store l (reserve l code) (ramView p s) (ramView p t) ((lookupArea l k).base+32) 8 1 :=
    RequestDispatch.RISCV64.store8 s ((lookupArea l k).base+32) 1 map
  have same := (write.edit cell.1).text o.space cell
  have carry : Carry s t := by
    apply ((Carry.refl s).advance (sitePC base 39) .x5 1 (.inl rfl)).store (fallPC base 39)
    rfl
  have reg := carry.reg
  have kept : Pinned p base l code initial (sitePC base 40) t := by
    refine ⟨?_,(reg .x2 (by decide) (by decide) (by decide) (by decide)).trans h.sp,(reg .x26 (by decide) (by decide) (by decide) (by decide)).trans h.work,
      carry.fixed.trans h.fixed,carry.known h.live,?_,(reg .x9 (by decide) (by decide) (by decide) (by decide)).trans h.target⟩
    · unfold t activate storedWord
      rw [read_put,fallPC,pc_add base 39 40 _ rfl]
    intro q hit
    exact (same q (.inl (.inl hit))).trans (h.frame q hit)
  exact ⟨path,⟨kept,(reg .x18 (by decide) (by decide) (by decide) (by decide)).trans h.loc⟩,data.activate write⟩

end Discv5.LookupStart.RISCV64
