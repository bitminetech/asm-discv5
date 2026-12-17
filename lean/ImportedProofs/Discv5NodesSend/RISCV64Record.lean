import ImportedProofs.Discv5NodesSend.Lease
import ImportedProofs.Discv5NodesSend.RISCV64Writer

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {rec : Record}

structure RecordMapping (p : Placement) (s : Machine) : Prop where
  environment : Discv5.Model.ResultRecord.RISCV64.ReplayEnvironment (view p s) s (Discv5.Model.ResultRecord.RISCV64.pc s) (Discv5.Requirements.ResultRecord.RISCV64.contextExtent s) (Discv5.Requirements.ResultRecord.RISCV64.recordExtent (view p s) s)
  returnAligned : Sail.BitVec.access (Discv5.Model.ResultRecord.RISCV64.link s) 0 = 0#1
  returnExecutable : (view p s).executable (Discv5.Model.ResultRecord.RISCV64.link s)
  returnOutside : ∀ site ∈ Discv5.Model.ResultRecord.RISCV64.sites, Discv5.Model.ResultRecord.RISCV64.link s ≠ Discv5.Model.ResultRecord.RISCV64.pc s + BitVec.ofNat 64 site.offset
  slotAligned : Discv5.Model.ResultRecord.RISCV64.selected s ≠ 0#64 → (Discv5.Model.ResultRecord.RISCV64.selected s).toNat % 8 = 0

structure RecordArgs (p : Placement) (l : Layout) (rec : Record) (s : Machine) : Prop extends AtChild l s where
  work : Discv5.Model.ResultRecord.RISCV64.scratch s = l.scratch.base
  selector : Discv5.Model.ResultRecord.RISCV64.selected s = rec.selector
  lease : Lease l (ramView p s) rec
  pc : s.regs.get? .PC = some (Discv5.Model.ResultRecord.RISCV64.pc s)
  scratch : s.regs.get? .x10 = some (Discv5.Model.ResultRecord.RISCV64.scratch s)
  index : s.regs.get? .x11 = some (Discv5.Model.ResultRecord.RISCV64.selected s)
  back : s.regs.get? .x1 = some (Discv5.Model.ResultRecord.RISCV64.link s)

namespace RecordArgs
variable (h : RecordArgs p l rec s)
include h

theorem state : Discv5.Model.ResultRecord.RISCV64.stateBase (view p s) s = l.state := by
  rw [Discv5.Model.ResultRecord.RISCV64.stateBase,h.work,← view_word]
  exact h.lease.state

theorem pair : Discv5.Model.ResultRecord.RISCV64.outcome (view p s) s = (rec.ptr l,rec.size) := by
  rw [Discv5.Model.ResultRecord.RISCV64.outcome,h.work,h.selector]
  have same : (fun a => mappedBytes (view p s) a 8) = (ramView p s).read64 := by
    funext a
    exact (view_word _ _ _).symm
  rw [same]
  exact h.lease.pair

theorem enter (g : Space l i r code) (m : RecordMapping p s) :
    Discv5.Requirements.ResultRecord.RISCV64.Entry (view p s) s := by
  refine ⟨m.environment,h.pc,h.scratch,h.index,h.back,⟨_,h.known,h.align g⟩,m.returnAligned,
    m.returnExecutable,m.returnOutside,?_,?_,?_,?_,m.slotAligned,?_,?_⟩
  · intro z
    rw [Discv5.Requirements.ResultRecord.RISCV64.contextExtent,if_pos z,h.work]
    exact (Lease.localValid g.inner.valid).1
  · unfold Discv5.Requirements.ResultRecord.RISCV64.recordExtent
    split
    · rw [Discv5.Requirements.ResultRecord.RISCV64.stateExtent,h.state]
      exact (Lease.localValid g.inner.valid).2
    · rename_i nz
      rw [Discv5.Requirements.ResultRecord.RISCV64.slotExtent,h.selector]
      exact (h.lease.slot (h.selector ▸ nz)).1
  · intro _
    rw [h.work]
    exact g.inner.valid.scratch.2
  · intro _
    rw [h.state]
    exact g.inner.valid.state.2
  · intro z
    rw [h.state,← view_word]
    exact h.lease.localLength (h.selector ▸ z)
  · intro nz
    rw [h.selector,← view_word]
    exact h.lease.slotLength (h.selector ▸ nz)

theorem returned {xs} (entry : Discv5.Requirements.ResultRecord.RISCV64.Entry (view p s) s)
    (run : Discv5.Requirements.ResultRecord.RISCV64.Completed s t xs) :
    t.regs.get? .x10 = some (rec.ptr l) ∧ t.regs.get? .x11 = some rec.size := by
  have eq := links.record.reference (view p s) s t xs entry run
  rw [Discv5.Requirements.ResultRecord.RISCV64.expectedPair,h.pair] at eq
  exact Prod.mk.inj eq

end RecordArgs
end Discv5.NodesSend.RISCV64
