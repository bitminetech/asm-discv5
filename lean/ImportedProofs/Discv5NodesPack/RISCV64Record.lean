import ImportedProofs.Discv5NodesPack.RISCV64Stream

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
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

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

open NodesSend (Lease)
open NodesSend.RISCV64 (RecordMapping)

structure AtChild (l : Layout) (s : Machine) : Prop where
  arch : l.isa = .riscv64
  sp : (stackPointer s) = level l
  known : s.regs.get? .x2 = some (stackPointer s)

theorem AtChild.align (h : AtChild l s) (g : Space l code) (v : l.Valid i) : (stackPointer s).toNat % 16 = 0 := by
  have width : (Reply.upper l).bytes = 112 := by rw [Reply.upper,h.arch]
  have pre := v.stackAlign
  have link : l.linkBytes = 0 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp,g.level_nat,show (NodesSend.outer l).bytes = (Reply.upper l).bytes from rfl,width]
  omega

variable {rec : Record}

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

theorem enter (g : Space l code) (v : l.Valid i) (m : RecordMapping p s) :
    Discv5.Requirements.ResultRecord.RISCV64.Entry (view p s) s := by
  refine ⟨m.environment,h.pc,h.scratch,h.index,h.back,⟨_,h.known,h.align g v⟩,m.returnAligned,
    m.returnExecutable,m.returnOutside,?_,?_,?_,?_,m.slotAligned,?_,?_⟩
  · intro z
    rw [Discv5.Requirements.ResultRecord.RISCV64.contextExtent,if_pos z,h.work]
    exact (Lease.localValid v).1
  · unfold Discv5.Requirements.ResultRecord.RISCV64.recordExtent
    split
    · rw [Discv5.Requirements.ResultRecord.RISCV64.stateExtent,h.state]
      exact (Lease.localValid v).2
    · rename_i nz
      rw [Discv5.Requirements.ResultRecord.RISCV64.slotExtent,h.selector]
      exact (h.lease.slot (h.selector ▸ nz)).1
  · intro _
    rw [h.work]
    exact v.scratch.2
  · intro _
    rw [h.state]
    exact v.state.2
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
end Discv5.NodesPack.RISCV64
