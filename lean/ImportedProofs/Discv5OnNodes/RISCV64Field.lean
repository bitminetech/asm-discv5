import Requirements.Discv5MsgFieldRISCV64
import ImportedProofs.Discv5OnNodes.RISCV64Pass

noncomputable section

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open SendMessage (Layout Word)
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

variable {l : Layout} {i : Input} {source : SendMessage.Input} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {d : Query} {r : Word}

structure FieldArgs (p : Placement) (l : Layout) (d : Query) (r : Word) (s : Machine) : Prop extends AtChild l s where
  work : Discv5.Model.MsgField.RISCV64.scratch s = l.scratch.base
  index : Discv5.Model.MsgField.RISCV64.argument s = r
  decoded : Decoded (ramView p s) l d
  pcReg : s.regs.get? .PC = some (Discv5.Model.MsgField.RISCV64.pc s)
  workReg : s.regs.get? .x10 = some (Discv5.Model.MsgField.RISCV64.scratch s)
  indexReg : s.regs.get? .x11 = some (Discv5.Model.MsgField.RISCV64.argument s)
  linkReg : s.regs.get? .x1 = some (Discv5.Model.MsgField.RISCV64.link s)

structure FieldMapping (p : Placement) (s : Machine) (d : Query)
    (image : Address → Prop) : Prop where
  text : ∀ q, (Discv5.Requirements.MsgField.RISCV64.codeExtent s).Contains q → image q
  environment : Discv5.Model.MsgField.RISCV64.ReplayEnvironment (view p s) s (Discv5.Model.MsgField.RISCV64.pc s)
    (Discv5.Requirements.MsgField.RISCV64.headerExtent s) (Discv5.Requirements.MsgField.RISCV64.recordExtent (view p s) s (shape d))
  aligned : Sail.BitVec.access (Discv5.Model.MsgField.RISCV64.link s) 0 = 0#1
  back : (view p s).executable (Discv5.Model.MsgField.RISCV64.link s)
  outside : ∀ k ∈ Discv5.Model.MsgField.RISCV64.sites, Discv5.Model.MsgField.RISCV64.link s ≠ Discv5.Model.MsgField.RISCV64.pc s + BitVec.ofNat 64 k.offset

namespace FieldArgs
variable (h : FieldArgs p l d r s)
include h

theorem header : Discv5.Model.MsgField.RISCV64.header s = (hdr l).base := by
  rw [Discv5.Model.MsgField.RISCV64.header,h.work]
  rfl

theorem offset : Discv5.Model.MsgField.RISCV64.relativeRecords (view p s) s = d.offset := by
  rw [Discv5.Model.MsgField.RISCV64.relativeRecords,h.header,← view_word]
  exact h.decoded.offset

theorem table : Discv5.Model.MsgField.RISCV64.tableBase (view p s) s = (records l d).base := by
  rw [Discv5.Model.MsgField.RISCV64.tableBase,h.header,h.offset]
  rfl

theorem counts : Discv5.Model.MsgField.RISCV64.subtreeCount (view p s) (Discv5.Model.MsgField.RISCV64.tableBase (view p s) s) =
    counts l d (ramView p s) := by
  funext j
  rw [Discv5.Model.MsgField.RISCV64.subtreeCount,h.table,← view_word]
  rfl

theorem enter (o : Start p base l i source code initial) (m : FieldMapping p s d code) :
    Discv5.Requirements.MsgField.RISCV64.Entry (view p s) s (shape d) := by
  have v := o.before.valid
  have e := h.decoded
  refine ⟨m.environment,h.pcReg,h.workReg,h.indexReg,h.linkReg,⟨_,h.sp,o.envelope.aligned v⟩,
    m.aligned,m.back,m.outside,?_,?_,?_,?_,e.valid,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.work]; exact scratch_size v
  · rw [h.header]
    exact (SendMessage.offset_aligned v.scratch (off := 23776) (n := 24)
      (by have := v.room; omega) (by decide) (by decide)).2
  · rw [Discv5.Requirements.MsgField.RISCV64.headerExtent,h.header]; exact (header_in v).1
  · rw [Discv5.Requirements.MsgField.RISCV64.recordExtent,h.table]; exact (e.records_in v).1
  · rw [h.offset]; exact e.low
  · rw [h.offset]; exact e.aligned
  · rw [h.offset,h.header,← view_word]; exact e.fits
  · rw [h.header,← view_word]; exact e.capacity
  · rw [h.header,← view_word]; exact e.count
  · rw [h.table,← view_word]; exact e.list
  · rw [h.counts]; exact e.root
  · rw [h.counts]; exact e.widths

theorem returned {xs} (checked : Equal Discv5.Requirements.MsgField.RISCV64.requirements)
    (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p s) s (shape d)) (run : Discv5.Requirements.MsgField.RISCV64.Completed s t xs) :
    t.regs.get? .x10 = some (field l d r) := by
  have result := checked.reference (view p s) s d.children t xs entry run
  rw [h.table,h.index] at result
  exact result

end FieldArgs
end Discv5.OnNodes.RISCV64
