import Requirements.Discv5MsgFieldARM64
import ImportedProofs.Discv5OnNodes.ARM64Pass

namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open SendMessage (Layout Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {source : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}

variable {d : Query} {r : Word}

structure FieldArgs (l : Layout) (d : Query) (r : Word) (s : State) : Prop extends AtChild l s where
  work : s.readReg64 (.gpr 0) = l.scratch.base
  index : Discv5.Requirements.MsgField.ARM64.argument s = r
  decoded : Decoded s.mem l d

structure FieldMapping (s : State) (d : Query)
    (image : Address → Prop) : Prop where
  text : ∀ q, (Discv5.Requirements.MsgField.ARM64.codeExtent s).Contains q → image q
  loaded : Discv5.Model.MsgField.ARM64.ImageLoaded s.pc s.mem
  valid : (Discv5.Requirements.MsgField.ARM64.codeExtent s).Valid
  aligned : (Discv5.Requirements.MsgField.ARM64.link s).toNat % 4 = 0
  back : s.mem.canExec (Discv5.Requirements.MsgField.ARM64.link s) 4 = true
  outside : ∀ k : Fin 18, Discv5.Requirements.MsgField.ARM64.link s ≠ Discv5.Model.MsgField.ARM64.sitePC s.pc k
  header : s.mem.canRead (Discv5.Model.MsgField.ARM64.header s + 8#64) 8 = true
  records : ∀ j < (shape d).records, s.mem.canRead
    (Reference.MsgField.recordAddress (Discv5.Model.MsgField.ARM64.tableBase s) j + 24#64) 8 = true

namespace FieldArgs
variable (h : FieldArgs l d r s)
include h

theorem header : Discv5.Model.MsgField.ARM64.header s = (hdr l).base := by
  rw [Discv5.Model.MsgField.ARM64.header,h.work]
  rfl

theorem offset : Discv5.Model.MsgField.ARM64.relativeRecords s = d.offset := by
  rw [Discv5.Model.MsgField.ARM64.relativeRecords,h.header]
  exact h.decoded.offset

theorem table : Discv5.Model.MsgField.ARM64.tableBase s = (records l d).base := by
  rw [Discv5.Model.MsgField.ARM64.tableBase,h.header,h.offset]
  rfl

theorem counts : Discv5.Model.MsgField.ARM64.subtreeCount s.mem (Discv5.Model.MsgField.ARM64.tableBase s) =
    counts l d s.mem := by
  funext j
  rw [Discv5.Model.MsgField.ARM64.subtreeCount,h.table]
  rfl

theorem enter (o : Start l i source code initial) (m : FieldMapping s d code) :
    Discv5.Requirements.MsgField.ARM64.Entry s (shape d) := by
  have v := o.before.valid
  have e := h.decoded
  refine ⟨m.loaded,m.valid,h.live,(by rw [h.sp]; exact o.envelope.aligned v),m.aligned,m.back,m.outside,?_,?_,?_,?_,e.valid,?_,?_,?_,?_,?_,?_,?_,?_,m.header,m.records⟩
  · rw [h.work]; exact scratch_size v
  · rw [h.header]
    exact (SendMessage.offset_aligned v.scratch (off := 23776) (n := 24)
      (by have := v.room; omega) (by decide) (by decide)).2
  · rw [Discv5.Requirements.MsgField.ARM64.headerExtent,h.header]; exact (header_in v).1
  · rw [Discv5.Requirements.MsgField.ARM64.recordExtent,h.table]; exact (e.records_in v).1
  · rw [h.offset]; exact e.low
  · rw [h.offset]; exact e.aligned
  · rw [h.offset,h.header]; exact e.fits
  · rw [h.header]; exact e.capacity
  · rw [h.header]; exact e.count
  · rw [h.table]; exact e.list
  · rw [h.counts]; exact e.root
  · rw [h.counts]; exact e.widths

theorem returned {xs} (checked : Equal Discv5.Requirements.MsgField.ARM64.requirements)
    (entry : Discv5.Requirements.MsgField.ARM64.Entry s (shape d)) (run : Discv5.Requirements.MsgField.ARM64.Completed s t xs) :
    t.readReg64 (.gpr 0) = field l d r := by
  have result := checked.reference s d.children t xs entry run
  rw [h.table,h.index] at result
  exact result

end FieldArgs
end Discv5.OnNodes.ARM64
