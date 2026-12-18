import ImportedProofs.Discv5HandleMessage.X86_64Links
import ImportedProofs.Discv5OnPong.X86_64Field

namespace Discv5.HandleMessage.X86_64
open OnPong (Query Decoded hdr records counts shape field scratch_size header_in)
open OnPong.X86_64 (FieldMapping fieldAuthority)
open SendMessage (Layout Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {source : SendMessage.Input} {code : Address → Prop}
variable {s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {d : Query} {r : Word}

structure FieldArgs (l : Layout) (d : Query) (r : Word) (s : Cpu) : Prop where
  live : s.ms = none
  aligned : s.regs.rsp.toNat % 16 = 8
  direction : s.flags.df = false
  stackValid : (Crypto.Baseline.Region.mk s.regs.rsp 8).Valid
  work : s.regs.rdi = l.scratch.base
  index : Discv5.Requirements.MsgField.X86_64.argument s = r
  decoded : Decoded (byteView s.mem) l d

namespace FieldArgs
variable (h : FieldArgs l d r s)
include h

theorem header : Discv5.Model.MsgField.X86_64.header s = (hdr l).base := by
  rw [Discv5.Model.MsgField.X86_64.header,h.work]
  rfl

theorem offset : Discv5.Model.MsgField.X86_64.relativeRecords s = d.offset := by
  rw [Discv5.Model.MsgField.X86_64.relativeRecords,h.header,byteView_read64]
  exact h.decoded.offset

theorem table : Discv5.Model.MsgField.X86_64.tableBase s = (records l d).base := by
  rw [Discv5.Model.MsgField.X86_64.tableBase,h.header,h.offset]
  rfl

theorem counts : Discv5.Model.MsgField.X86_64.subtreeCount s.mem (Discv5.Model.MsgField.X86_64.tableBase s) =
    counts l d (byteView s.mem) := by
  funext j
  rw [Discv5.Model.MsgField.X86_64.subtreeCount,h.table,byteView_read64]
  rfl

theorem enter (v : l.Valid source) (m : FieldMapping auth s d code) :
    Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) s (shape d) := by
  have e := h.decoded
  refine ⟨m.loaded,m.valid,m.fetch,h.live,h.aligned,h.direction,h.stackValid,m.stack,
    m.target,m.back,m.outside,?_,?_,?_,?_,e.valid,?_,?_,?_,?_,?_,?_,?_,?_,m.header,m.records⟩
  · rw [h.work]; exact scratch_size v
  · rw [h.header]
    exact (SendMessage.offset_aligned v.scratch (off := 23776) (n := 24)
      (by have := v.room; omega) (by decide) (by decide)).2
  · rw [Discv5.Requirements.MsgField.X86_64.headerExtent,h.header]; exact (header_in v).1
  · rw [Discv5.Requirements.MsgField.X86_64.recordExtent,h.table]; exact (e.records_in v).1
  · rw [h.offset]; exact e.low
  · rw [h.offset]; exact e.aligned
  · rw [h.offset,h.header,byteView_read64]; exact e.fits
  · rw [h.header,byteView_read64]; exact e.capacity
  · rw [h.header,byteView_read64]; exact e.count
  · rw [h.table,byteView_read64]; exact e.list
  · rw [h.counts]; exact e.root
  · rw [h.counts]; exact e.widths

theorem returned {xs} (checked : Equal Discv5.Requirements.MsgField.X86_64.requirements)
    (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) s (shape d)) (run : Discv5.Requirements.MsgField.X86_64.Completed s t xs) :
    t.regs.rax = field l d r := by
  have result := checked.reference (fieldAuthority auth) s d.children t xs entry run
  rw [h.table,h.index] at result
  exact result

end FieldArgs
end Discv5.HandleMessage.X86_64
