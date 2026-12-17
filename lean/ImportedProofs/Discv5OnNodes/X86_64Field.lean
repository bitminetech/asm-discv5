import Requirements.Discv5MsgFieldX86_64
import ImportedProofs.Discv5OnNodes.X86_64Pass

namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open SendMessage (Layout Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {source : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {d : Query} {r : Word}

def fieldAuthority (auth : MsgFinish.X86_64.Authority) : Discv5.Requirements.MsgField.X86_64.Authority :=
  ⟨auth.readable,auth.executable⟩

structure FieldArgs (l : Layout) (d : Query) (r : Word) (s : Cpu) : Prop extends AtChild l s where
  work : s.regs.rdi = l.scratch.base
  index : Discv5.Requirements.MsgField.X86_64.argument s = r
  decoded : Decoded (byteView s.mem) l d

structure FieldMapping (auth : MsgFinish.X86_64.Authority) (s : Cpu) (d : Query)
    (image : Address → Prop) : Prop where
  text : ∀ q, (Discv5.Requirements.MsgField.X86_64.codeExtent s).Contains q → image q
  loaded : Discv5.Model.MsgField.X86_64.ImageLoaded s.rip s.mem
  valid : (Discv5.Requirements.MsgField.X86_64.codeExtent s).Valid
  fetch : Discv5.Requirements.MsgField.X86_64.Executable (fieldAuthority auth) (Discv5.Requirements.MsgField.X86_64.codeExtent s)
  stack : Discv5.Requirements.MsgField.X86_64.Readable (fieldAuthority auth) (Discv5.Requirements.MsgField.X86_64.stackExtent s)
  target : canonical (Discv5.Requirements.MsgField.X86_64.link s) = true
  back : auth.executable (Discv5.Requirements.MsgField.X86_64.link s)
  outside : ∀ k : Fin 16, Discv5.Requirements.MsgField.X86_64.link s ≠ Discv5.Model.MsgField.X86_64.sitePC s.rip k
  header : Discv5.Requirements.MsgField.X86_64.Readable (fieldAuthority auth) (Discv5.Requirements.MsgField.X86_64.headerExtent s)
  records : Discv5.Requirements.MsgField.X86_64.Readable (fieldAuthority auth) (Discv5.Requirements.MsgField.X86_64.recordExtent s (shape d))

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

theorem enter (o : Start l i source code initial) (m : FieldMapping auth s d code) :
    Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) s (shape d) := by
  have v := o.before.valid
  have e := h.decoded
  refine ⟨m.loaded,m.valid,m.fetch,h.live,(show s.regs.rsp.toNat % 16 = 8 by rw [h.sp]; exact o.envelope.x86_align v o.arch),h.direction,(show (Crypto.Baseline.Region.mk s.regs.rsp 8).Valid by rw [h.sp]; exact (o.envelope.link_inside o.arch).1),m.stack,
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
end Discv5.OnNodes.X86_64
