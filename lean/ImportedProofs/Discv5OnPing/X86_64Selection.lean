import ImportedProofs.Discv5OnPing.X86_64Compare

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {auth' : MsgFinish.X86_64.Authority}
variable {d : Table} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))} {other v v' : Cpu} {e f : Trace}
variable (a : Interface auth r d c initial) (b : Interface auth' r d c' other)
    (same : Comparable d c c' initial other)

include a b same
theorem selection {s' t' y y' : Cpu} {g h : Probe}
    (path1 : ProbedPath l d initial g s t y)
    (q : ProbedPath l d other h s' t' y') : g = h := by
  have left := a.front.origin.field_args a.front.incoming
  have right := b.front.origin.field_args b.front.incoming
  have fieldEq : Discv5.Requirements.MsgField.X86_64.PublicEq (first initial) (first other) d.shape d.shape := by
    refine ⟨?_,left.header.trans right.header.symm,left.table.trans right.table.symm,
      left.index.trans right.index.symm,?_,left.sp.trans right.sp.symm,rfl⟩
    · exact congrArg (fun base => childPC base .field) same.start
    · have ret (z : Cpu) : Discv5.Requirements.MsgField.X86_64.link (first z) = sitePC z.rip 10 :=
        Bucket.X86_64.read_write_word _ _ _
      rw [ret,ret,same.start]
  have field := links.field.publicTrace _ _ _ _ _ _ _ _ _ _
    a.front.field_entry b.front.field_entry fieldEq path1.field q.field
  obtain ⟨_,fl,il,el⟩ := a.front.next path1.field
  obtain ⟨_,fr,ir,er⟩ := b.front.next q.field
  have va := a.front.origin.space
  have vb := b.front.origin.space
  have data := same.input.keep a.front.incoming b.front.incoming va.inner.valid vb.inner.valid
    (scratch_kept va a.front.origin.save fl) (scratch_kept vb b.front.origin.save fr)
  have itemEq : ItemUInt.X86_64.SamePublic (uintCall initial.rip s) (uintCall other.rip s') := by
    refine ⟨congrArg (fun base => childPC base .uint) same.start,il.sp.trans ir.sp.symm,?_,
      il.work.trans ir.work.symm,il.field.trans ir.field.symm,?_,?_,?_⟩
    · have ret (z t : Cpu) : ItemUInt.X86_64.continuation (uintCall z.rip t) = sitePC z.rip 13 :=
        Bucket.X86_64.read_write_word _ _ _
      rw [ret,ret,same.start]
    · rw [il.field,il.kind,ir.kind]
      exact fun live => (data.descriptor live).1
    · rw [il.field,il.size,ir.size]
      exact fun live _ => (data.descriptor live).2.1
    · rw [ItemUInt.X86_64.parsedBytes,il.field,il.kind,il.size,il.offset,ir.offset,il.payload,ir.payload]
      rintro ⟨live,tag,len⟩
      exact ⟨(data.descriptor live).2.2,data.bytes live tag len⟩
  have item := links.uint.publicTrace _ _ _ _ _ _ _ _
    el er itemEq path1.item q.item
  have start := path1.start.trans ((local_trace same).1.trans q.start.symm)
  have setup : g.setup = h.setup := by
    rw [path1.setup,q.setup,same.start,stack,stack,same.stack]
  have branch : g.branch = h.branch := by rw [path1.branch,q.branch,same.start]
  cases g
  cases h
  simp only [Probe.mk.injEq]
  exact ⟨start,field,setup,item,branch⟩

end Discv5.OnPing.X86_64
