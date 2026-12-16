import ImportedProofs.Discv5OnPing.RISCV64Compare

noncomputable section

namespace Discv5.OnPing.RISCV64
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

variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))} {other v v' : Machine} {e f : Trace}
variable (a : Interface base r d c initial) (b : Interface base r d c' other)
    (same : Comparable d c c' initial other)

include a b same
theorem selection {s' t' y y' : Machine} {g h : Probe}
    (path1 : ProbedPath p base l d initial g s t y)
    (q : ProbedPath p base l d other h s' t' y') : g = h := by
  have left := a.front.origin.field_args a.front.incoming
  have right := b.front.origin.field_args b.front.incoming
  have fieldEq : Discv5.Requirements.MsgField.RISCV64.PublicEq (view p (first p base initial l)) (view p (first p base other l)) (first p base initial l) (first p base other l) d.shape d.shape := by
    refine ⟨?_,left.header.trans right.header.symm,left.table.trans right.table.symm,
      left.index.trans right.index.symm,?_,rfl⟩
    · rw [Discv5.Model.MsgField.RISCV64.pc,Discv5.Model.MsgField.RISCV64.pc,
        show (first p base initial l).regs.get? .PC = some (childPC base .field) from read_put _ _ _,
        show (first p base other l).regs.get? .PC = some (childPC base .field) from read_put _ _ _]
    · rw [Discv5.Model.MsgField.RISCV64.link,Discv5.Model.MsgField.RISCV64.link,first_link,first_link]
  have field := links.field.publicTrace _ _ _ _ _ _ _ _ _ _
    a.front.field_entry b.front.field_entry fieldEq path1.field q.field
  obtain ⟨_,fl,il,el⟩ := a.front.next path1.field
  obtain ⟨_,fr,ir,er⟩ := b.front.next q.field
  have va := a.front.origin.space
  have vb := b.front.origin.space
  have data := same.input.keep a.front.incoming b.front.incoming va.inner.valid vb.inner.valid
    (scratch_kept va a.front.origin.save fl) (scratch_kept vb b.front.origin.save fr)
  have itemEq : ItemUInt.RISCV64.SamePublic (ReqidOut.RISCV64.layout p) (uintCall s base (d.field l) l.scratch.base) (uintCall s' base (d.field l) l.scratch.base) := by
    refine ⟨il.work.trans ir.work.symm,il.field.trans ir.field.symm,?_,?_,?_,?_,?_⟩
    · rw [ItemUInt.RISCV64.link,ItemUInt.RISCV64.link,uint_link,uint_link]
    · rw [il.known,ir.known,il.sp,ir.sp]
    · rw [il.field,il.kind,ir.kind]
      exact fun live => (data.descriptor live).1
    · rw [il.field,il.size,ir.size]
      exact fun live _ => (data.descriptor live).2.1
    · rw [ItemUInt.RISCV64.parsedBytes,il.field,il.kind,il.size,il.offset,ir.offset,il.payload,ir.payload]
      rintro ⟨live,tag,len⟩
      exact ⟨(data.descriptor live).2.2,data.bytes live tag len⟩
  have item := links.uint.publicTrace _ _ _ _ _ _ _ _
    el er itemEq path1.item q.item
  have start := path1.start.trans ((local_trace same (base := base)).1.trans q.start.symm)
  have setup : g.setup = h.setup := by
    rw [path1.setup,q.setup]
  have branch : g.branch = h.branch := by rw [path1.branch,q.branch]
  cases g
  cases h
  simp only [Probe.mk.injEq]
  exact ⟨start,field,setup,item,branch⟩

end Discv5.OnPing.RISCV64
