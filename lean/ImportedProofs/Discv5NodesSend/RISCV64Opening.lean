import ImportedProofs.Discv5NodesSend.RISCV64Walk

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

variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {e : Opening}

structure OpenedAt (p : Placement) (base : Address) (l : Layout) (r : Request) (initial : Machine) (e : Opening) (u w b : Machine) : Prop where
  idSegment : e.toId = (startTrace base initial)
  idEntry : ReqidOut.RISCV64.Entry p (first p base initial l r) (childPC base .identifier)
  idRun : ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l r) u e.idBytes
  totalSegment : e.toTotal = (scalarEvents base)
  totalEntry : RLPUInt.RISCV64.Entry (scalarLayout p) (scalarCall u base r.total) (childPC base .scalar)
  totalArgs : ScalarArgs l r.idBytes r.total (scalarCall u base r.total)
  totalRun : RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) (scalarCall u base r.total) w e.total
  listSegment : e.toList = (headerEvents base)
  listEntry : RLPHeader.RISCV64.Entry (scalarLayout p) (headerCall w base r.size) (childPC base .header)
  listArgs : HeaderArgs l (mid r) r.size (headerCall w base r.size)
  listRun : RLPHeader.RISCV64.Completed (scalarLayout p) (childPC base .header) (headerCall w base r.size) b e.header
  beginTrace : e.beginLoop = [mark base 25]

namespace Interface
variable (h : Interface base r c initial)
include h

theorem opening : ∃ e t, Opened p base initial e t ∧ e.steps ≤ 400 := by
  have o := h.origin
  have p0 := o.run
  have e0 := o.id_entry h.idMap
  obtain ⟨u,xs0,c0,b0,_⟩ := links.finish.termination p (first p base initial l r) (childPC base .identifier) e0
  have at0 : Identified p base l r initial u := ⟨_,c0⟩
  have w0 := o.id_done e0 c0
  obtain ⟨p1,prepared1,args1,e1⟩ := w0.scalar o (h.totalMap _ at0) (h.totalRead _ at0)
  obtain ⟨w,xs1,c1,b1,_⟩ := links.scalar.termination (scalarLayout p) (scalarCall u base r.total) (childPC base .scalar) e1
  have at1 : Counted p base l r initial w := ⟨_,_,at0,c1⟩
  have w1 := prepared1.scalar o args1 (space_total r) e1 c1
  obtain ⟨p2,prepared2,args2,e2⟩ := w1.header o (h.listMap _ at1) (h.listRead _ at1)
  obtain ⟨b,xs2,c2,b2,_⟩ := links.header.termination (scalarLayout p) (headerCall w base r.size) (childPC base .header) e2
  have at2 : Listed p base l r initial b := ⟨_,_,at1,c2⟩
  have w2 := prepared2.header o args2 (space_header r) e2 c2
  have done : Writing p base l r code initial 25 r.first b := w2
  obtain ⟨p3,result⟩ := done.begin (h.beginRead _ at2)
  let e : Opening := ⟨(startTrace base initial),xs0,(scalarEvents base),xs1,
    (headerEvents base),xs2,[mark base 25]⟩
  refine ⟨e,(beginLoop base (atField l r.first.length) b),⟨_,u,_,w,_,b,p0,rfl,c0,p1,rfl,c1,p2,rfl,c2,p3,rfl⟩,?_⟩
  rw [o.id_args.size] at b0
  have := o.space.valid.idSize
  change 20 + xs0.length + 2 + xs1.length + 3 + xs2.length + 1 ≤ 400
  omega

theorem opened (run : Opened p base initial e t) :
    Here p base l r code initial 0 (assembled r 0) 26 t ∧ ∃ u w b, OpenedAt p base l r initial e u w b := by
  obtain ⟨x,u,y,w,z,b,seg0,len0,c0,seg1,len1,c1,seg2,len2,c2,seg3,len3⟩ := run
  have o := h.origin
  have p0 := o.run
  have e0 := o.id_entry h.idMap
  obtain ⟨rfl,obs0⟩ := seg0.segment_unique p0 len0
  have at0 : Identified p base l r initial u := ⟨_,c0⟩
  have w0 := o.id_done e0 c0
  obtain ⟨p1,prepared1,args1,e1⟩ := w0.scalar o (h.totalMap _ at0) (h.totalRead _ at0)
  obtain ⟨rfl,obs1⟩ := seg1.segment_unique p1 len1
  have at1 : Counted p base l r initial w := ⟨_,_,at0,c1⟩
  have w1 := prepared1.scalar o args1 (space_total r) e1 c1
  obtain ⟨p2,prepared2,args2,e2⟩ := w1.header o (h.listMap _ at1) (h.listRead _ at1)
  obtain ⟨rfl,obs2⟩ := seg2.segment_unique p2 len2
  have at2 : Listed p base l r initial b := ⟨_,_,at1,c2⟩
  have w2 := prepared2.header o args2 (space_header r) e2 c2
  have done : Writing p base l r code initial 25 r.first b := w2
  obtain ⟨p3,result⟩ := done.begin (h.beginRead _ at2)
  obtain ⟨rfl,obs3⟩ := seg3.segment_unique p3 len3
  have eq : assembled r 0 = r.first := by simp [assembled]
  rw [eq]
  exact ⟨result,u,w,b,obs0,e0,c0,obs1,e1,args1,c1,obs2,e2,args2,c2,obs3⟩

end Interface
end Discv5.NodesSend.RISCV64
