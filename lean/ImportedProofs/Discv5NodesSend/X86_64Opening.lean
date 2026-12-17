import ImportedProofs.Discv5NodesSend.X86_64Walk

namespace Discv5.NodesSend.X86_64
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

variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {e : Opening}

structure OpenedAt (auth : MsgFinish.X86_64.Authority) (l : Layout) (r : Request) (initial : Cpu) (e : Opening) (u w b : Cpu) : Prop where
  idSegment : e.toId = (startTrace initial)
  idEntry : ReqidOut.X86_64.Entry (access auth) (first initial)
  idRun : ReqidOut.X86_64.Completed (first initial) u e.idBytes
  totalSegment : e.toTotal = (scalarEvents initial.rip (stack initial).base)
  totalEntry : RLPUInt.X86_64.Entry (scalarAuthority auth) (scalarCall initial.rip u)
  totalArgs : ScalarArgs l r.idBytes r.total (scalarCall initial.rip u)
  totalRun : RLPUInt.X86_64.Completed (scalarCall initial.rip u) w e.total
  listSegment : e.toList = (headerEvents initial.rip (stack initial).base)
  listEntry : RLPHeader.X86_64.Entry (headerAuthority auth) (headerCall initial.rip w)
  listArgs : HeaderArgs l (mid r) r.size (headerCall initial.rip w)
  listRun : RLPHeader.X86_64.Completed (headerCall initial.rip w) b e.header
  beginTrace : e.beginLoop = [event initial.rip 20]

namespace Interface
variable (h : Interface auth r c initial)
include h

theorem opening : ∃ e t, Opened initial e t ∧ e.steps ≤ 400 := by
  have o := h.origin
  have p0 := o.run
  have e0 := o.id_entry h.idMap
  obtain ⟨u,xs0,c0,b0,_⟩ := links.finish.termination (access auth) (first initial) e0
  have at0 : Identified l r initial u := ⟨_,c0⟩
  have w0 := o.id_done e0 c0
  obtain ⟨p1,prepared1,args1,e1⟩ := w0.scalar o (h.totalMap _ at0)
  obtain ⟨w,xs1,c1,b1,_⟩ := links.scalar.termination (scalarAuthority auth) (scalarCall initial.rip u) e1
  have at1 : Counted l r initial w := ⟨_,_,at0,c1⟩
  have w1 := prepared1.scalar o args1 (space_total r) e1 c1
  obtain ⟨p2,prepared2,args2,e2⟩ := w1.header o (h.listMap _ at1)
  obtain ⟨b,xs2,c2,b2,_⟩ := links.header.termination (headerAuthority auth) (headerCall initial.rip w) e2
  have at2 : Listed l r initial b := ⟨_,_,at1,c2⟩
  have w2 := prepared2.header o args2 (space_header r) e2 c2
  have done : Writing l r code initial 20 r.first b := w2
  obtain ⟨p3,result⟩ := done.begin o
  let e : Opening := ⟨(startTrace initial),xs0,(scalarEvents initial.rip (stack initial).base),xs1,
    (headerEvents initial.rip (stack initial).base),xs2,[event initial.rip 20]⟩
  refine ⟨e,(beginLoop initial.rip b),⟨_,u,_,w,_,b,p0,rfl,c0,p1,rfl,c1,p2,rfl,c2,p3,rfl⟩,?_⟩
  rw [o.id_args.size] at b0
  have := o.space.valid.idSize
  change 13 + xs0.length + 3 + xs1.length + 4 + xs2.length + 1 ≤ 400
  omega

theorem opened (run : Opened initial e t) :
    Here l r code initial 0 (assembled r 0) 21 t ∧ ∃ u w b, OpenedAt auth l r initial e u w b := by
  obtain ⟨x,u,y,w,z,b,seg0,len0,c0,seg1,len1,c1,seg2,len2,c2,seg3,len3⟩ := run
  have o := h.origin
  have p0 := o.run
  have e0 := o.id_entry h.idMap
  obtain ⟨rfl,obs0⟩ := seg0.segment_unique p0 len0
  have at0 : Identified l r initial u := ⟨_,c0⟩
  have w0 := o.id_done e0 c0
  obtain ⟨p1,prepared1,args1,e1⟩ := w0.scalar o (h.totalMap _ at0)
  obtain ⟨rfl,obs1⟩ := seg1.segment_unique p1 len1
  have at1 : Counted l r initial w := ⟨_,_,at0,c1⟩
  have w1 := prepared1.scalar o args1 (space_total r) e1 c1
  obtain ⟨p2,prepared2,args2,e2⟩ := w1.header o (h.listMap _ at1)
  obtain ⟨rfl,obs2⟩ := seg2.segment_unique p2 len2
  have at2 : Listed l r initial b := ⟨_,_,at1,c2⟩
  have w2 := prepared2.header o args2 (space_header r) e2 c2
  have done : Writing l r code initial 20 r.first b := w2
  obtain ⟨p3,result⟩ := done.begin o
  obtain ⟨rfl,obs3⟩ := seg3.segment_unique p3 len3
  have eq : assembled r 0 = r.first := by simp [assembled]
  rw [eq]
  exact ⟨result,u,w,b,obs0,e0,c0,obs1,e1,args1,c1,obs2,e2,args2,c2,obs3⟩

end Interface
end Discv5.NodesSend.X86_64
