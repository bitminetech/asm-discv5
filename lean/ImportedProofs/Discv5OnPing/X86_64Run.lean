import ImportedProofs.Discv5OnPing.X86_64Return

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

variable {d : Table} {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))}
theorem run_whole (h : Interface auth r d c initial) : ∃ e v, Execution c initial e v := by
  obtain ⟨e,t,y,probe⟩ := h.front.probe
  have width := restore_size initial
  by_cases bad : selected t = 0#64
  · obtain ⟨s,path⟩ := h.front.decompose probe
    obtain ⟨v,finish,_⟩ := path.drop h.front bad
    exact ⟨⟨e,none,(finishTrace initial)⟩,v,t,y,y,probe,⟨bad,rfl⟩,finish,width⟩
  have h0 : Accepted initial y := ⟨e,t,probe,bad⟩
  obtain ⟨p0,n0,e0,_⟩ := h.idStep h0
  obtain ⟨u,xs0,c0,_⟩ :=
    links.finish.termination (access auth) (identifierCall initial.rip y) e0
  have h1 : Identified initial u := ⟨_,_,h0,c0⟩
  obtain ⟨p1,n1,e1,_⟩ := h.seqStep h1
  obtain ⟨w,xs1,c1,_⟩ :=
    links.scalar.termination (scalarAuthority auth) (sequenceCall initial.rip l.state r.sequence u) e1
  have h2 : Sequenced l r initial w := ⟨_,_,h1,c1⟩
  obtain ⟨p2,n2,e2,_⟩ := h.ipStep h2
  obtain ⟨k,xs2,c2,_⟩ :=
    links.bytes.termination (bytesAuthority auth) (bytesCall initial.rip r.family w) e2
  have h3 : Addressed l r initial k := ⟨_,_,h2,c2⟩
  obtain ⟨p3,n3,e3,_⟩ := h.portStep h3
  obtain ⟨m,xs3,c3,_⟩ :=
    links.scalar.termination (scalarAuthority auth) (portCall initial.rip r.portWord k) e3
  have h4 : Ported l r initial m := ⟨_,_,h3,c3⟩
  obtain ⟨p4,n4,e4,_⟩ := h.replyStep h4
  obtain ⟨xs4,z,c4⟩ :=
    (links.send.termination auth l i (response r) (loan l code) c (replyCall initial.rip m) e4).1
  obtain ⟨v,finish,_⟩ := h.restore h4 c4
  refine ⟨⟨e,some ⟨(identifierEvents initial.rip (stack initial).base),xs0,
    (sequenceEvents initial.rip l.scratch.base l.state (stack initial).base),xs1,
    (bytesEvents initial.rip (sender l) (stack initial).base),xs2,
    (portEvents initial.rip (sender l) (stack initial).base),xs3,
    (replyEvents initial.rip (stack initial).base),xs4⟩,
    (finishTrace initial)⟩,v,t,y,z,probe,?_,finish,width⟩
  exact ⟨bad,_,u,_,w,_,k,_,m,_,p0,n0,c0,p1,n1,c1,p2,n2,c2,p3,n3,c3,p4,n4,c4⟩

end Discv5.OnPing.X86_64
