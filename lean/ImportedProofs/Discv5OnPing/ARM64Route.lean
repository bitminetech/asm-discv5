import ImportedProofs.Discv5OnPing.ARM64Run

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

variable {d : Table} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {y u w k m z v : State}
variable {e : Trace} {a : Answer}

structure Route (r : Request) (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))) (initial y : State) (a : Answer)
    (u w k m z : State) : Prop where
  idAt : Accepted initial y
  toId : a.toId = (identifierEvents initial.pc)
  idEntry : ReqidOut.ARM64.Entry (identifierCall initial.pc y)
  idCall : ReqidOut.ARM64.Completed (identifierCall initial.pc y) u a.idBytes
  seqAt : Identified initial u
  toSeq : a.toSeq = (sequenceEvents initial.pc l.scratch.base l.state)
  seqEntry : RLPUInt.ARM64.Entry (sequenceCall initial.pc l.state r.sequence u)
  seqCall : RLPUInt.ARM64.Completed (sequenceCall initial.pc l.state r.sequence u) w a.sequence
  ipAt : Sequenced l r initial w
  toIp : a.toIp = (bytesEvents initial.pc (sender l))
  ipEntry : RLPBytes.ARM64.Entry (bytesCall initial.pc r.family w)
  ipCall : RLPBytes.ARM64.Completed (bytesCall initial.pc r.family w) k a.ip
  portAt : Addressed l r initial k
  toPort : a.toPort = (portEvents initial.pc (sender l))
  portEntry : RLPUInt.ARM64.Entry (portCall initial.pc r.portWord k)
  portCall : RLPUInt.ARM64.Completed (portCall initial.pc r.portWord k) m a.port
  replyAt : Ported l r initial m
  toReply : a.toReply = (replyEvents initial.pc)
  replyEntry : Reply.ARM64.Entry (response r) c (replyCall initial.pc m)
  replyCall : Reply.ARM64.Execution c (replyCall initial.pc m) a.send z

theorem route (h : Interface r d c initial) (accepted : Accepted initial y)
    (run : Answered c initial y a z) : ∃ u w k m, Route r c initial y a u w k m z := by
  obtain ⟨b₀,u,b₁,w,b₂,k,b₃,m,b₄,
    p0,n0,c0,p1,n1,c1,p2,n2,c2,p3,n3,c3,p4,n4,c4⟩ := run
  have h0 := accepted
  obtain ⟨r0,len0,entry0,_⟩ := h.idStep h0
  obtain ⟨rfl,obs0⟩ := r0.segment_unique p0 (len0.trans n0.symm)
  have h1 : Identified initial u := ⟨_,_,h0,c0⟩
  obtain ⟨r1,len1,entry1,_⟩ := h.seqStep h1
  obtain ⟨rfl,obs1⟩ := r1.segment_unique p1 (len1.trans n1.symm)
  have h2 : Sequenced l r initial w := ⟨_,_,h1,c1⟩
  obtain ⟨r2,len2,entry2,_⟩ := h.ipStep h2
  obtain ⟨rfl,obs2⟩ := r2.segment_unique p2 (len2.trans n2.symm)
  have h3 : Addressed l r initial k := ⟨_,_,h2,c2⟩
  obtain ⟨r3,len3,entry3,_⟩ := h.portStep h3
  obtain ⟨rfl,obs3⟩ := r3.segment_unique p3 (len3.trans n3.symm)
  have h4 : Ported l r initial m := ⟨_,_,h3,c3⟩
  obtain ⟨r4,len4,entry4,_⟩ := h.replyStep h4
  obtain ⟨rfl,obs4⟩ := r4.segment_unique p4 (len4.trans n4.symm)
  exact ⟨u,w,k,m,h0,obs0.symm,entry0,c0,
    h1,obs1.symm,entry1,c1,
    h2,obs2.symm,entry2,c2,
    h3,obs3.symm,entry3,c3,
    h4,obs4.symm,entry4,c4⟩

end Discv5.OnPing.ARM64
