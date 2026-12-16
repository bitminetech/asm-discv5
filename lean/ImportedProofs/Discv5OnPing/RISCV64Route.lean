import ImportedProofs.Discv5OnPing.RISCV64Run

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

variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {y u w k m z v : Machine}
variable {e : Trace} {a : Answer}

structure Route (base : Address) (r : Request) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))) (initial y : Machine) (a : Answer)
    (u w k m z : Machine) : Prop where
  idAt : Accepted p base initial y
  toId : a.toId = (identifierEvents base)
  idEntry : ReqidOut.RISCV64.Entry p (identifierCall y base l.scratch.base) (childPC base .identifier)
  idCall : ReqidOut.RISCV64.Completed (childPC base .identifier) (identifierCall y base l.scratch.base) u a.idBytes
  seqAt : Identified p base l initial u
  toSeq : a.toSeq = (sequenceEvents base l.scratch.base l.state)
  seqEntry : RLPUInt.RISCV64.Entry (scalarLayout p) (sequenceCall base l.state r.sequence u) (childPC base .scalar)
  seqCall : RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) (sequenceCall base l.state r.sequence u) w a.sequence
  ipAt : Sequenced p base l r initial w
  toIp : a.toIp = (bytesEvents base (sender l) r.family)
  ipEntry : RLPBytes.RISCV64.Entry (ReqidOut.RISCV64.layout p) (bytesCall base (sender l) r.family w) (childPC base .bytes)
  ipCall : RLPBytes.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .bytes) (bytesCall base (sender l) r.family w) k a.ip
  portAt : Addressed p base l r initial k
  toPort : a.toPort = (portEvents base (sender l))
  portEntry : RLPUInt.RISCV64.Entry (scalarLayout p) (portCall base r.portWord k) (childPC base .scalar)
  portCall : RLPUInt.RISCV64.Completed (scalarLayout p) (childPC base .scalar) (portCall base r.portWord k) m a.port
  replyAt : Ported p base l r initial m
  toReply : a.toReply = (replyEvents base)
  replyEntry : Reply.RISCV64.Entry (childPC base .reply) (response r) c (replyCall m base (atField l (response r).payload.length) l.scratch.base)
  replyCall : Reply.RISCV64.Execution (childPC base .reply) c (replyCall m base (atField l (response r).payload.length) l.scratch.base) a.send z

theorem route (h : Interface base r d c initial) (accepted : Accepted p base initial y)
    (run : Answered base c initial y a z) : ∃ u w k m, Route base r c initial y a u w k m z := by
  obtain ⟨b₀,u,b₁,w,b₂,k,b₃,m,b₄,
    p0,n0,c0,p1,n1,c1,p2,n2,c2,p3,n3,c3,p4,n4,c4⟩ := run
  have h0 := accepted
  obtain ⟨r0,len0,entry0,_⟩ := h.idStep h0
  obtain ⟨rfl,obs0⟩ := r0.segment_unique p0 (len0.trans n0.symm)
  have h1 : Identified p base l initial u := ⟨_,_,h0,c0⟩
  obtain ⟨r1,len1,entry1,_⟩ := h.seqStep h1
  obtain ⟨rfl,obs1⟩ := r1.segment_unique p1 (len1.trans n1.symm)
  have h2 : Sequenced p base l r initial w := ⟨_,_,h1,c1⟩
  obtain ⟨r2,len2,entry2,_⟩ := h.ipStep h2
  obtain ⟨rfl,obs2⟩ := r2.segment_unique p2 (len2.trans n2.symm)
  have h3 : Addressed p base l r initial k := ⟨_,_,h2,c2⟩
  obtain ⟨r3,len3,entry3,_⟩ := h.portStep h3
  obtain ⟨rfl,obs3⟩ := r3.segment_unique p3 (len3.trans n3.symm)
  have h4 : Ported p base l r initial m := ⟨_,_,h3,c3⟩
  obtain ⟨r4,len4,entry4,_⟩ := h.replyStep h4
  obtain ⟨rfl,obs4⟩ := r4.segment_unique p4 (len4.trans n4.symm)
  exact ⟨u,w,k,m,h0,obs0.symm,entry0,c0,
    h1,obs1.symm,entry1,c1,
    h2,obs2.symm,entry2,c2,
    h3,obs3.symm,entry3,c3,
    h4,obs4.symm,entry4,c4⟩

end Discv5.OnPing.RISCV64
