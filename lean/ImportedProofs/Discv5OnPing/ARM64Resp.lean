import ImportedProofs.Discv5OnPing.ARM64Selection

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

variable {d : Table} {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))} {other v v' : State} {e f : Trace}
variable (a : Interface r d c initial) (b : Interface r d c' other)
    (same : Comparable d c c' initial other)

include a b same
theorem response_trace {y u w t m z y' u' w' t' m' z' : State} {g h : Answer}
    (p1 : Route r c initial y g u w t m z)
    (p2 : Route r c' other y' h u' w' t' m' z') : g = h := by
  have eq0 : ReqidOut.ARM64.PublicEq (identifierCall initial.pc y) (identifierCall other.pc y') := by
    have left := (a.idStep p1.idAt).2.2.2.1
    have right := (b.idStep p2.idAt).2.2.2.1
    refine ⟨congrArg (fun base => childPC base .identifier) same.start,
      left.sp.trans right.sp.symm,left.work.trans right.work.symm,?_,
      BitVec.eq_of_toNat_eq (left.size.trans right.size.symm),left.bytes.trans right.bytes.symm⟩
    exact congrArg (fun base => sitePC base 17) same.start
  have tr0 := links.finish.publicTrace _ _ _ _ _ _
    p1.idEntry p2.idEntry eq0 p1.idCall p2.idCall
  have step0 : g.toId = h.toId := by
    rw [p1.toId,p2.toId,same.start]
  have eq1 : RLPUInt.ARM64.SamePublic (sequenceCall initial.pc l.state r.sequence u) (sequenceCall other.pc l.state r.sequence u') := by
    have left := (a.seqStep p1.seqAt).2.2.2.1
    have right := (b.seqStep p2.seqAt).2.2.2.1
    refine ⟨congrArg (fun base => childPC base .scalar) same.start,
      left.ptr.trans right.ptr.symm,left.valueEq.trans right.valueEq.symm,
      left.sp.trans right.sp.symm,?_⟩
    exact congrArg (fun base => sitePC base 20) same.start
  have tr1 := links.scalar.publicTrace _ _ _ _ _ _
    p1.seqEntry p2.seqEntry eq1 p1.seqCall p2.seqCall
  have step1 : g.toSeq = h.toSeq := by
    rw [p1.toSeq,p2.toSeq,same.start]
  have eq2 : RLPBytes.ARM64.SamePublic (bytesCall initial.pc r.family w) (bytesCall other.pc r.family w') := by
    have left := (a.ipStep p1.ipAt).2.2.2.1
    have right := (b.ipStep p2.ipAt).2.2.2.1
    refine ⟨congrArg (fun base => childPC base .bytes) same.start,
      left.ptr.trans right.ptr.symm,left.src.trans right.src.symm,
      BitVec.eq_of_toNat_eq (left.length.trans right.length.symm),left.bytes.trans right.bytes.symm,
      left.sp.trans right.sp.symm,?_⟩
    exact congrArg (fun base => sitePC base 27) same.start
  have tr2 := links.bytes.publicTrace _ _ _ _ _ _
    p1.ipEntry p2.ipEntry eq2 p1.ipCall p2.ipCall
  have step2 : g.toIp = h.toIp := by
    rw [p1.toIp,p2.toIp,same.start]
  have eq3 : RLPUInt.ARM64.SamePublic (portCall initial.pc r.portWord t) (portCall other.pc r.portWord t') := by
    have left := (a.portStep p1.portAt).2.2.2.1
    have right := (b.portStep p2.portAt).2.2.2.1
    refine ⟨congrArg (fun base => childPC base .scalar) same.start,
      left.ptr.trans right.ptr.symm,left.valueEq.trans right.valueEq.symm,
      left.sp.trans right.sp.symm,?_⟩
    exact congrArg (fun base => sitePC base 29) same.start
  have tr3 := links.scalar.publicTrace _ _ _ _ _ _
    p1.portEntry p2.portEntry eq3 p1.portCall p2.portCall
  have step3 : g.toPort = h.toPort := by
    rw [p1.toPort,p2.toPort,same.start]
  have eq4 : Reply.ARM64.Comparable (response r) (response r) c c' (replyCall initial.pc m) (replyCall other.pc m') := by
    have left := (a.replyStep p1.replyAt).2.2.2.2.1
    have right := (b.replyStep p2.replyAt).2.2.2.2.1
    refine ⟨rfl,same.choices,same.bind,?_,?_⟩
    · rw [left.pc,right.pc,same.start]
    · rw [left.sp,right.sp]
  have tr4 := links.send.publicTrace l i k (response r) (response r) (loan l code) c c' _ _
    p1.replyEntry p2.replyEntry eq4 _ _ _ _ p1.replyCall p2.replyCall
  have step4 : g.toReply = h.toReply := by
    rw [p1.toReply,p2.toReply,same.start]
  cases g
  cases h
  simp only [Answer.mk.injEq]
  exact ⟨step0,tr0,step1,tr1,step2,tr2,step3,tr3,step4,tr4⟩

end Discv5.OnPing.ARM64
