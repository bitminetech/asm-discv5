import ImportedProofs.Discv5NodesSend.ARM64Outcome

namespace Discv5.NodesSend.ARM64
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

open Discv5.Bucket.ARM64 (saveTrace)
variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))} {other v v' : State} {e f : Trace}

structure Comparable (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (d : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) (initial other : State) : Prop where
  choices : SendMessage.PublicChoice i k
  bind : c.bind = d.bind
  start : initial.pc = other.pc
  stack : initial.sp = other.sp

theorem local_trace (same : Comparable c c' initial other) :
    (startTrace initial) = (startTrace other) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,and_self]

variable (a : Interface r c initial) (b : Interface r c' other)
    (same : Comparable c c' initial other)

include a b same

theorem opening_trace {e f : Opening} {u w t u' w' t' : State}
    (p1 : OpenedAt l r initial e u w t)
    (p2 : OpenedAt l r other f u' w' t') : e = f := by
  have eq0 : ReqidOut.ARM64.PublicEq (first initial) (first other) := by
    have left := a.origin.id_args
    have right := b.origin.id_args
    refine ⟨congrArg (fun base => childPC base .identifier) same.start,left.sp.trans right.sp.symm,left.work.trans right.work.symm,?_,
      BitVec.eq_of_toNat_eq (left.size.trans right.size.symm),left.bytes.trans right.bytes.symm⟩
    exact congrArg (fun base => sitePC base 13) same.start
  have tr0 := links.finish.publicTrace _ _ _ _ _ _
    p1.idEntry p2.idEntry eq0 p1.idRun p2.idRun
  have step0 : e.toId = f.toId := by
    rw [p1.idSegment,p2.idSegment,(local_trace same).1]
  have eq1 : RLPUInt.ARM64.SamePublic (scalarCall initial.pc u) (scalarCall other.pc u') := by
    have left := p1.totalArgs
    have right := p2.totalArgs
    refine ⟨congrArg (fun base => childPC base .scalar) same.start,left.ptr.trans right.ptr.symm,left.valueEq.trans right.valueEq.symm,left.sp.trans right.sp.symm,?_⟩
    exact congrArg (fun base => sitePC base 15) same.start
  have tr1 := links.scalar.publicTrace _ _ _ _ _ _
    p1.totalEntry p2.totalEntry eq1 p1.totalRun p2.totalRun
  have step1 : e.toTotal = f.toTotal := by
    rw [p1.totalSegment,p2.totalSegment,same.start]
  have eq2 : RLPHeader.ARM64.SamePublic (headerCall initial.pc w) (headerCall other.pc w') := by
    have left := p1.listArgs
    have right := p2.listArgs
    refine ⟨congrArg (fun base => childPC base .header) same.start,left.ptr.trans right.ptr.symm,left.valueEq.trans right.valueEq.symm,left.isList.trans right.isList.symm,left.sp.trans right.sp.symm,?_⟩
    exact congrArg (fun base => sitePC base 18) same.start
  have tr2 := links.header.publicTrace _ _ _ _ _ _
    p1.listEntry p2.listEntry eq2 p1.listRun p2.listRun
  have step2 : e.toList = f.toList := by
    rw [p1.listSegment,p2.listSegment,same.start]
  have beginEq : e.beginLoop = f.beginLoop := by
    rw [p1.beginTrace,p2.beginTrace,same.start]
  cases e
  cases f
  simp only [Opening.mk.injEq]
  exact ⟨step0,tr0,step1,tr1,step2,tr2,beginEq⟩

end Discv5.NodesSend.ARM64
