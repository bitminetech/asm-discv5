import ImportedProofs.Discv5OnTalkReq.ARM64Path

namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : State}

open Discv5.Bucket.ARM64 (saveTrace)
variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {v : State} {k : Input} {d : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))}
    {other w : State} {e f : Trace}

structure Comparable (c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code)))
    (d : SendMessage.ARM64.Context l k (Reply.loan l (loan l code))) (initial other : State) : Prop where
  choices : SendMessage.PublicChoice i k
  bind : c.bind = d.bind
  start : initial.pc = other.pc
  stack : initial.sp = other.sp

theorem local_trace (id : Id) (same : Comparable c d initial other) :
    (startTrace initial) = (startTrace other) ∧ (middle initial.pc l id) = (middle other.pc l id) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,and_self]

theorem public_trace (a : Interface id c initial) (b : Interface id d other)
    (same : Comparable c d initial other)
    (run : Execution c initial e v) (run' : Execution d other f w) : e = f := by
  obtain ⟨u,z,p1⟩ := (decompose a run).1
  obtain ⟨u',z',p2⟩ := (decompose b run').1
  have eq : ReqidOut.ARM64.PublicEq (first initial) (first other) := by
    have work := a.origin.args.work.trans b.origin.args.work.symm
    have len := BitVec.eq_of_toNat_eq (a.origin.args.size.trans b.origin.args.size.symm)
    have bytes := a.origin.args.bytes.trans b.origin.args.bytes.symm
    refine ⟨?_, a.origin.args.sp.trans b.origin.args.sp.symm,work,?_,len,bytes⟩
    · exact congrArg (fun base => childPC base .identifier) same.start
    · exact congrArg (fun base => sitePC base 9) same.start
  have finish := links.finish.publicTrace _ _ _ _ _ _
    (a.origin.enter a.finish) (b.origin.enter b.finish) eq p1.finish p2.finish
  have left := (a.send p1.finish).2.1
  have right := (b.send p2.finish).2.1
  have comp : Reply.ARM64.Comparable (response id) (response id) c d (second initial.pc u) (second other.pc u') := by
    refine ⟨rfl,same.choices,same.bind,?_,?_⟩
    · rw [left.pc,right.pc,same.start]
    · rw [left.sp,right.sp]
  have send := links.send.publicTrace l i k (response id) (response id) (loan l code) c d _ _
    p1.entry p2.entry comp _ _ _ _ p1.send p2.send
  obtain ⟨front,midEq,last⟩ := local_trace id same
  have pre := p1.pre.trans (front.trans p2.pre.symm)
  have mid := p1.setup.trans (midEq.trans p2.setup.symm)
  have post := p1.post.trans (last.trans p2.post.symm)
  cases e
  cases f
  simp only [Trace.mk.injEq]
  exact ⟨pre,finish,mid,send,post⟩

end Discv5.OnTalkReq.ARM64
