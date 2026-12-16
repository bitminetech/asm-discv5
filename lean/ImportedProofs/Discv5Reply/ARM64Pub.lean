import ImportedProofs.Discv5Reply.ARM64Path

namespace Discv5.Reply.ARM64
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
variable {c : SendMessage.ARM64.Context l i (loan l code)} {xs : List MsgFinish.ARM64.Access} {ys : List SendMessage.ARM64.Event} {v : State} {k : Input} {d : SendMessage.ARM64.Context l k (loan l code)}
    {other w : State} {r' : Request} {e f : Trace}

structure Comparable (r r' : Request) (c : SendMessage.ARM64.Context l i (loan l code))
    (d : SendMessage.ARM64.Context l k (loan l code)) (initial other : State) : Prop where
  length : r.payload.length = r'.payload.length
  choices : SendMessage.PublicChoice i k
  bind : c.bind = d.bind
  start : initial.pc = other.pc
  stack : initial.sp = other.sp

theorem local_trace (same : Comparable r r' c d initial other) :
    (startTrace initial) = (startTrace other) ∧ (sendEvents initial.pc) = (sendEvents other.pc) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  simp only [startTrace,setupTrace,saveTrace,finishTrace,restoreTrace,restoreAccess,privateSP,
    stack,ptr,same.start,and_self]

theorem public_trace (a : Interface r c initial) (b : Interface r' d other)
    (same : Comparable r r' c d initial other)
    (run : Execution c initial e v) (run' : Execution d other f w) : e = f := by
  obtain ⟨u,z,p1⟩ := (decompose a run).1
  obtain ⟨u',z',p2⟩ := (decompose b run').1
  have eq : MsgFinish.ARM64.SamePublic (first initial) (first other) := by
    have work := a.origin.args.work.trans b.origin.args.work.symm
    have len := a.origin.args.length.trans ((congrArg (BitVec.ofNat 64) same.length).trans
      b.origin.args.length.symm)

    refine ⟨?_,a.origin.args.sp.trans b.origin.args.sp.symm,work,len,?_⟩
    · exact congrArg (fun base => childPC base .finishMessage) same.start
    · exact congrArg (fun base => sitePC base 9) same.start
  have finish := links.finish.publicTrace _ _ _ _ _ _
    (a.origin.enter a.finish) (b.origin.enter b.finish) eq p1.finish p2.finish
  have target : c.base = d.base := by
    rw [a.target,b.target,same.start]
  have comp : SendMessage.ARM64.Comparable c d (sendCall initial.pc u) (sendCall other.pc u') :=
    ⟨p1.entry.call.origin,p2.entry.call.origin,same.choices,target,same.bind⟩
  have send := links.send.publicTrace l i k (loan l code) c d _ _ p1.entry p2.entry comp
    _ _ _ _ p1.send p2.send
  obtain ⟨front,middle,last⟩ := local_trace same
  have pre := p1.pre.trans (front.trans p2.pre.symm)
  have mid := p1.setup.trans (middle.trans p2.setup.symm)
  have post := p1.post.trans (last.trans p2.post.symm)
  have firstSame := finish.1
  cases e
  cases f
  simp only [Trace.mk.injEq]
  exact ⟨pre,firstSame,mid,send,post⟩

end Discv5.Reply.ARM64
