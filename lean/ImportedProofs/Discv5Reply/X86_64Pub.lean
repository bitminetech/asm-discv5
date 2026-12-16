import ImportedProofs.Discv5Reply.X86_64Path

namespace Discv5.Reply.X86_64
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

open Discv5.NodeAdd.X86_64 (spillAddress)
variable {c : SendMessage.X86_64.Context l i (loan l code)} {xs : List MsgFinish.X86_64.Access} {ys : List SendMessage.X86_64.Event} {v : Cpu} {k : Input} {d : SendMessage.X86_64.Context l k (loan l code)}
    {other w : Cpu} {r' : Request} {e f : Trace} {auth' : MsgFinish.X86_64.Authority}

structure Comparable (r r' : Request) (c : SendMessage.X86_64.Context l i (loan l code))
    (d : SendMessage.X86_64.Context l k (loan l code)) (initial other : Cpu) : Prop where
  length : r.payload.length = r'.payload.length
  choices : SendMessage.PublicChoice i k
  bind : c.bind = d.bind
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp

theorem local_trace (same : Comparable r r' c d initial other) :
    (startTrace initial) = (startTrace other) ∧ (sendEvents initial.rip (stack initial).base) = (sendEvents other.rip (stack other).base) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  have localOp : observe (afterPush initial 6) (instructionAt 6) =
      observe (afterPush other 6) (instructionAt 6) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [same.start]
  rw [startTrace,startTrace,localOp,(setup_cursor initial).2.1,(setup_cursor other).2.1]
  simp only [prologueTrace,prologueEvent,spillAddress,stack,finishTrace,popTrace,popEvent,
    ptr,same.start,and_self]

theorem public_trace (a : Interface auth r c initial) (b : Interface auth' r' d other)
    (same : Comparable r r' c d initial other)
    (run : Execution c initial e v) (run' : Execution d other f w) : e = f := by
  obtain ⟨u,z,p1⟩ := (decompose a run).1
  obtain ⟨u',z',p2⟩ := (decompose b run').1
  have eq : MsgFinish.X86_64.SamePublic (first initial) (first other) := by
    have work := a.origin.args.work.trans b.origin.args.work.symm
    have len := a.origin.args.length.trans ((congrArg (BitVec.ofNat 64) same.length).trans
      b.origin.args.length.symm)

    refine ⟨?_,a.origin.args.sp.trans b.origin.args.sp.symm,work,len,?_⟩
    · exact congrArg (fun base => childPC base .finishMessage) same.start
    · have ret (s : Cpu) : MsgFinish.X86_64.continuation (first s) = sitePC s.rip 9 :=
        Bucket.X86_64.read_write_word _ _ _
      rw [ret,ret,same.start]
  have finish := links.finish.publicTrace auth auth' _ _ _ _ _ _
    (a.origin.enter a.finish) (b.origin.enter b.finish) eq p1.finish p2.finish
  have target : c.base = d.base := by
    rw [a.target,b.target,same.start]
  have comp : SendMessage.X86_64.Comparable c d (sendCall initial.rip u) (sendCall other.rip u') :=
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

end Discv5.Reply.X86_64
