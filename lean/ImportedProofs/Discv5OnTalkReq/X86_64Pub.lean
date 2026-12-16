import ImportedProofs.Discv5OnTalkReq.X86_64Path

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open Discv5.NodeAdd.X86_64 (spillAddress)
variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {v : Cpu} {k : Input} {d : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))}
    {other w : Cpu} {e f : Trace} {auth' : MsgFinish.X86_64.Authority}

structure Comparable (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (d : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) (initial other : Cpu) : Prop where
  choices : SendMessage.PublicChoice i k
  bind : c.bind = d.bind
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp

theorem local_trace (id : Id) (same : Comparable c d initial other) :
    (startTrace initial) = (startTrace other) ∧ (middle initial.rip (stack initial).base l id) = (middle other.rip (stack other).base l id) ∧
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

theorem public_trace (a : Interface auth id c initial) (b : Interface auth' id d other)
    (same : Comparable c d initial other)
    (run : Execution c initial e v) (run' : Execution d other f w) : e = f := by
  obtain ⟨u,z,p1⟩ := (decompose a run).1
  obtain ⟨u',z',p2⟩ := (decompose b run').1
  have eq : ReqidOut.X86_64.PublicEq (first initial) (first other) := by
    have work := a.origin.args.work.trans b.origin.args.work.symm
    have len := BitVec.eq_of_toNat_eq (a.origin.args.size.trans b.origin.args.size.symm)
    have bytes := a.origin.args.bytes.trans b.origin.args.bytes.symm
    refine ⟨?_, a.origin.args.sp.trans b.origin.args.sp.symm,work,?_,len,bytes⟩
    · exact congrArg (fun base => childPC base .identifier) same.start
    · have ret (s : Cpu) : ReqidOut.X86_64.continuation (first s) = sitePC s.rip 9 :=
        Bucket.X86_64.read_write_word _ _ _
      rw [ret,ret,same.start]
  have finish := links.finish.publicTrace (access auth) (access auth') _ _ _ _ _ _
    (a.origin.enter a.finish) (b.origin.enter b.finish) eq p1.finish p2.finish
  have left := (a.send p1.finish).2.1
  have right := (b.send p2.finish).2.1
  have comp : Reply.X86_64.Comparable (response id) (response id) c d (second initial.rip u) (second other.rip u') := by
    refine ⟨rfl,same.choices,same.bind,?_,?_⟩
    · rw [left.pc,right.pc,same.start]
    · rw [left.sp,right.sp]
  have send := links.send.publicTrace auth auth' l i k (response id) (response id) (loan l code) c d _ _
    p1.entry p2.entry comp _ _ _ _ p1.send p2.send
  obtain ⟨front,midEq,last⟩ := local_trace id same
  have pre := p1.pre.trans (front.trans p2.pre.symm)
  have mid := p1.setup.trans (midEq.trans p2.setup.symm)
  have post := p1.post.trans (last.trans p2.post.symm)
  cases e
  cases f
  simp only [Trace.mk.injEq]
  exact ⟨pre,finish,mid,send,post⟩

end Discv5.OnTalkReq.X86_64
