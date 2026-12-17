import ImportedProofs.Discv5NodesSend.X86_64Outcome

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
variable {initial s t : Cpu} {auth auth' : MsgFinish.X86_64.Authority}

open Discv5.NodeAdd.X86_64 (spillAddress)
variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))} {other v v' : Cpu} {e f : Trace}

structure Comparable (c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code)))
    (d : SendMessage.X86_64.Context l k (Reply.loan l (loan l code))) (initial other : Cpu) : Prop where
  choices : SendMessage.PublicChoice i k
  bind : c.bind = d.bind
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp

theorem local_trace (same : Comparable c c' initial other) :
    (startTrace initial) = (startTrace other) ∧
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

variable (a : Interface auth r c initial) (b : Interface auth' r c' other)
    (same : Comparable c c' initial other)

include a b same

theorem opening_trace {e f : Opening} {u w t u' w' t' : Cpu}
    (p1 : OpenedAt auth l r initial e u w t)
    (p2 : OpenedAt auth' l r other f u' w' t') : e = f := by
  have eq0 : ReqidOut.X86_64.PublicEq (first initial) (first other) := by
    have left := a.origin.id_args
    have right := b.origin.id_args
    refine ⟨congrArg (fun base => childPC base .identifier) same.start,left.sp.trans right.sp.symm,left.work.trans right.work.symm,?_,
      BitVec.eq_of_toNat_eq (left.size.trans right.size.symm),left.bytes.trans right.bytes.symm⟩
    have ret (i : Cpu) : ReqidOut.X86_64.continuation (first i) = sitePC i.rip 13 :=
      Bucket.X86_64.read_write_word _ _ _
    rw [ret,ret,same.start]
  have tr0 := links.finish.publicTrace _ _ _ _ _ _ _ _
    p1.idEntry p2.idEntry eq0 p1.idRun p2.idRun
  have step0 : e.toId = f.toId := by
    rw [p1.idSegment,p2.idSegment,(local_trace same).1]
  have eq1 : RLPUInt.X86_64.SamePublic (scalarCall initial.rip u) (scalarCall other.rip u') := by
    have left := p1.totalArgs
    have right := p2.totalArgs
    refine ⟨congrArg (fun base => childPC base .scalar) same.start,left.ptr.trans right.ptr.symm,left.valueEq.trans right.valueEq.symm,left.sp.trans right.sp.symm,?_⟩
    have ret (i s : Cpu) : RLPUInt.X86_64.continuation (scalarCall i.rip s) = sitePC i.rip 16 :=
      Bucket.X86_64.read_write_word _ _ _
    rw [ret,ret,same.start]
  have tr1 := links.scalar.publicTrace _ _ _ _ _ _ _ _
    p1.totalEntry p2.totalEntry eq1 p1.totalRun p2.totalRun
  have step1 : e.toTotal = f.toTotal := by
    rw [p1.totalSegment,p2.totalSegment,same.start,stack,stack,same.stack]
  have eq2 : RLPHeader.X86_64.SamePublic (headerCall initial.rip w) (headerCall other.rip w') := by
    have left := p1.listArgs
    have right := p2.listArgs
    refine ⟨congrArg (fun base => childPC base .header) same.start,left.ptr.trans right.ptr.symm,left.valueEq.trans right.valueEq.symm,left.isList.trans right.isList.symm,left.sp.trans right.sp.symm,?_⟩
    have ret (i s : Cpu) : RLPHeader.X86_64.continuation (headerCall i.rip s) = sitePC i.rip 20 :=
      Bucket.X86_64.read_write_word _ _ _
    rw [ret,ret,same.start]
  have tr2 := links.header.publicTrace _ _ _ _ _ _ _ _
    p1.listEntry p2.listEntry eq2 p1.listRun p2.listRun
  have step2 : e.toList = f.toList := by
    rw [p1.listSegment,p2.listSegment,same.start,stack,stack,same.stack]
  have beginEq : e.beginLoop = f.beginLoop := by
    rw [p1.beginTrace,p2.beginTrace,same.start]
  cases e
  cases f
  simp only [Opening.mk.injEq]
  exact ⟨step0,tr0,step1,tr1,step2,tr2,beginEq⟩

end Discv5.NodesSend.X86_64
