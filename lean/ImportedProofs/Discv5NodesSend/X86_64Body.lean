import ImportedProofs.Discv5NodesSend.X86_64Opening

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
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {c : SendMessage.X86_64.Context l i (Reply.loan l (loan l code))} {k : Nat} {rec : Record} {d : Round}

theorem Here.test (o : Start l i r code initial) (cur : Here l r code initial k (assembled r k) 21 s)
    (bound : k ≤ r.records.length) : more s ↔ k < r.records.length := by
  unfold more
  rw [cur.idx,cur.limit]
  have done := o.source.complete bound
  omega

structure CopiedAt (auth : MsgFinish.X86_64.Authority) (l : Layout) (r : Request) (initial : Cpu)
    (k : Nat) (rec : Record) (d : Round) (s u w : Cpu) : Prop where
  toRecord : d.toRecord = (readTrace initial.rip l.scratch.base (index r k) ++ (recordEvents initial.rip (stack initial).base))
  selected : Selected r initial k s
  recordEntry : Discv5.Requirements.ResultRecord.X86_64.Entry (recordAuthority auth) (recordCall initial.rip (picked initial.rip rec.selector s))
  recordArgs : RecordArgs l rec (recordCall initial.rip (picked initial.rip rec.selector s))
  recordRun : Discv5.Requirements.ResultRecord.X86_64.Completed (recordCall initial.rip (picked initial.rip rec.selector s)) u d.record
  toCopy : d.toCopy = (copyEvents initial.rip (stack initial).base)
  copyEntry : Copy.X86_64.Entry (copyAuthority auth) (copyCall initial.rip u)
  copyArgs : CopyArgs l (assembled r k) rec (copyCall initial.rip u)
  copyRun : Copy.X86_64.Completed (copyCall initial.rip u) w d.copy
  advance : d.advance = (nextTrace initial.rip)

def Iteration (initial : Cpu) (s : Cpu) (d : Round) (t : Cpu) : Prop :=
  ∃ b u z w,
    Replay initial.rip (continuation initial) s d.toRecord b ∧ d.toRecord.length = 3 ∧
    Discv5.Requirements.ResultRecord.X86_64.Completed b u d.record ∧
    Replay initial.rip (continuation initial) u d.toCopy z ∧ d.toCopy.length = 3 ∧
    Copy.X86_64.Completed z w d.copy ∧
    Replay initial.rip (continuation initial) w d.advance t ∧ d.advance.length = 3

namespace Interface
variable (h : Interface auth r c initial)
include h

theorem iterate (reach : Selected r initial k s) (cur : Here l r code initial k (assembled r k) 23 s)
    (fit : k < r.records.length) (item : rec = r.records[k]) :
    ∃ d t, Iteration initial s d t ∧ d.branch = (selectTrace initial.rip) ∧ d.steps ≤ 2200 := by
  have o := h.origin
  have m : rec ∈ r.records := by rw [item]; exact List.getElem_mem fit
  have room : (assembled r k).length + rec.bytes.length ≤ (response r).payload.length := by
    rw [item]
    exact assembled_space fit
  have ptr : s.mem.readSize .q (cell l.scratch.base (index r k)) = rec.selector := by
    rw [byteView_read64]
    exact ((cur.source o).selected k fit).trans (congrArg Record.selector item.symm)
  obtain ⟨p1,f1,a1,e1⟩ := cur.record o m (assembled_fit r k) ptr
    (h.recordMap _ _ _ reach fit item)
  obtain ⟨u,xs1,r1,b1⟩ := (links.record.termination (recordAuthority auth) (recordCall initial.rip (picked initial.rip rec.selector s)) e1).1
  have borrowed : Borrowed l r initial k rec u := ⟨_,_,reach,r1⟩
  have ready := f1.record o a1 e1 r1
  obtain ⟨addr,len⟩ := a1.returned e1 r1
  obtain ⟨p2,f2,a2,e2⟩ := ready.copy o m (assembled_fit r k) addr len room
    (h.copyMap _ _ _ borrowed fit item)
  obtain ⟨w,xs2,r2,_,b2⟩ := (links.copy.termination (copyAuthority auth) (copyCall initial.rip u) e2).1
  have copied : Copied l r initial k rec w := ⟨_,_,borrowed,r2⟩
  have wr := f2.copy o a2 room e2 r2
  rw [item,← assembled_step fit] at wr
  obtain ⟨p3,f3⟩ := wr.next o
  let d : Round := ⟨(selectTrace initial.rip),(readTrace initial.rip l.scratch.base (index r k) ++ (recordEvents initial.rip (stack initial).base)),xs1,(copyEvents initial.rip (stack initial).base),xs2,(nextTrace initial.rip)⟩
  refine ⟨d,(nextLoop initial.rip w),⟨_,u,_,w,p1,rfl,r1,p2,rfl,r2,p3,rfl⟩,rfl,?_⟩
  unfold Discv5.Requirements.ResultRecord.X86_64.bound at b1
  rw [a2.count,a2.lease.size_eq] at b2
  have := a2.lease.canonical.2
  change 2 + 3 + xs1.length + 3 + xs2.length + 3 ≤ 2200
  omega

theorem iteration (reach : Selected r initial k s) (cur : Here l r code initial k (assembled r k) 23 s)
    (fit : k < r.records.length) (item : rec = r.records[k])
    (it : Iteration initial s d t) :
    Here l r code initial (k+1) (assembled r (k+1)) 21 t ∧ ∃ u w, CopiedAt auth l r initial k rec d s u w := by
  obtain ⟨b,u,z,w,s1,l1,r1,s2,l2,r2,s3,l3⟩ := it
  have o := h.origin
  have m : rec ∈ r.records := by rw [item]; exact List.getElem_mem fit
  have room : (assembled r k).length + rec.bytes.length ≤ (response r).payload.length := by
    rw [item]
    exact assembled_space fit
  have ptr : s.mem.readSize .q (cell l.scratch.base (index r k)) = rec.selector := by
    rw [byteView_read64]
    exact ((cur.source o).selected k fit).trans (congrArg Record.selector item.symm)
  obtain ⟨p1,f1,a1,e1⟩ := cur.record o m (assembled_fit r k) ptr
    (h.recordMap _ _ _ reach fit item)
  obtain ⟨rfl,obs1⟩ := s1.segment_unique p1 l1
  have borrowed : Borrowed l r initial k rec u := ⟨_,_,reach,r1⟩
  have ready := f1.record o a1 e1 r1
  obtain ⟨addr,len⟩ := a1.returned e1 r1
  obtain ⟨p2,f2,a2,e2⟩ := ready.copy o m (assembled_fit r k) addr len room
    (h.copyMap _ _ _ borrowed fit item)
  obtain ⟨rfl,obs2⟩ := s2.segment_unique p2 l2
  have copied : Copied l r initial k rec w := ⟨_,_,borrowed,r2⟩
  have wr := f2.copy o a2 room e2 r2
  rw [item,← assembled_step fit] at wr
  obtain ⟨p3,f3⟩ := wr.next o
  obtain ⟨rfl,obs3⟩ := s3.segment_unique p3 l3
  exact ⟨f3,u,w,obs1,reach,e1,a1,r1,obs2,e2,a2,r2,obs3⟩

end Interface
end Discv5.NodesSend.X86_64
