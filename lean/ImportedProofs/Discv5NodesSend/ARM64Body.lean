import ImportedProofs.Discv5NodesSend.ARM64Opening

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

variable {c : SendMessage.ARM64.Context l i (Reply.loan l (loan l code))} {k : Nat} {rec : Record} {d : Round}

theorem Here.test (o : Start l i r code initial) (cur : Here l r code initial k (assembled r k) 19 s)
    (bound : k ≤ r.records.length) : more s ↔ k < r.records.length := by
  unfold more
  rw [cur.idx,cur.limit]
  have done := o.source.complete bound
  omega

structure CopiedAt (l : Layout) (r : Request) (initial : State)
    (k : Nat) (rec : Record) (d : Round) (s u w : State) : Prop where
  toRecord : d.toRecord = (readTrace initial.pc l.scratch.base (index r k) ++ (recordEvents initial.pc))
  selected : Selected r initial k s
  recordEntry : Discv5.Requirements.ResultRecord.ARM64.Entry (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s))
  recordArgs : RecordArgs l rec (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s))
  recordRun : Discv5.Requirements.ResultRecord.ARM64.Completed (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s)) u d.record
  toCopy : d.toCopy = (copyEvents initial.pc)
  copyEntry : Copy.ARM64.Entry (copyCall initial.pc u)
  copyArgs : CopyArgs l (assembled r k) rec (copyCall initial.pc u)
  copyRun : Copy.ARM64.Completed (copyCall initial.pc u) w d.copy
  advance : d.advance = (nextTrace initial.pc)

def Iteration (initial : State) (s : State) (d : Round) (t : State) : Prop :=
  ∃ b u z w,
    Replay initial.pc (continuation initial) s d.toRecord b ∧ d.toRecord.length = 5 ∧
    Discv5.Requirements.ResultRecord.ARM64.Completed b u d.record ∧
    Replay initial.pc (continuation initial) u d.toCopy z ∧ d.toCopy.length = 4 ∧
    Copy.ARM64.Completed z w d.copy ∧
    Replay initial.pc (continuation initial) w d.advance t ∧ d.advance.length = 3

namespace Interface
variable (h : Interface r c initial)
include h

theorem iterate (reach : Selected r initial k s) (cur : Here l r code initial k (assembled r k) 21 s)
    (fit : k < r.records.length) (item : rec = r.records[k]) :
    ∃ d t, Iteration initial s d t ∧ d.branch = (selectTrace initial.pc) ∧ d.steps ≤ 2200 := by
  have o := h.origin
  have m : rec ∈ r.records := by rw [item]; exact List.getElem_mem fit
  have room : (assembled r k).length + rec.bytes.length ≤ (response r).payload.length := by
    rw [item]
    exact assembled_space fit
  have ptr : s.mem.read64 (cell l.scratch.base (index r k)) = rec.selector := by
    exact ((cur.source o).selected k fit).trans (congrArg Record.selector item.symm)
  obtain ⟨p1,f1,a1,e1⟩ := cur.record o m ptr (h.recordRead _ _ _ reach fit item) (h.selector _ _ _ reach fit item)
    (h.recordMap _ _ _ reach fit item)
  obtain ⟨u,xs1,r1,_,b1⟩ := (links.record.termination (recordCall initial.pc (picked initial.pc l.scratch.base rec.selector s)) e1).1
  have borrowed : Borrowed l r initial k rec u := ⟨_,_,reach,r1⟩
  have ready := f1.record a1 e1 r1
  obtain ⟨addr,len⟩ := a1.returned e1 r1
  obtain ⟨p2,f2,a2,e2⟩ := ready.copy o m addr len room (h.copyRead _ _ _ borrowed fit item)
    (h.copyMap _ _ _ borrowed fit item)
  obtain ⟨w,xs2,r2,_,_,b2,_⟩ := links.copy.termination (copyCall initial.pc u) e2
  have copied : Copied l r initial k rec w := ⟨_,_,borrowed,r2⟩
  have wr := f2.copy o a2 room e2 r2
  rw [item,← assembled_step fit] at wr
  obtain ⟨p3,f3⟩ := wr.next o (h.nextRead _ _ _ copied fit item)
  let d : Round := ⟨(selectTrace initial.pc),(readTrace initial.pc l.scratch.base (index r k) ++ (recordEvents initial.pc)),xs1,(copyEvents initial.pc),xs2,(nextTrace initial.pc)⟩
  refine ⟨d,(nextLoop initial.pc w),⟨_,u,_,w,p1,rfl,r1,p2,rfl,r2,p3,rfl⟩,rfl,?_⟩
  unfold Discv5.Requirements.ResultRecord.ARM64.bound at b1
  rw [a2.length] at b2
  have := a2.lease.canonical.2
  change 2 + 5 + xs1.length + 4 + xs2.length + 3 ≤ 2200
  omega

theorem iteration (reach : Selected r initial k s) (cur : Here l r code initial k (assembled r k) 21 s)
    (fit : k < r.records.length) (item : rec = r.records[k])
    (it : Iteration initial s d t) :
    Here l r code initial (k+1) (assembled r (k+1)) 19 t ∧ ∃ u w, CopiedAt l r initial k rec d s u w := by
  obtain ⟨b,u,z,w,s1,l1,r1,s2,l2,r2,s3,l3⟩ := it
  have o := h.origin
  have m : rec ∈ r.records := by rw [item]; exact List.getElem_mem fit
  have room : (assembled r k).length + rec.bytes.length ≤ (response r).payload.length := by
    rw [item]
    exact assembled_space fit
  have ptr : s.mem.read64 (cell l.scratch.base (index r k)) = rec.selector := by
    exact ((cur.source o).selected k fit).trans (congrArg Record.selector item.symm)
  obtain ⟨p1,f1,a1,e1⟩ := cur.record o m ptr (h.recordRead _ _ _ reach fit item) (h.selector _ _ _ reach fit item)
    (h.recordMap _ _ _ reach fit item)
  obtain ⟨rfl,obs1⟩ := s1.segment_unique p1 l1
  have borrowed : Borrowed l r initial k rec u := ⟨_,_,reach,r1⟩
  have ready := f1.record a1 e1 r1
  obtain ⟨addr,len⟩ := a1.returned e1 r1
  obtain ⟨p2,f2,a2,e2⟩ := ready.copy o m addr len room (h.copyRead _ _ _ borrowed fit item)
    (h.copyMap _ _ _ borrowed fit item)
  obtain ⟨rfl,obs2⟩ := s2.segment_unique p2 l2
  have copied : Copied l r initial k rec w := ⟨_,_,borrowed,r2⟩
  have wr := f2.copy o a2 room e2 r2
  rw [item,← assembled_step fit] at wr
  obtain ⟨p3,f3⟩ := wr.next o (h.nextRead _ _ _ copied fit item)
  obtain ⟨rfl,obs3⟩ := s3.segment_unique p3 l3
  exact ⟨f3,u,w,obs1,reach,e1,a1,r1,obs2,e2,a2,r2,obs3⟩

end Interface
end Discv5.NodesSend.ARM64
