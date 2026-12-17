import ImportedProofs.Discv5NodesSend.RISCV64Opening

noncomputable section

namespace Discv5.NodesSend.RISCV64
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

variable {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {k : Nat} {rec : Record} {d : Round}

theorem Here.test (o : Start p base l i r code initial) (cur : Here p base l r code initial k (assembled r k) 26 s)
    (bound : k ≤ r.records.length) : more s ↔ k < r.records.length := by
  unfold more
  rw [cur.idx,cur.limit]
  change (index r k).toNat < r.hi.toNat ↔ _
  have done := o.source.complete bound
  omega

structure CopiedAt (p : Placement) (base : Address) (l : Layout) (r : Request) (initial : Machine)
    (k : Nat) (rec : Record) (d : Round) (s u w : Machine) : Prop where
  toRecord : d.toRecord = (readTrace base l.scratch.base (index r k) ++ (recordEvents base))
  selected : Selected p base r initial k s
  recordEntry : Discv5.Requirements.ResultRecord.RISCV64.Entry (view p (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base)) (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base)
  recordArgs : RecordArgs p l rec (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base)
  recordRun : Discv5.Requirements.ResultRecord.RISCV64.Completed (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base) u d.record
  toCopy : d.toCopy = (copyEvents base)
  copyEntry : Copy.RISCV64.Entry (ReqidOut.RISCV64.layout p) (childPC base .copy) (copyCall u base rec.size (rec.ptr l) (atField l (assembled r k).length))
  copyArgs : CopyArgs p l (assembled r k) rec (copyCall u base rec.size (rec.ptr l) (atField l (assembled r k).length))
  copyRun : Copy.RISCV64.Call (childPC base .copy) (copyCall u base rec.size (rec.ptr l) (atField l (assembled r k).length)) w d.copy
  advance : d.advance = (nextTrace base)

def Iteration (base : Address) (initial : Machine) (s : Machine) (d : Round) (t : Machine) : Prop :=
  ∃ b u z w,
    BodyReplay base (link initial) s d.toRecord b ∧ d.toRecord.length = 8 ∧
    Discv5.Requirements.ResultRecord.RISCV64.Completed b u d.record ∧
    BodyReplay base (link initial) u d.toCopy z ∧ d.toCopy.length = 4 ∧
    Copy.RISCV64.Call (childPC base .copy) z w d.copy ∧
    BodyReplay base (link initial) w d.advance t ∧ d.advance.length = 3

namespace Interface
variable (h : Interface base r c initial)
include h

theorem iterate (reach : Selected p base r initial k s) (cur : Here p base l r code initial k (assembled r k) 27 s)
    (fit : k < r.records.length) (item : rec = r.records[k]) :
    ∃ d t, Iteration base initial s d t ∧ d.branch = (selectTrace base) ∧ d.steps ≤ 2200 := by
  have o := h.origin
  have m : rec ∈ r.records := by rw [item]; exact List.getElem_mem fit
  have room : (assembled r k).length + rec.bytes.length ≤ (response r).payload.length := by
    rw [item]
    exact assembled_space fit
  have ptr : mappedBytes (view p s) (cell l.scratch.base (index r k)) 8 = rec.selector := by
    rw [← view_word]
    exact ((cur.source o).selected k fit).trans (congrArg Record.selector item.symm)
  obtain ⟨p1,f1,a1,e1⟩ := cur.record o m ptr (h.recordRead _ _ _ reach fit item) (h.selector _ _ _ reach fit item)
    (h.recordMap _ _ _ reach fit item)
  obtain ⟨u,xs1,r1,b1⟩ := (links.record.termination (view p (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base)) (recordCall (picked base l.scratch.base (index r k) rec.selector s) base l.scratch.base) e1).1
  have borrowed : Borrowed p base l r initial k rec u := ⟨_,_,reach,r1⟩
  have ready := f1.record a1 e1 r1
  obtain ⟨addr,len⟩ := a1.returned e1 r1
  obtain ⟨p2,f2,a2,e2⟩ := ready.copy o m addr len room (h.copyRead _ _ _ borrowed fit item)
    (h.copyMap _ _ _ borrowed fit item)
  obtain ⟨w,xs2,r2,b2⟩ := (links.copy.termination (ReqidOut.RISCV64.layout p) (childPC base .copy) (copyCall u base rec.size (rec.ptr l) (atField l (assembled r k).length)) e2).1
  have copied : Copied p base l r initial k rec w := ⟨_,_,borrowed,r2⟩
  have wr := f2.copy o a2 room e2 r2
  rw [item,← assembled_step fit] at wr
  obtain ⟨p3,f3⟩ := wr.next (h.nextRead _ _ _ copied fit item)
  let d : Round := ⟨(selectTrace base),(readTrace base l.scratch.base (index r k) ++ (recordEvents base)),xs1,(copyEvents base),xs2,(nextTrace base)⟩
  refine ⟨d,(nextLoop base (atField l (assembled r (k+1)).length) (index r k) w),⟨_,u,_,w,p1,rfl,r1,p2,rfl,r2,p3,rfl⟩,rfl,?_⟩
  unfold Discv5.Requirements.ResultRecord.RISCV64.bound at b1
  rw [a2.output] at b2
  change xs2.length = 7 * rec.bytes.length + 2 at b2
  have := a2.lease.canonical.2
  change 1 + 8 + xs1.length + 4 + xs2.length + 3 ≤ 2200
  omega

theorem iteration (reach : Selected p base r initial k s) (cur : Here p base l r code initial k (assembled r k) 27 s)
    (fit : k < r.records.length) (item : rec = r.records[k])
    (it : Iteration base initial s d t) :
    Here p base l r code initial (k+1) (assembled r (k+1)) 26 t ∧ ∃ u w, CopiedAt p base l r initial k rec d s u w := by
  obtain ⟨b,u,z,w,s1,l1,r1,s2,l2,r2,s3,l3⟩ := it
  have o := h.origin
  have m : rec ∈ r.records := by rw [item]; exact List.getElem_mem fit
  have room : (assembled r k).length + rec.bytes.length ≤ (response r).payload.length := by
    rw [item]
    exact assembled_space fit
  have ptr : mappedBytes (view p s) (cell l.scratch.base (index r k)) 8 = rec.selector := by
    rw [← view_word]
    exact ((cur.source o).selected k fit).trans (congrArg Record.selector item.symm)
  obtain ⟨p1,f1,a1,e1⟩ := cur.record o m ptr (h.recordRead _ _ _ reach fit item) (h.selector _ _ _ reach fit item)
    (h.recordMap _ _ _ reach fit item)
  obtain ⟨rfl,obs1⟩ := s1.segment_unique p1 l1
  have borrowed : Borrowed p base l r initial k rec u := ⟨_,_,reach,r1⟩
  have ready := f1.record a1 e1 r1
  obtain ⟨addr,len⟩ := a1.returned e1 r1
  obtain ⟨p2,f2,a2,e2⟩ := ready.copy o m addr len room (h.copyRead _ _ _ borrowed fit item)
    (h.copyMap _ _ _ borrowed fit item)
  obtain ⟨rfl,obs2⟩ := s2.segment_unique p2 l2
  have copied : Copied p base l r initial k rec w := ⟨_,_,borrowed,r2⟩
  have wr := f2.copy o a2 room e2 r2
  rw [item,← assembled_step fit] at wr
  obtain ⟨p3,f3⟩ := wr.next (h.nextRead _ _ _ copied fit item)
  obtain ⟨rfl,obs3⟩ := s3.segment_unique p3 l3
  exact ⟨f3,u,w,obs1,reach,e1,a1,r1,obs2,e2,a2,r2,obs3⟩

end Interface
end Discv5.NodesSend.RISCV64
