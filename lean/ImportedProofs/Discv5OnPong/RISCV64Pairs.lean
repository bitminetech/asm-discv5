import ImportedProofs.Discv5OnPong.RISCV64Comparable
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

theorem MatchArgs.agree (h : MatchArgs l i u) (data : Supplied l i d (ramView p u)) (k : Nat) (small : k < 32) :
    Agrees (RequestMatch.RISCV64.slotData p u k) (i.requests k) := by
  have loc : RequestMatch.RISCV64.slotAddress (RequestMatch.RISCV64.table p u) k = (record l k).base := by
    rw [RequestMatch.RISCV64.slotAddress,h.table data]
    exact offset_record l k
  unfold RequestMatch.RISCV64.slotData
  rw [loc]
  simp only [← view_word]
  exact data.routing.slots k small

theorem MatchArgs.matches (h : MatchArgs l i u) (data : Supplied l i d (ramView p u)) :
    Matches (RequestMatch.RISCV64.query p u) (needle i) := by
  unfold RequestMatch.RISCV64.query
  rw [h.nodeId,h.endpoint,h.kind,h.id]
  exact ⟨rfl,rfl,data.sender,data.source⟩

theorem identify_public (_same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .request_match) (sitePC base 33))
    (h' : Handoff p base l code other s' u' (childPC base .request_match) (sitePC base 33))
    (a : MatchArgs l i u) (b : MatchArgs l i u')
    (data : Supplied l i d (ramView p u)) (data' : Supplied l i d' (ramView p u')) :
    RequestMatch.RISCV64.PublicEq p p u u' := by
  have aQ := a.matches data
  have bQ := b.matches data'
  refine ⟨(by rw [RequestMatch.RISCV64.stackPointer,RequestMatch.RISCV64.stackPointer,h.sp,h'.sp]),
    h.back.trans h'.back.symm,
    a.context.trans b.context.symm,a.nodeId.trans b.nodeId.symm,
    a.endpoint.trans b.endpoint.symm,(a.table data).trans (b.table data').symm,
    ?_,?_,?_,?_,(a.result data).trans (b.result data').symm⟩
  · intro j hj
    rw [(a.agree data j hj).marker,(b.agree data' j hj).marker]
  · intro j hj _
    rw [(a.agree data j hj).kind,(b.agree data' j hj).kind,aQ.kind,bQ.kind]
  · intro j hj _ _
    rw [(a.agree data j hj).id,(b.agree data' j hj).id,aQ.id,bQ.id]
  · intro j hj _ _ _
    exact congrArg (fun w => w == 1#64)
      ((compare_eq (a.agree data j hj).peer aQ.peer).trans
        (compare_eq (b.agree data' j hj).peer bQ.peer).symm)

theorem find_public (_same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .node_find) (sitePC base 89))
    (h' : Handoff p base l code other s' u' (childPC base .node_find) (sitePC base 89))
    (a : FindArgs l (indexOf i) u) (b : FindArgs l (indexOf i) u')
    (data : Searchable l i (indexOf i) (ramView p u)) (data' : Searchable l i (indexOf i) (ramView p u')) :
    NodeFind.RISCV64.PublicEq p p u u' := by
  refine ⟨(by rw [NodeFind.RISCV64.stackPointer,NodeFind.RISCV64.stackPointer,h.sp,h'.sp]),
    h.back.trans h'.back.symm,
    a.context.trans b.context.symm,a.needle.trans b.needle.symm,
    (a.table data).trans (b.table data').symm,?_,
    (a.result d data).trans (b.result d' data').symm⟩
  intro j small
  have left : (NodeFind.RISCV64.slotData p u j).marker = (i.nodes j).marker := by
    unfold NodeFind.RISCV64.slotData
    rw [NodeFind.RISCV64.slotAddress,a.table data,Nat.mul_comm]
    exact (data.peers j small).1
  have right : (NodeFind.RISCV64.slotData p u' j).marker = (i.nodes j).marker := by
    unfold NodeFind.RISCV64.slotData
    rw [NodeFind.RISCV64.slotAddress,b.table data',Nat.mul_comm]
    exact (data'.peers j small).1
  exact congrArg (fun b => b != 0#8) (left.trans right.symm)

theorem reserve_public (same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .action) (sitePC base 62))
    (h' : Handoff p base l code other s' u' (childPC base .action) (sitePC base 62))
    (a : ActionArgs l u) (b : ActionArgs l u')
    (data : Supplied l i d (ramView p u)) (data' : Supplied l i d' (ramView p u')) :
    Action.RISCV64.SamePublic p p u u' := by
  exact ⟨(by rw [stackPointer,stackPointer,h.sp,h'.sp]),
    h.back.trans h'.back.symm,
    a.field.trans b.field.symm,(a.buffer data).trans (b.buffer data').symm,
    (a.capacity data).trans (same.capacity.trans (b.capacity data').symm),
    (a.used data).trans (same.used.trans (b.used data').symm),a.bytes.trans b.bytes.symm⟩

theorem copyIP_public (same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .copy) (sitePC base 78))
    (h' : Handoff p base l code other s' u' (childPC base .copy) (sitePC base 78))
    (a : CopyArgs (baseAt l d 32) (addr l (ramView p s) (ipRoot l i.query)) (seen i).bytes.length u) (b : CopyArgs (baseAt l d' 32) (addr l (ramView p s') (ipRoot l i.query)) (seen i).bytes.length u')
    (live : ipRoot l i.query ≠ 0#64)
    (offset : OnPong.start (ramView p s) (ipRoot l i.query) = OnPong.start (ramView p initial) (ipRoot l i.query))
    (offset' : OnPong.start (ramView p s') (ipRoot l i.query) = OnPong.start (ramView p other) (ipRoot l i.query)) :
    Copy.RISCV64.SamePublic u u' := by
  refine ⟨a.ptr.trans ((same.base_eq _).trans b.ptr.symm),
    ?_,a.length.trans b.length.symm,
    h.sp.trans h'.sp.symm,h.back.trans h'.back.symm⟩
  rw [a.src,b.src,addr,addr,offset,offset']
  rw [show OnPong.start (ramView p initial) (ipRoot l i.query) = OnPong.start (ramView p other) (ipRoot l i.query) from same.offsets 2 (by decide) live]

theorem copyId_public (same : Comparable c c')
    (h : Handoff p base l code initial s u (childPC base .copy) (sitePC base 82))
    (h' : Handoff p base l code other s' u' (childPC base .copy) (sitePC base 82))
    (a : CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 u) (b : CopyArgs (baseAt l d' 48) (l.scratch.base+176) 32 u') :
    Copy.RISCV64.SamePublic u u' := by
  refine ⟨a.ptr.trans ((same.base_eq _).trans b.ptr.symm),
    a.src.trans b.src.symm,a.length.trans b.length.symm,
    h.sp.trans h'.sp.symm,h.back.trans h'.back.symm⟩

end Discv5.OnPong.RISCV64
