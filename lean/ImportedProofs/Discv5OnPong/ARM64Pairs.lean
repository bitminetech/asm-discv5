import ImportedProofs.Discv5OnPong.ARM64Comparable
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i d' code other}

theorem MatchArgs.agree (h : MatchArgs l i u) (data : Supplied l i d u.mem) (k : Nat) (small : k < 32) :
    Agrees (RequestMatch.ARM64.slotData u k) (i.requests k) := by
  have loc : RequestMatch.ARM64.slotAddress (RequestMatch.ARM64.table u) k = (record l k).base := by
    rw [RequestMatch.ARM64.slotAddress,h.table data]
    exact offset_record l k
  unfold RequestMatch.ARM64.slotData
  rw [loc]
  exact data.routing.slots k small

theorem MatchArgs.matches (h : MatchArgs l i u) (data : Supplied l i d u.mem) :
    Matches (RequestMatch.ARM64.query u) (needle i) := by
  unfold RequestMatch.ARM64.query
  rw [h.nodeId,h.endpoint]
  exact ⟨h.kind,h.id,data.sender,data.source⟩

theorem identify_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .request_match) (sitePC initial.pc 26))
    (h' : Handoff l code other s' u' (childPC other.pc .request_match) (sitePC other.pc 26))
    (a : MatchArgs l i u) (b : MatchArgs l i u')
    (data : Supplied l i d u.mem) (data' : Supplied l i d' u'.mem) :
    RequestMatch.ARM64.PublicEq u u' := by
  have aQ := a.matches data
  have bQ := b.matches data'
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .request_match) same.start).trans h'.pc.symm)),(by simp only [RequestMatch.ARM64.stack,h.sp,h'.sp]),
    h.back.trans ((congrArg (fun p => sitePC p 26) same.start).trans h'.back.symm),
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

theorem find_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .node_find) (sitePC initial.pc 81))
    (h' : Handoff l code other s' u' (childPC other.pc .node_find) (sitePC other.pc 81))
    (a : FindArgs l (indexOf i) u) (b : FindArgs l (indexOf i) u')
    (data : Searchable l i (indexOf i) u.mem) (data' : Searchable l i (indexOf i) u'.mem) :
    NodeFind.ARM64.PublicEq u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .node_find) same.start).trans h'.pc.symm)),(by simp only [NodeFind.ARM64.stack,h.sp,h'.sp]),
    h.back.trans ((congrArg (fun p => sitePC p 81) same.start).trans h'.back.symm),
    a.context.trans b.context.symm,a.needle.trans b.needle.symm,
    (a.table data).trans (b.table data').symm,?_,
    (a.result d data).trans (b.result d' data').symm⟩
  intro j small
  have left : (NodeFind.ARM64.slotData u j).marker = (i.nodes j).marker := by
    unfold NodeFind.ARM64.slotData
    rw [NodeFind.ARM64.slotAddress,a.table data,Nat.mul_comm]
    exact (data.peers j small).1
  have right : (NodeFind.ARM64.slotData u' j).marker = (i.nodes j).marker := by
    unfold NodeFind.ARM64.slotData
    rw [NodeFind.ARM64.slotAddress,b.table data',Nat.mul_comm]
    exact (data'.peers j small).1
  exact congrArg (fun b => b != 0#8) (left.trans right.symm)

theorem reserve_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .action) (sitePC initial.pc 55))
    (h' : Handoff l code other s' u' (childPC other.pc .action) (sitePC other.pc 55))
    (a : ActionArgs l u) (b : ActionArgs l u')
    (data : Supplied l i d u.mem) (data' : Supplied l i d' u'.mem) :
    Action.ARM64.SamePublic u u' := by
  exact ⟨(h.pc.trans ((congrArg (fun p => childPC p .action) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
    h.back.trans ((congrArg (fun p => sitePC p 55) same.start).trans h'.back.symm),
    a.field.trans b.field.symm,(a.buffer data).trans (b.buffer data').symm,
    (a.capacity data).trans (same.capacity.trans (b.capacity data').symm),
    (a.used data).trans (same.used.trans (b.used data').symm),a.bytes.trans b.bytes.symm⟩

theorem copyIP_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .copy) (sitePC initial.pc 70))
    (h' : Handoff l code other s' u' (childPC other.pc .copy) (sitePC other.pc 70))
    (a : CopyArgs (baseAt l d 32) (addr l s.mem (ipRoot l i.query)) (seen i).bytes.length u) (b : CopyArgs (baseAt l d' 32) (addr l s'.mem (ipRoot l i.query)) (seen i).bytes.length u')
    (live : ipRoot l i.query ≠ 0#64)
    (offset : OnPong.start s.mem (ipRoot l i.query) = OnPong.start initial.mem (ipRoot l i.query))
    (offset' : OnPong.start s'.mem (ipRoot l i.query) = OnPong.start other.mem (ipRoot l i.query)) :
    Copy.ARM64.PublicEq u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .copy) same.start).trans h'.pc.symm)),a.ptr.trans ((same.base_eq _).trans b.ptr.symm),
    ?_,a.length.trans b.length.symm,
    h.sp.trans h'.sp.symm,h.back.trans ((congrArg (fun p => sitePC p 70) same.start).trans h'.back.symm)⟩
  rw [a.src,b.src,addr,addr,offset,offset']
  rw [show OnPong.start initial.mem (ipRoot l i.query) = OnPong.start other.mem (ipRoot l i.query) from same.offsets 2 (by decide) live]

theorem copyId_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.pc .copy) (sitePC initial.pc 74))
    (h' : Handoff l code other s' u' (childPC other.pc .copy) (sitePC other.pc 74))
    (a : CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 u) (b : CopyArgs (baseAt l d' 48) (l.scratch.base+176) 32 u') :
    Copy.ARM64.PublicEq u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .copy) same.start).trans h'.pc.symm)),a.ptr.trans ((same.base_eq _).trans b.ptr.symm),
    a.src.trans b.src.symm,a.length.trans b.length.symm,
    h.sp.trans h'.sp.symm,h.back.trans ((congrArg (fun p => sitePC p 74) same.start).trans h'.back.symm)⟩

end Discv5.OnPong.ARM64
