import ImportedProofs.Discv5OnPong.X86_64Comparable
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

theorem MatchArgs.agree (h : MatchArgs l i u) (data : Supplied l i d (byteView u.mem)) (k : Nat) (small : k < 32) :
    Agrees (RequestMatch.X86_64.slotData u k) (i.requests k) := by
  have loc : RequestMatch.X86_64.slotAddress (RequestMatch.X86_64.table u) k = (record l k).base := by
    rw [RequestMatch.X86_64.slotAddress,h.table data]
    exact offset_record l k
  unfold RequestMatch.X86_64.slotData
  rw [loc]
  simp only [byteView_read64]
  exact data.routing.slots k small

theorem MatchArgs.matches (h : MatchArgs l i u) (data : Supplied l i d (byteView u.mem)) :
    Matches (RequestMatch.X86_64.query u) (needle i) := by
  unfold RequestMatch.X86_64.query
  rw [h.nodeId,h.endpoint]
  exact ⟨h.kind,h.id,data.sender,data.source⟩

theorem identify_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .request_match) (sitePC initial.rip 26))
    (h' : Handoff l code other s' u' (childPC other.rip .request_match) (sitePC other.rip 26))
    (a : MatchArgs l i u) (b : MatchArgs l i u')
    (data : Supplied l i d (byteView u.mem)) (data' : Supplied l i d' (byteView u'.mem)) :
    RequestMatch.X86_64.PublicEq u u' := by
  have aQ := a.matches data
  have bQ := b.matches data'
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .request_match) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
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
    (h : Handoff l code initial s u (childPC initial.rip .node_find) (sitePC initial.rip 83))
    (h' : Handoff l code other s' u' (childPC other.rip .node_find) (sitePC other.rip 83))
    (a : FindArgs l (indexOf i) u) (b : FindArgs l (indexOf i) u')
    (data : Searchable l i (indexOf i) (byteView u.mem)) (data' : Searchable l i (indexOf i) (byteView u'.mem)) :
    NodeFind.X86_64.PublicEq u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .node_find) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
    h.back.trans ((congrArg (fun p => sitePC p 83) same.start).trans h'.back.symm),
    a.context.trans b.context.symm,a.needle.trans b.needle.symm,
    (a.table data).trans (b.table data').symm,?_,
    (a.result d data).trans (b.result d' data').symm⟩
  intro j small
  have left : (NodeFind.X86_64.slotData u j).marker = (i.nodes j).marker := by
    unfold NodeFind.X86_64.slotData
    rw [NodeFind.X86_64.slotAddress,a.table data,Nat.mul_comm]
    exact (data.peers j small).1
  have right : (NodeFind.X86_64.slotData u' j).marker = (i.nodes j).marker := by
    unfold NodeFind.X86_64.slotData
    rw [NodeFind.X86_64.slotAddress,b.table data',Nat.mul_comm]
    exact (data'.peers j small).1
  exact congrArg (fun b => b != 0#8) (left.trans right.symm)

theorem reserve_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .action) (sitePC initial.rip 57))
    (h' : Handoff l code other s' u' (childPC other.rip .action) (sitePC other.rip 57))
    (a : ActionArgs l u) (b : ActionArgs l u')
    (data : Supplied l i d (byteView u.mem)) (data' : Supplied l i d' (byteView u'.mem)) :
    Action.X86_64.SamePublic u u' := by
  exact ⟨(h.pc.trans ((congrArg (fun p => childPC p .action) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
    h.back.trans ((congrArg (fun p => sitePC p 57) same.start).trans h'.back.symm),
    a.field.trans b.field.symm,(a.buffer data).trans (b.buffer data').symm,
    (a.capacity data).trans (same.capacity.trans (b.capacity data').symm),
    (a.used data).trans (same.used.trans (b.used data').symm),a.bytes.trans b.bytes.symm⟩

theorem copyIP_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .copy) (sitePC initial.rip 72))
    (h' : Handoff l code other s' u' (childPC other.rip .copy) (sitePC other.rip 72))
    (a : CopyArgs (baseAt l d 32) (addr l (byteView s.mem) (ipRoot l i.query)) (seen i).bytes.length u) (b : CopyArgs (baseAt l d' 32) (addr l (byteView s'.mem) (ipRoot l i.query)) (seen i).bytes.length u')
    (live : ipRoot l i.query ≠ 0#64)
    (offset : OnPong.start (byteView s.mem) (ipRoot l i.query) = OnPong.start (byteView initial.mem) (ipRoot l i.query))
    (offset' : OnPong.start (byteView s'.mem) (ipRoot l i.query) = OnPong.start (byteView other.mem) (ipRoot l i.query)) :
    Copy.X86_64.PublicEq u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .copy) same.start).trans h'.pc.symm)),a.ptr.trans ((same.base_eq _).trans b.ptr.symm),
    ?_,BitVec.eq_of_toNat_eq (a.length.trans b.length.symm),
    h.sp.trans h'.sp.symm,h.back.trans ((congrArg (fun p => sitePC p 72) same.start).trans h'.back.symm)⟩
  rw [a.src,b.src,addr,addr,offset,offset']
  rw [show OnPong.start (byteView initial.mem) (ipRoot l i.query) = OnPong.start (byteView other.mem) (ipRoot l i.query) from same.offsets 2 (by decide) live]

theorem copyId_public (same : Comparable c c')
    (h : Handoff l code initial s u (childPC initial.rip .copy) (sitePC initial.rip 76))
    (h' : Handoff l code other s' u' (childPC other.rip .copy) (sitePC other.rip 76))
    (a : CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 u) (b : CopyArgs (baseAt l d' 48) (l.scratch.base+176) 32 u') :
    Copy.X86_64.PublicEq u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .copy) same.start).trans h'.pc.symm)),a.ptr.trans ((same.base_eq _).trans b.ptr.symm),
    a.src.trans b.src.symm,BitVec.eq_of_toNat_eq (a.length.trans b.length.symm),
    h.sp.trans h'.sp.symm,h.back.trans ((congrArg (fun p => sitePC p 76) same.start).trans h'.back.symm)⟩

end Discv5.OnPong.X86_64
