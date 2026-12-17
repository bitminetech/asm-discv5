import ImportedProofs.Discv5OnNodes.ARM64Scalar

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i d' code other}

open OnPong (Agrees Matches compare_eq)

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
    (h : Handoff l code initial s u (childPC initial.pc .request_match) (sitePC initial.pc 34))
    (h' : Handoff l code other s' u' (childPC other.pc .request_match) (sitePC other.pc 34))
    (a : MatchArgs l i u) (b : MatchArgs l i u')
    (data : Supplied l i d u.mem) (data' : Supplied l i d' u'.mem) :
    RequestMatch.ARM64.PublicEq u u' := by
  have aQ := a.matches data
  have bQ := b.matches data'
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .request_match) same.start).trans h'.pc.symm)),(by simp only [RequestMatch.ARM64.stack,h.sp,h'.sp]),
    h.back.trans ((congrArg (fun p => sitePC p 34) same.start).trans h'.back.symm),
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

end Discv5.OnNodes.ARM64
