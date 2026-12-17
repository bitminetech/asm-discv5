import ImportedProofs.Discv5OnNodes.X86_64Scalar

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

open OnPong (Agrees Matches compare_eq)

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
    (h : Handoff l code initial s u (childPC initial.rip .request_match) (sitePC initial.rip 34))
    (h' : Handoff l code other s' u' (childPC other.rip .request_match) (sitePC other.rip 34))
    (a : MatchArgs l i u) (b : MatchArgs l i u')
    (data : Supplied l i d (byteView u.mem)) (data' : Supplied l i d' (byteView u'.mem)) :
    RequestMatch.X86_64.PublicEq u u' := by
  have aQ := a.matches data
  have bQ := b.matches data'
  refine ⟨(h.pc.trans ((congrArg (fun p => childPC p .request_match) same.start).trans h'.pc.symm)),h.sp.trans h'.sp.symm,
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

end Discv5.OnNodes.X86_64
