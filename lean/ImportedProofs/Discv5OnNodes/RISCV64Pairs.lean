import ImportedProofs.Discv5OnNodes.RISCV64Scalar

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

open OnPong (Agrees Matches compare_eq)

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
    (h : Handoff p base l code initial s u (childPC base .request_match) (sitePC base 41))
    (h' : Handoff p base l code other s' u' (childPC base .request_match) (sitePC base 41))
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

end Discv5.OnNodes.RISCV64
