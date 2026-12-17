import ImportedProofs.Discv5OnNodes.ARM64PassA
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

theorem identify_handoff (h : Pinned l code initial (sitePC initial.pc 29) s) :
    Handoff l code initial s (request_matchCall initial.pc s) (childPC initial.pc .request_match) (sitePC initial.pc 34) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fp,h.fixed,h.frame⟩

theorem visit_handoff (h : Pinned l code initial (sitePC initial.pc 67) s) :
    Handoff l code initial s (nodes_recordCall initial.pc s) (childPC initial.pc .nodes_record) (sitePC initial.pc 88) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fp,h.fixed,h.frame⟩

theorem retire_handoff (h : Pinned l code initial (sitePC initial.pc 103) s) :
    Handoff l code initial s (request_endCall initial.pc s) (childPC initial.pc .request_end) (sitePC initial.pc 107) := by
  exact ⟨⟨h.sp,h.live⟩,rfl,rfl,fun _ _ => rfl,h.work,h.fp,h.fixed,h.frame⟩

end Discv5.OnNodes.ARM64
