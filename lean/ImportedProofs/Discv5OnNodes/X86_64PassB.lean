import ImportedProofs.Discv5OnNodes.X86_64PassA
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

theorem identify_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 29) s) :
    Handoff l code initial s (request_matchCall initial.rip s) (childPC initial.rip .request_match) (sitePC initial.rip 34) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 34)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem visit_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 61) s) :
    Handoff l code initial s (nodes_recordCall initial.rip s) (childPC initial.rip .nodes_record) (sitePC initial.rip 70) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 70)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

theorem retire_handoff (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 87) s) :
    Handoff l code initial s (request_endCall initial.rip s) (childPC initial.rip .request_end) (sitePC initial.rip 91) := by
  have setup := pushed_link o h.sp (sitePC initial.rip 91)
  exact ⟨⟨congrArg (· - 8#64) h.sp,h.live,df o h.fixed⟩,rfl,read_write_word _ _ _,setup,h.work,
    h.fixed,fun q hit => (setup q (.inl (hit.imp_right And.left))).trans (h.frame q hit)⟩

end Discv5.OnNodes.X86_64
