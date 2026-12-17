import ImportedProofs.Discv5NodesSend.ARM64Shape
import ImportedProofs.Discv5OnTalkReq.ARM64Map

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

theorem finish_entry (h : Args l r s) (g : Space l i r code)
    (m : ReqidOut.ARM64.TalkMapping s code)
    (live : s.status = .Running) :
    ReqidOut.ARM64.Entry s := by
  have bound : (ReqidOut.ARM64.length s).toNat ≤ ReqidOut.requestIdCapacity := by
    rw [h.size,ReqidOut.requestIdCapacity_eq]; exact g.valid.idSize
  refine ⟨live,m.callerImage,m.calleeImage,m.callerValid,m.calleeBelow,h.lower g,h.aligned g,
    m.stackRead,m.stackWrite,h.capacity g,bound,m.lengthRead,m.inputRead,m.outputWrite,?_,?_,
    m.returnOutside,m.returnAligned,m.returnExecutable⟩
  · intro reg member q hit st
    have stack := h.stack_in g st
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl
    · exact (g.text (.inl (m.text _ (by simp) q hit))).2.1 stack
    · exact (g.text (.inl (m.text _ (by simp) q hit))).2.1 stack
    · exact (g.data (.inr (.inl (h.scratch_in g hit)))).2.2 stack
    · exact (g.data (.inr (.inl (h.metadata g hit)))).2.2 stack
    · exact (g.data (.inr (.inl (h.scratch_out g hit)))).2.2 stack
  · intro reg member q hit out
    exact (g.text (.inl (m.text _ member q hit))).2.2 (h.write out)

end Discv5.NodesSend.ARM64
