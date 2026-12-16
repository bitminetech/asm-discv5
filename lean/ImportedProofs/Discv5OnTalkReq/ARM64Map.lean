import ImportedProofs.Discv5OnTalkReq.ARM64Shape

namespace Discv5.ReqidOut.ARM64
open Discv5.Baseline
open Arm64

/-- Image placement and machine permissions for the resolved first call. -/
structure TalkMapping (s : State) (image : Address → Prop) : Prop where
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : RLPBytes.ARM64.ImageLoaded (target s.pc) s.mem
  callerValid : (callerCode s).Valid
  calleeBelow : 0x3310 ≤ s.pc.toNat
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  lengthRead : s.mem.canRead (lengthAddress s) 8 = true
  inputRead : ∀ i < (input s).size, s.mem.canRead ((input s).base + BitVec.ofNat 64 i) 1 = true
  outputWrite : ∀ i < (output s).size, s.mem.canWrite ((output s).base + BitVec.ofNat 64 i) 1 = true
  returnOutside : ∀ code ∈ [callerCode s, calleeCode s], ¬code.Contains (returnPC s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true
  text : ∀ reg ∈ [callerCode s, calleeCode s], ∀ q, reg.Contains q → image q

end Discv5.ReqidOut.ARM64

namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : State}

theorem finish_entry (h : Args l id s) (g : Space l i id code)
    (m : ReqidOut.ARM64.TalkMapping s code)
    (live : s.status = .Running) :
    ReqidOut.ARM64.Entry s := by
  have bound : (ReqidOut.ARM64.length s).toNat ≤ ReqidOut.requestIdCapacity := by
    rw [h.size,ReqidOut.requestIdCapacity_eq]; exact g.idSize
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

end Discv5.OnTalkReq.ARM64
