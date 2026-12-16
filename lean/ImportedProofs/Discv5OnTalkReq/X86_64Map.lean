import ImportedProofs.Discv5OnTalkReq.X86_64Shape

namespace Discv5.ReqidOut.X86_64
open Discv5.Baseline
open X86

/-- Image placement and machine permissions for the resolved first call. -/
structure TalkMapping (authority : Authority) (s : Cpu) (image : Address → Prop) : Prop where
  callerImage : ImageLoaded s.rip s.mem
  calleeImage : RLPBytes.X86_64.ImageLoaded (target s.rip) s.mem
  callerCodeValid : (callerCode s).Valid
  calleeBelow : 0x3020 ≤ s.rip.toNat
  callerExecutable : ∀ a, (callerCode s).Contains a → authority.executable a
  calleeExecutable : ∀ a, (calleeCode s).Contains a → authority.executable a
  lengthReadable : ∀ a, (lengthLoan s).Contains a → authority.readable a
  inputReadable : ∀ a, (input s).Contains a → authority.readable a
  stackReadable : ∀ a, (stack s).Contains a → authority.readable a
  stackWritable : ∀ a, (stack s).Contains a → authority.writable a
  returnReadable : ∀ a, (returnSlot s).Contains a → authority.readable a
  outputWritable : ∀ a, (output s).Contains a → authority.writable a
  returnCanonical : canonical (continuation s) = true
  callerCanonical : ∀ i < 52, canonical (s.rip + BitVec.ofNat 64 i) = true
  calleeCanonical : ∀ i < 109, canonical (target s.rip + BitVec.ofNat 64 i) = true
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  nestedStackCanonical : canonical (s.regs.rsp - 56#64) = true
  returnExecutable : authority.executable (continuation s)
  returnSeparate : ¬(callerCode s).Contains (continuation s) ∧ ¬(calleeCode s).Contains (continuation s)
  text : ∀ reg ∈ [callerCode s, calleeCode s], ∀ q, reg.Contains q → image q

end Discv5.ReqidOut.X86_64

namespace Discv5.OnTalkReq.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

def access (a : MsgFinish.X86_64.Authority) : ReqidOut.X86_64.Authority :=
  ⟨a.readable,a.writable,a.executable⟩

theorem finish_entry (h : Args l id s) (g : Space l i id code)
    (m : ReqidOut.X86_64.TalkMapping (access auth) s code)
    (live : s.ms = none) (df : s.flags.df = false) :
    ReqidOut.X86_64.Entry (access auth) s := by
  have bound : (ReqidOut.X86_64.length s).toNat ≤ ReqidOut.requestIdCapacity := by
    rw [h.size,ReqidOut.requestIdCapacity_eq]; exact g.idSize
  have low := h.lower g
  have slot : (ReqidOut.X86_64.returnSlot s).Valid := by
    have hi := g.top
    have link : l.linkBytes = 8 := by rw [Layout.linkBytes,h.arch]; rfl
    rw [ReqidOut.X86_64.returnSlot,h.sp]
    change (level l).toNat + 8 ≤ 2^64
    rw [g.level_nat]
    omega
  refine ⟨live,m.callerImage,m.calleeImage,m.callerCodeValid,m.calleeBelow,low,h.aligned g,
    df,slot,h.capacity g,bound,m.callerExecutable,m.calleeExecutable,m.lengthReadable,
    m.inputReadable,m.stackReadable,m.stackWritable,m.returnReadable,m.outputWritable,?_,?_,
    m.returnCanonical,m.callerCanonical,m.calleeCanonical,m.returnStackCanonical,
    m.nestedStackCanonical,m.returnExecutable,m.returnSeparate⟩
  · intro reg member q hit st
    have stack := h.stack_in g st
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (g.text (.inl (m.text _ (by simp) q hit))).2.1 stack
    · exact (g.text (.inl (m.text _ (by simp) q hit))).2.1 stack
    · exact (g.data (.inr (.inl (h.metadata g hit)))).2.2 stack
    · exact (g.data (.inr (.inl (h.scratch_in g hit)))).2.2 stack
    · exact (g.data (.inr (.inl (h.scratch_out g hit)))).2.2 stack
    · have lo : (s.regs.rsp - 64#64).toNat = s.regs.rsp.toNat - 64 := BitVec.toNat_sub_of_le low
      simp only [ReqidOut.X86_64.returnSlot,Region.Contains] at hit
      simp only [ReqidOut.X86_64.stack,Region.Contains] at st
      omega
  · intro reg member q hit out
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · exact (g.text (.inl (m.text _ (by simp) q hit))).2.2 (h.write out)
    · exact (g.text (.inl (m.text _ (by simp) q hit))).2.2 (h.write out)
    · rw [ReqidOut.X86_64.returnSlot,h.sp] at hit
      exact (g.data (.inr (.inl (h.scratch_out g out)))).2.2 (.inl (return_in g h.arch hit))

end Discv5.OnTalkReq.X86_64
