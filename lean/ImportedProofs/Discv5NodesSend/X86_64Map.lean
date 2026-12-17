import ImportedProofs.Discv5NodesSend.X86_64Shape
import ImportedProofs.Discv5OnTalkReq.X86_64Map

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

def access (a : MsgFinish.X86_64.Authority) : ReqidOut.X86_64.Authority :=
  ⟨a.readable,a.writable,a.executable⟩

theorem finish_entry (h : Args l r s) (g : Space l i r code)
    (m : ReqidOut.X86_64.TalkMapping (access auth) s code)
    (live : s.ms = none) (df : s.flags.df = false) :
    ReqidOut.X86_64.Entry (access auth) s := by
  have bound : (ReqidOut.X86_64.length s).toNat ≤ ReqidOut.requestIdCapacity := by
    rw [h.size,ReqidOut.requestIdCapacity_eq]; exact g.valid.idSize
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

end Discv5.NodesSend.X86_64
